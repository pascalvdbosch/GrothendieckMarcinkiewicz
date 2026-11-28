import GrothendieckMarcinkiewicz.Banach.Theorem127

/-!
# Weak topologies (thesis §1.2–1.4)

* **Lemma 1.8**: in a metric space compactness and sequential compactness coincide (Mathlib).
* **Lemma 1.10**: a sequence that converges for a Hausdorff topology `τ` and lies in a compact set
  of a finer Hausdorff topology `τ'` converges for `τ'`.
* **Lemma 1.14** (parts): the weak topology on `E'` is finer than the weak* topology; both are
  Hausdorff.
* **Theorem 1.16 (Alaoglu)** and **Corollary 1.17** (Mathlib).
* **Theorem 1.22 (Goldstine)**: the unit ball of `E` is weak* dense in the unit ball of `E''`;
  from Helly's approximation (`exists_approx_bidual_gen`).
-/

open Filter Topology Set

namespace GM

/-- **Thesis, Lemma 1.8.** In a metric space a set is compact iff it is sequentially compact. -/
theorem thesis_lemma_1_8 {X : Type*} [PseudoMetricSpace X] {s : Set X} :
    IsCompact s ↔ IsSeqCompact s := isCompact_iff_isSeqCompact

/-- **Thesis, Lemma 1.10.** Let `τ ≤ τ'` be Hausdorff topologies (`τ'` finer). If `u n → a` for
`τ` and the `u n` lie in a `τ'`-compact set, then `u n → a` for `τ'`. -/
theorem thesis_lemma_1_10 {X : Type*} {τ τ' : TopologicalSpace X} (hτ : @T2Space X τ)
    (hle : τ' ≤ τ) {u : ℕ → X} {a : X} (hu : Tendsto u atTop (@nhds X τ a)) {K : Set X}
    (hK : @IsCompact X τ' K) (huK : ∀ n, u n ∈ K) : Tendsto u atTop (@nhds X τ' a) := by
  letI := τ'
  refine hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall huK) fun b _ hb => ?_
  -- a `τ'`-cluster point is a `τ`-cluster point
  have hb' : @MapClusterPt X τ ℕ b atTop u := by
    unfold MapClusterPt ClusterPt at hb ⊢
    exact Filter.NeBot.mono hb (inf_le_inf_right _ (@nhds_mono X τ' τ b hle))
  letI := τ
  exact eq_of_nhds_neBot (Filter.NeBot.mono (show (𝓝 b ⊓ map u atTop).NeBot from hb')
    (inf_le_inf_left _ hu))

/-- **Thesis, Lemma 1.14 (part).** The weak* topology on `E'` is coarser than the weak topology:
the identity from the weak to the weak* topology is continuous. -/
theorem thesis_lemma_1_14_weakStar_le_weak {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous fun f : WeakSpace ℝ (StrongDual ℝ E) =>
      StrongDual.toWeakDual ((toWeakSpace ℝ (StrongDual ℝ E)).symm f) := by
  refine WeakDual.continuous_of_continuous_eval fun x => ?_
  exact WeakBilin.eval_continuous (B := (topDualPairing ℝ (StrongDual ℝ E)).flip)
    (NormedSpace.inclusionInDoubleDual ℝ E x)

/-- **Thesis, Theorem 1.16 (Alaoglu).** -/
theorem thesis_theorem_1_16 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1) :=
  WeakDual.isCompact_closedBall 0 1

/-- **Thesis, Corollary 1.17.** The dual unit ball of a separable space is weak* sequentially
compact. -/
theorem thesis_corollary_1_17 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] :
    IsSeqCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1) :=
  WeakDual.isSeqCompact_closedBall ℝ E 0 1

section Goldstine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Goldstine, neighbourhood form.** An element of the unit ball of `E''` is approximated on
finitely many functionals by elements of the unit ball of `E`. -/
theorem goldstine_approx {Φ : StrongDual ℝ (StrongDual ℝ E)} (hΦ : ‖Φ‖ ≤ 1)
    (I : Finset (StrongDual ℝ E)) {η : ℝ} (hη : 0 < η) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ ∀ f ∈ I, |f x - Φ f| < η := by
  -- shrink `Φ` slightly
  set M := ∑ f ∈ I, |Φ f| + 1
  have hM : 0 < M := by positivity
  have hle : ∀ f ∈ I, |Φ f| ≤ M - 1 := fun f hf => by
    have := Finset.single_le_sum (f := fun f => |Φ f|) (fun _ _ => abs_nonneg _) hf
    simp only [M]; linarith
  set t := max 0 (1 - η / (2 * M))
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht1 : t < 1 := max_lt one_pos (by linarith [show 0 < η / (2 * M) by positivity])
  have htt : 1 - t ≤ η / (2 * M) := by have := le_max_right 0 (1 - η / (2 * M)); linarith
  have hnorm : ‖t • Φ‖ < 1 := by
    calc ‖t • Φ‖ ≤ ‖t‖ * ‖Φ‖ := ContinuousLinearMap.opNorm_smul_le t Φ
      _ = t * ‖Φ‖ := by rw [Real.norm_of_nonneg ht0]
      _ ≤ t * 1 := by gcongr
      _ < 1 := by linarith
  obtain ⟨x, hx, hxI⟩ := exists_approx_bidual_gen (t • Φ) (fun f : StrongDual ℝ E => f) I
    (half_pos hη) hnorm
  refine ⟨x, hx, fun f hf => ?_⟩
  have h1 := hxI f hf
  simp only [smul_apply, smul_eq_mul] at h1
  have h2 : |t * Φ f - Φ f| < η / 2 := by
    rw [show t * Φ f - Φ f = -((1 - t) * Φ f) by ring, abs_neg, abs_mul,
      abs_of_nonneg (by linarith)]
    calc (1 - t) * |Φ f| ≤ η / (2 * M) * (M - 1) :=
          mul_le_mul htt (hle f hf) (abs_nonneg _) (by positivity)
      _ < η / 2 := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  calc |f x - Φ f| = |(f x - t * Φ f) + (t * Φ f - Φ f)| := by ring_nf
    _ ≤ |f x - t * Φ f| + |t * Φ f - Φ f| := abs_add_le _ _
    _ < η / 2 + η / 2 := add_lt_add h1 h2
    _ = η := by ring

/-- **Thesis, Theorem 1.22 (Goldstine).** The image of the unit ball of `E` is weak* dense in the
unit ball of `E''`. -/
theorem thesis_theorem_1_22 {Φ : StrongDual ℝ (StrongDual ℝ E)} (hΦ : ‖Φ‖ ≤ 1) :
    StrongDual.toWeakDual Φ ∈ closure (StrongDual.toWeakDual ∘ NormedSpace.inclusionInDoubleDual ℝ E
      '' Metric.closedBall (0 : E) 1) := by
  have hemb : Topology.IsEmbedding
      (fun (Φ' : WeakDual ℝ (StrongDual ℝ E)) (f : StrongDual ℝ E) => Φ' f) :=
    WeakBilin.isEmbedding (B := topDualPairing ℝ (StrongDual ℝ E))
      ContinuousLinearMap.coe_injective
  rw [hemb.closure_eq_preimage_closure_image, mem_preimage, mem_closure_iff_nhds]
  intro U hU
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨I, hI, W, hW, hWU⟩ := hU
  have hεW : ∀ f ∈ I, ∃ ε > 0, Metric.ball (Φ f) ε ⊆ W f := fun f _ =>
    Metric.mem_nhds_iff.1 (hW f)
  choose! ε hε hεW using hεW
  classical
  set T : Finset ℝ := hI.toFinset.image ε ∪ {1}
  have hTne : T.Nonempty := ⟨1, Finset.mem_union_right _ (Finset.mem_singleton_self 1)⟩
  set η := T.min' hTne
  have hη : 0 < η := (Finset.lt_min'_iff T hTne).2 fun y hy => by
    rcases Finset.mem_union.1 hy with hy | hy
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hy
      exact hε f (hI.mem_toFinset.1 hf)
    · rw [Finset.mem_singleton.1 hy]; exact one_pos
  have hηε : ∀ f ∈ I, η ≤ ε f := fun f hf =>
    T.min'_le _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hI.mem_toFinset.2 hf)))
  obtain ⟨x, hx, hxI⟩ := goldstine_approx hΦ hI.toFinset hη
  refine ⟨_, hWU fun f hf => hεW f hf ?_, ⟨StrongDual.toWeakDual
    (NormedSpace.inclusionInDoubleDual ℝ E x), ⟨x, by simpa using hx, rfl⟩, rfl⟩⟩
  rw [Metric.mem_ball, Real.dist_eq]
  exact (hxI f (hI.mem_toFinset.2 hf)).trans_le (hηε f hf)

end Goldstine

end GM
