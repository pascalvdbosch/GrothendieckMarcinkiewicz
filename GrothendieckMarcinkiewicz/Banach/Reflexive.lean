import GrothendieckMarcinkiewicz.Banach.WeakTopology

/-!
# Reflexivity (Theorem 1.23)

**Thesis, Theorem 1.23.** For a Banach space `E` the following are equivalent:
(i) `E` is reflexive, (ii) the unit ball of `E` is weakly compact, (iii) the weak and weak*
topologies on `E'` coincide (`thesis_theorem_1_23`).

The proof is the thesis's: the evaluation map is a weak–weak* embedding (`isInducing_evalWeak`);
(i) ⇒ (ii) by Alaoglu; (ii) ⇒ (i) by Goldstine, since a compact image is weak* closed; (i) ⇒ (iii)
directly; (iii) ⇒ (i) since the dual unit ball is then weakly compact, so `E'` is reflexive, and a
Banach space with reflexive dual is reflexive (`isReflexive_of_dual`).
-/

open Filter Topology Set

namespace GM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The evaluation map from `E` with the weak topology to `E''` with the weak* topology. -/
noncomputable def evalWeak (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    WeakSpace ℝ E → WeakDual ℝ (StrongDual ℝ E) := fun x =>
  StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℝ E ((toWeakSpace ℝ E).symm x))

theorem isEmbedding_weakDual_coe :
    IsEmbedding (fun (Φ : WeakDual ℝ (StrongDual ℝ E)) (f : StrongDual ℝ E) => Φ f) :=
  WeakBilin.isEmbedding (B := topDualPairing ℝ (StrongDual ℝ E)) ContinuousLinearMap.coe_injective

theorem isEmbedding_weakSpace_coe :
    IsEmbedding (fun (x : WeakSpace ℝ E) (f : StrongDual ℝ E) => f ((toWeakSpace ℝ E).symm x)) := by
  have hB : Function.Injective (topDualPairing ℝ E).flip := fun x y hxy =>
    SeparatingDual.eq_iff_forall_dual_eq.2 fun g => by
      have := LinearMap.congr_fun hxy g
      simpa using this
  exact WeakBilin.isEmbedding (B := (topDualPairing ℝ E).flip) hB

/-- The evaluation map is a weak–weak* embedding (thesis, before Definition 1.12). -/
theorem isInducing_evalWeak : IsInducing (evalWeak E) :=
  (isEmbedding_weakDual_coe.isInducing.of_comp_iff).1 isEmbedding_weakSpace_coe.isInducing

theorem continuous_evalWeak : Continuous (evalWeak E) := isInducing_evalWeak.continuous

theorem norm_inclusionInDoubleDual (x : E) : ‖NormedSpace.inclusionInDoubleDual ℝ E x‖ = ‖x‖ :=
  (NormedSpace.inclusionInDoubleDualLi ℝ).norm_map x

/-- The range of the evaluation map is closed. -/
theorem isClosed_range_inclusionInDoubleDual [CompleteSpace E] :
    IsClosed (range (NormedSpace.inclusionInDoubleDual ℝ E)) :=
  (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := E)).isometry.isUniformInducing.isComplete_range.isClosed

/-- A Banach space whose dual is reflexive is reflexive. -/
theorem isReflexive_of_dual [CompleteSpace E] (h : IsReflexive (StrongDual ℝ E)) :
    IsReflexive E := by
  intro Φ
  by_contra hΦ
  push Not at hΦ
  set j := NormedSpace.inclusionInDoubleDual ℝ E
  have hclosed : IsClosed (range j) := isClosed_range_inclusionInDoubleDual
  have hconv : Convex ℝ (range j) := by
    have : range j = (LinearMap.range j.toLinearMap : Set _) := by ext; simp
    rw [this]; exact (LinearMap.range j.toLinearMap).convex
  have hnot : Φ ∉ range j := by rintro ⟨x, rfl⟩; exact hΦ x rfl
  obtain ⟨Ψ, u, hΨu, huΦ⟩ := geometric_hahn_banach_closed_point hconv hclosed hnot
  have hu0 : 0 < u := by have := hΨu (j 0) ⟨0, rfl⟩; rwa [map_zero, map_zero] at this
  -- `Ψ` vanishes on the range of `j`
  have hzero : ∀ x : E, Ψ (j x) = 0 := by
    intro x
    by_contra hx
    set c := (u + 1) / Ψ (j x)
    have := hΨu (j (c • x)) ⟨_, rfl⟩
    rw [map_smul, map_smul, smul_eq_mul, div_mul_cancel₀ _ hx] at this
    linarith
  obtain ⟨g, hg⟩ := h Ψ
  have hg0 : g = 0 := by
    ext x
    have := hzero x
    rw [← hg] at this
    exact this
  have hΨ0 : Ψ = 0 := by rw [← hg, hg0, map_zero]
  rw [hΨ0] at huΦ
  simp at huΦ
  linarith

/-- The image of the unit ball under the evaluation map. -/
theorem evalWeak_image_ball :
    evalWeak E '' (toWeakSpace ℝ E '' Metric.closedBall 0 1) =
      StrongDual.toWeakDual ∘ NormedSpace.inclusionInDoubleDual ℝ E '' Metric.closedBall 0 1 := by
  rw [image_image]; rfl

theorem ball_subset_image_of_compact
    (hK : IsCompact (toWeakSpace ℝ E '' Metric.closedBall (0 : E) 1))
    {Φ : StrongDual ℝ (StrongDual ℝ E)} (hΦ : ‖Φ‖ ≤ 1) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ NormedSpace.inclusionInDoubleDual ℝ E x = Φ := by
  have hK' := hK.image continuous_evalWeak
  rw [evalWeak_image_ball] at hK'
  have hmem := thesis_theorem_1_22 hΦ
  rw [hK'.isClosed.closure_eq] at hmem
  obtain ⟨x, hx, hxΦ⟩ := hmem
  exact ⟨x, by simpa using hx, by simpa using hxΦ⟩

/-- **Thesis, Theorem 1.23, (ii) ⇒ (i).** -/
theorem isReflexive_of_isCompact_ball
    (hK : IsCompact (toWeakSpace ℝ E '' Metric.closedBall (0 : E) 1)) : IsReflexive E := by
  intro Φ
  rcases eq_or_ne Φ 0 with rfl | hΦ
  · exact ⟨0, map_zero _⟩
  have hn : 0 < ‖Φ‖ := lt_of_le_of_ne (norm_nonneg Φ)
    (fun h => hΦ ((ContinuousLinearMap.opNorm_zero_iff Φ).1 h.symm))
  obtain ⟨x, -, hx⟩ := ball_subset_image_of_compact hK (Φ := ‖Φ‖⁻¹ • Φ) (by
    calc ‖‖Φ‖⁻¹ • Φ‖ ≤ ‖‖Φ‖⁻¹‖ * ‖Φ‖ := ContinuousLinearMap.opNorm_smul_le _ _
      _ = 1 := by rw [norm_inv, Real.norm_of_nonneg (norm_nonneg Φ), inv_mul_cancel₀ hn.ne'])
  refine ⟨‖Φ‖ • x, ?_⟩
  rw [map_smul, hx, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

/-- **Thesis, Theorem 1.23, (i) ⇒ (ii).** -/
theorem isCompact_ball_of_isReflexive (h : IsReflexive E) :
    IsCompact (toWeakSpace ℝ E '' Metric.closedBall (0 : E) 1) := by
  rw [isInducing_evalWeak.isCompact_iff, evalWeak_image_ball]
  convert WeakDual.isCompact_closedBall (𝕜 := ℝ) (0 : StrongDual ℝ (StrongDual ℝ E)) 1 using 1
  ext Ψ
  simp only [mem_image, Function.comp_apply, mem_preimage, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨x, hx, rfl⟩
    show ‖NormedSpace.inclusionInDoubleDual ℝ E x‖ ≤ 1
    rw [norm_inclusionInDoubleDual]; exact hx
  · intro hΨ
    obtain ⟨x, hx⟩ := h (WeakDual.toStrongDual Ψ)
    refine ⟨x, ?_, ?_⟩
    · rw [← norm_inclusionInDoubleDual, hx]; exact hΨ
    · rw [hx]; rfl

variable (E) in
/-- Condition (iii) of Theorem 1.23: the weak* topology on `E'` is as fine as the weak topology
(the other comparison always holds, Lemma 1.14). -/
def WeakEqWeakStar : Prop :=
  Continuous fun f : WeakDual ℝ E => toWeakSpace ℝ (StrongDual ℝ E) (WeakDual.toStrongDual f)

/-- **Thesis, Theorem 1.23, (i) ⇒ (iii).** -/
theorem weakEqWeakStar_of_isReflexive (h : IsReflexive E) : WeakEqWeakStar E := by
  refine WeakBilin.continuous_of_continuous_eval (B := (topDualPairing ℝ (StrongDual ℝ E)).flip)
    fun Φ => ?_
  obtain ⟨x, rfl⟩ := h Φ
  exact WeakDual.eval_continuous x

/-- **Thesis, Theorem 1.23, (iii) ⇒ (i).** -/
theorem isReflexive_of_weakEqWeakStar [CompleteSpace E] (h : WeakEqWeakStar E) :
    IsReflexive E := by
  refine isReflexive_of_dual (isReflexive_of_isCompact_ball ?_)
  have hK := (WeakDual.isCompact_closedBall (𝕜 := ℝ) (0 : StrongDual ℝ E) 1).image h
  convert hK using 1
  ext g
  simp only [mem_image, mem_preimage]
  constructor
  · rintro ⟨f, hf, rfl⟩; exact ⟨StrongDual.toWeakDual f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩; exact ⟨WeakDual.toStrongDual f, hf, rfl⟩

/-- **Thesis, Theorem 1.23.** For a Banach space: reflexive ⇔ the unit ball is weakly compact ⇔
the weak and weak* topologies on the dual coincide. -/
theorem thesis_theorem_1_23 [CompleteSpace E] :
    List.TFAE [IsReflexive E, IsCompact (toWeakSpace ℝ E '' Metric.closedBall (0 : E) 1),
      WeakEqWeakStar E] := by
  tfae_have 1 → 2 := isCompact_ball_of_isReflexive
  tfae_have 2 → 1 := isReflexive_of_isCompact_ball
  tfae_have 1 → 3 := weakEqWeakStar_of_isReflexive
  tfae_have 3 → 1 := isReflexive_of_weakEqWeakStar
  tfae_finish

end GM
