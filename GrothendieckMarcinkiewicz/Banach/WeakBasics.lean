import GrothendieckMarcinkiewicz.Banach.EberleinSmulian

/-!
# Lemmas 1.6 and 1.9

**Thesis, Lemma 1.6**, for the weak topology `σ(E, E')` of a normed space (`WeakSpace ℝ E`):
(i) it is the initial topology of the functionals; (ii) the sets `{u : |f(u)| < ε, f ∈ F}`, `F`
finite, form a neighbourhood basis of `0`; (iii) it is a vector space topology; (iv) it is
Hausdorff (the dual separates points); (v) a sequence converges iff it converges against every
functional.

**Thesis, Lemma 1.9.** A set is relatively sequentially compact iff each of its sequences is.
-/

open Filter Topology Set

namespace GM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lemma 1.6 (i).** -/
theorem thesis_lemma_1_6_i :
    (inferInstance : TopologicalSpace (WeakSpace ℝ E)) =
      ⨅ f : StrongDual ℝ E, TopologicalSpace.induced (fun x => f ((toWeakSpace ℝ E).symm x))
        inferInstance :=
  induced_to_pi _

/-- **Lemma 1.6 (ii).** -/
theorem thesis_lemma_1_6_ii (U : Set (WeakSpace ℝ E)) :
    U ∈ 𝓝 (0 : WeakSpace ℝ E) ↔ ∃ (F : Finset (StrongDual ℝ E)) (ε : ℝ), 0 < ε ∧
      {x | ∀ f ∈ F, |f ((toWeakSpace ℝ E).symm x)| < ε} ⊆ U := by
  classical
  constructor
  · intro hU
    rw [isEmbedding_weakSpace_coe.isInducing.nhds_eq_comap, Filter.mem_comap] at hU
    obtain ⟨t, ht, htU⟩ := hU
    rw [nhds_pi, Filter.mem_pi] at ht
    obtain ⟨I, hI, W, hW, hWt⟩ := ht
    have hε : ∀ f ∈ I, ∃ ε > 0, Metric.ball 0 ε ⊆ W f := fun f _ => by
      have := Metric.mem_nhds_iff.1 (hW f)
      simpa using this
    choose! ε hεpos hεW using hε
    set T : Finset ℝ := hI.toFinset.image ε ∪ {1}
    have hTne : T.Nonempty := ⟨1, Finset.mem_union_right _ (Finset.mem_singleton_self 1)⟩
    refine ⟨hI.toFinset, T.min' hTne, (Finset.lt_min'_iff T hTne).2 fun y hy => ?_,
      fun x hx => htU (hWt fun f hf => hεW f hf ?_)⟩
    · rcases Finset.mem_union.1 hy with hy | hy
      · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hy
        exact hεpos f (hI.mem_toFinset.1 hf)
      · rw [Finset.mem_singleton.1 hy]; exact one_pos
    · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact (hx f (hI.mem_toFinset.2 hf)).trans_le
        (T.min'_le _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hI.mem_toFinset.2 hf))))
  · rintro ⟨F, ε, hε, hsub⟩
    refine Filter.mem_of_superset ?_ hsub
    have hopen : IsOpen {x : WeakSpace ℝ E | ∀ f ∈ F, |f ((toWeakSpace ℝ E).symm x)| < ε} := by
      have : {x : WeakSpace ℝ E | ∀ f ∈ F, |f ((toWeakSpace ℝ E).symm x)| < ε} =
          ⋂ f ∈ F, {x | |f ((toWeakSpace ℝ E).symm x)| < ε} := by ext; simp
      rw [this]
      exact isOpen_biInter_finset fun f _ =>
        isOpen_lt (continuous_weakSpace_eval f).abs continuous_const
    exact hopen.mem_nhds fun f _ => by simpa using hε

/-- **Lemma 1.6 (iii).** -/
example : IsTopologicalAddGroup (WeakSpace ℝ E) ∧ ContinuousSMul ℝ (WeakSpace ℝ E) :=
  ⟨inferInstance, inferInstance⟩

/-- **Lemma 1.6 (iv).** -/
example : T2Space (WeakSpace ℝ E) := inferInstance

/-- **Lemma 1.6 (v).** -/
theorem thesis_lemma_1_6_v {u : ℕ → E} {x : E} :
    Tendsto (fun n => toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) ↔
      ∀ f : StrongDual ℝ E, Tendsto (fun n => f (u n)) atTop (𝓝 (f x)) := by
  constructor
  · intro h f
    have := ((continuous_weakSpace_eval f).tendsto _).comp h
    simpa [Function.comp_def] using this
  · exact tendsto_toWeakSpace_iff'

/-- **Thesis, Lemma 1.9.** -/
theorem thesis_lemma_1_9 {X : Type*} [TopologicalSpace X] (A : Set X) :
    (∀ u : ℕ → X, (∀ n, u n ∈ A) → ∃ (φ : ℕ → ℕ) (x : X), StrictMono φ ∧
        Tendsto (u ∘ φ) atTop (𝓝 x)) ↔
      ∀ u : ℕ → X, (∀ n, u n ∈ A) → ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ (φ : ℕ → ℕ) (x : X),
        StrictMono φ ∧ Tendsto (u ∘ ψ ∘ φ) atTop (𝓝 x) := by
  constructor
  · intro h u hu ψ hψ
    exact h (u ∘ ψ) fun n => hu (ψ n)
  · intro h u hu
    exact h u hu id strictMono_id

end GM
