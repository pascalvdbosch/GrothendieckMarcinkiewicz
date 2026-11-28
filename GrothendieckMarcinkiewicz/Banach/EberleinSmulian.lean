import GrothendieckMarcinkiewicz.Banach.Reflexive

/-!
# The Eberlein–Šmulian theorem (Theorem 1.15)

**Thesis, Theorem 1.15.** In a Banach space, relative weak compactness and relative weak sequential
compactness coincide.

* `IsRelWeaklyCompact A`: the weak closure of `A` is weakly compact.
* `IsRelWeaklySeqCompact A`: every sequence in `A` has a weakly convergent subsequence.
* **Šmulian** (`isRelWeaklySeqCompact_of_isRelWeaklyCompact`). For a sequence `(xₙ)` in `A`, the
  closed span `Y` of the `xₙ` is separable, so countably many norm one functionals `g_m` separate
  the points of `Y`. A diagonal subsequence makes every `g_m(x_{φ k})` converge. Its weak cluster
  points (which exist by compactness) lie in `Y` (Mazur) and agree on all `g_m`, so there is just
  one, and the subsequence converges to it.
-/

open Filter Topology Set

namespace GM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Relative weak compactness: the weak closure is weakly compact. -/
def IsRelWeaklyCompact (A : Set E) : Prop := IsCompact (closure (toWeakSpace ℝ E '' A))

/-- Relative weak sequential compactness. -/
def IsRelWeaklySeqCompact (A : Set E) : Prop :=
  ∀ x : ℕ → E, (∀ n, x n ∈ A) → ∃ (φ : ℕ → ℕ) (y : E), StrictMono φ ∧
    ∀ f : StrongDual ℝ E, Tendsto (fun k => f (x (φ k))) atTop (𝓝 (f y))

theorem continuous_weakSpace_eval (f : StrongDual ℝ E) :
    Continuous fun z : WeakSpace ℝ E => f ((toWeakSpace ℝ E).symm z) :=
  WeakBilin.eval_continuous (B := (topDualPairing ℝ E).flip) f

/-- A cluster point of a sequence with a limit is that limit (Hausdorff). -/
theorem eq_of_mapClusterPt_of_tendsto {X : Type*} [TopologicalSpace X] [T2Space X]
    {u : ℕ → X} {a b : X} (hb : MapClusterPt b atTop u) (hu : Tendsto u atTop (𝓝 a)) : b = a := by
  unfold MapClusterPt ClusterPt at hb
  exact eq_of_nhds_neBot (Filter.NeBot.mono hb (inf_le_inf_left _ hu))

/-- **Thesis, Theorem 1.15 (Šmulian's half).** -/
theorem isRelWeaklySeqCompact_of_isRelWeaklyCompact {A : Set E} (hA : IsRelWeaklyCompact A) :
    IsRelWeaklySeqCompact A := by
  intro x hx
  set K := closure (toWeakSpace ℝ E '' A)
  -- the closed span of the sequence
  set Ysub := (Submodule.span ℝ (range x)).topologicalClosure
  set Y : Set E := (Ysub : Set E)
  have hYclosed : IsClosed Y := (Submodule.span ℝ (range x)).isClosed_topologicalClosure
  have hYsep : TopologicalSpace.IsSeparable Y := by
    show TopologicalSpace.IsSeparable (closure (Submodule.span ℝ (range x) : Set E))
    exact ((Set.countable_range x).isSeparable.span (R := ℝ)).closure
  obtain ⟨C, hCY, hCc, hYC⟩ := hYsep.exists_countable_dense_subset
  have hCne : C.Nonempty := by
    have h0 : (0 : E) ∈ Y := Ysub.zero_mem
    obtain ⟨c, hc, -⟩ := Metric.mem_closure_iff.1 (hYC h0) 1 one_pos
    exact ⟨c, hc⟩
  obtain ⟨c, rfl⟩ := hCc.exists_eq_range hCne
  -- norming functionals
  have hg : ∀ m, ∃ g : StrongDual ℝ E, ‖g‖ ≤ 1 ∧ g (c m) = ‖c m‖ := by
    intro m
    rcases eq_or_ne (c m) 0 with h | h
    · exact ⟨0, by simp, by simp [h]⟩
    · obtain ⟨g, hg1, hgc⟩ := exists_dual_vector ℝ (c m) (norm_ne_zero_iff.2 h)
      exact ⟨g, hg1.le, by simpa using hgc⟩
  choose g hg1 hgc using hg
  have hsep : ∀ y ∈ Y, (∀ m, g m y = 0) → y = 0 := by
    intro y hy h0
    refine norm_eq_zero.1 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (norm_nonneg y))
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Metric.mem_closure_iff.1 (hYC hy) (ε / 2) (half_pos hε)
    rw [dist_eq_norm] at hm
    have h1 : ‖c m‖ ≤ ‖y - c m‖ := by
      calc ‖c m‖ = g m (c m) := (hgc m).symm
        _ = g m (c m - y) := by rw [map_sub, h0 m, sub_zero]
        _ ≤ ‖g m (c m - y)‖ := Real.le_norm_self _
        _ ≤ ‖g m‖ * ‖c m - y‖ := (g m).le_opNorm _
        _ ≤ 1 * ‖c m - y‖ := by gcongr; exact hg1 m
        _ = ‖y - c m‖ := by rw [one_mul, norm_sub_rev]
    calc ‖y‖ = ‖(y - c m) + c m‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - c m‖ + ‖c m‖ := norm_add_le _ _
      _ < 0 + ε := by linarith
  -- each functional is bounded on `A`
  have hbd : ∀ f : StrongDual ℝ E, ∃ M, ∀ n, |f (x n)| ≤ M := by
    intro f
    obtain ⟨M, hM⟩ := hA.exists_bound_of_continuousOn (continuous_weakSpace_eval f).continuousOn
    refine ⟨M, fun n => ?_⟩
    have := hM (toWeakSpace ℝ E (x n)) (subset_closure ⟨x n, hx n, rfl⟩)
    simpa [Real.norm_eq_abs] using this
  choose M hM using fun m => hbd (g m)
  -- a diagonal subsequence
  set v : ℕ → ℕ → ℝ := fun n m => g m (x n)
  have hvK : ∀ n, v n ∈ Set.univ.pi fun m => Set.Icc (-M m) (M m) := fun n m _ =>
    abs_le.1 (hM m n)
  obtain ⟨a, -, φ, hφ, hva⟩ := (isCompact_univ_pi fun m => isCompact_Icc).tendsto_subseq hvK
  have hga : ∀ m, Tendsto (fun k => g m (x (φ k))) atTop (𝓝 (a m)) := fun m =>
    (tendsto_pi_nhds.1 hva) m
  -- weak cluster points
  set w : ℕ → WeakSpace ℝ E := fun k => toWeakSpace ℝ E (x (φ k))
  have hwK : ∀ k, w k ∈ K := fun k => subset_closure ⟨_, hx _, rfl⟩
  have hYw : IsClosed (toWeakSpace ℝ E '' Y) := by
    have h := (Ysub.convex).toWeakSpace_closure ℝ
    rw [hYclosed.closure_eq] at h
    rw [h]; exact isClosed_closure
  have hwY : ∀ k, w k ∈ toWeakSpace ℝ E '' Y := fun k =>
    ⟨x (φ k), Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, rfl⟩), rfl⟩
  have hmapK : map w atTop ≤ 𝓟 K := le_principal_iff.2 (Filter.mem_map.2
    (Filter.univ_mem' fun k => hwK k))
  have hmapY : map w atTop ≤ 𝓟 (toWeakSpace ℝ E '' Y) := le_principal_iff.2 (Filter.mem_map.2
    (Filter.univ_mem' fun k => hwY k))
  obtain ⟨y0, -, hy0⟩ := hA.exists_mapClusterPt hmapK
  have hkey : ∀ b, MapClusterPt b atTop w →
      b ∈ toWeakSpace ℝ E '' Y ∧ ∀ m, g m ((toWeakSpace ℝ E).symm b) = a m := by
    intro b hb
    refine ⟨?_, fun m => ?_⟩
    · have : ClusterPt b (𝓟 (toWeakSpace ℝ E '' Y)) := ClusterPt.mono hb hmapY
      exact hYw.closure_eq ▸ mem_closure_iff_clusterPt.2 this
    · have hc := (continuous_weakSpace_eval (g m)).continuousAt.mapClusterPt hb
      refine eq_of_mapClusterPt_of_tendsto hc ?_
      simpa [w, Function.comp_def] using hga m
  have huniq : ∀ b ∈ K, MapClusterPt b atTop w → b = y0 := by
    intro b _ hb
    obtain ⟨⟨yb, hyb, rfl⟩, hbv⟩ := hkey b hb
    obtain ⟨⟨yy, hyy, rfl⟩, hyv⟩ := hkey y0 hy0
    simp only [LinearEquiv.symm_apply_apply] at hbv hyv
    have hdiff : yb - yy = 0 := hsep _ (Ysub.sub_mem hyb hyy) fun m => by
      rw [map_sub, hbv, hyv, sub_self]
    rw [sub_eq_zero.1 hdiff]
  have hwt : Tendsto w atTop (𝓝 y0) :=
    hA.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hwK) huniq
  refine ⟨φ, (toWeakSpace ℝ E).symm y0, hφ, fun f => ?_⟩
  have := ((continuous_weakSpace_eval f).tendsto y0).comp hwt
  simpa [w, Function.comp_def] using this

/-! ### Eberlein's half (Whitley's proof) -/

/-- Finite-dimensional subspaces of a dual are normed, up to the factor `2`, by finitely many
functionals of norm at most one. -/
theorem exists_norming_finset {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : Submodule ℝ (StrongDual ℝ W)) [FiniteDimensional ℝ F] :
    ∃ S : Finset W, (∀ f ∈ S, ‖f‖ ≤ 1) ∧ ∀ Ψ ∈ F, ∃ f ∈ S, ‖Ψ‖ ≤ 2 * |Ψ f| := by
  classical
  haveI : ProperSpace F := FiniteDimensional.proper_real F
  set K : Set F := {Ψ | ‖(Ψ : StrongDual ℝ W)‖ = 1}
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_eq ((continuous_norm (E := StrongDual ℝ W)).comp continuous_subtype_val)
        continuous_const) ?_
    refine (isBounded_iff_forall_norm_le (E := F)).2 ⟨1, fun Ψ hΨ => ?_⟩
    show ‖(Ψ : StrongDual ℝ W)‖ ≤ 1
    exact le_of_eq hΨ
  set ι := {f : W // ‖f‖ ≤ 1}
  set U : ι → Set F := fun f => {Ψ | 1 / 2 < |(Ψ : StrongDual ℝ W) f.1|}
  have hU : ∀ f, IsOpen (U f) := fun f =>
    isOpen_lt continuous_const ((ContinuousLinearMap.apply ℝ ℝ f.1).continuous.comp
      continuous_subtype_val).abs
  have hcover : K ⊆ ⋃ f, U f := by
    intro Ψ hΨ
    have hn : ‖(Ψ : StrongDual ℝ W)‖ = 1 := by
      exact hΨ
    obtain ⟨f, hf, hfΨ⟩ := ContinuousLinearMap.exists_lt_apply_of_lt_opNorm
      (Ψ : StrongDual ℝ W) (r := 3 / 4) (by rw [hn]; norm_num)
    refine mem_iUnion.2 ⟨⟨f, hf.le⟩, ?_⟩
    show 1 / 2 < |(Ψ : StrongDual ℝ W) f|
    rw [← Real.norm_eq_abs]; linarith
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU hcover
  refine ⟨insert 0 (t.image Subtype.val), fun f hf => ?_, fun Ψ hΨ => ?_⟩
  · rcases Finset.mem_insert.1 hf with rfl | hf
    · simp
    · obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hf; exact g.2
  rcases eq_or_ne Ψ 0 with rfl | hne
  · exact ⟨0, Finset.mem_insert_self _ _, by simp⟩
  have hn : 0 < ‖Ψ‖ := lt_of_le_of_ne (norm_nonneg Ψ)
    (fun h => hne ((ContinuousLinearMap.opNorm_zero_iff Ψ).1 h.symm))
  set Ψ₁ : F := ‖Ψ‖⁻¹ • ⟨Ψ, hΨ⟩
  have hΨ₁ : Ψ₁ ∈ K := by
    show ‖‖Ψ‖⁻¹ • Ψ‖ = 1
    have hc : 0 < ‖Ψ‖⁻¹ := inv_pos.2 hn
    apply le_antisymm
    · calc ‖‖Ψ‖⁻¹ • Ψ‖ ≤ ‖‖Ψ‖⁻¹‖ * ‖Ψ‖ := ContinuousLinearMap.opNorm_smul_le _ _
        _ = 1 := by rw [Real.norm_of_nonneg hc.le, inv_mul_cancel₀ hn.ne']
    · have h1 : Ψ = ‖Ψ‖ • (‖Ψ‖⁻¹ • Ψ) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      have h2 : ‖Ψ‖ ≤ ‖Ψ‖ * ‖‖Ψ‖⁻¹ • Ψ‖ := by
        calc ‖Ψ‖ = ‖‖Ψ‖ • (‖Ψ‖⁻¹ • Ψ)‖ := by rw [← h1]
          _ ≤ ‖‖Ψ‖‖ * ‖‖Ψ‖⁻¹ • Ψ‖ := ContinuousLinearMap.opNorm_smul_le _ _
          _ = ‖Ψ‖ * ‖‖Ψ‖⁻¹ • Ψ‖ := by rw [Real.norm_of_nonneg (norm_nonneg _)]
      nlinarith
  obtain ⟨f, hft, hfU⟩ := mem_iUnion₂.1 (ht hΨ₁)
  refine ⟨f.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hft), ?_⟩
  have : 1 / 2 < ‖Ψ‖⁻¹ * |Ψ f.1| := by
    have h := hfU
    simp only [U, Ψ₁, mem_ofPred_eq, Submodule.coe_smul, smul_apply,
      smul_eq_mul, abs_mul, abs_inv, abs_norm] at h
    exact h
  rw [inv_mul_eq_div, lt_div_iff₀ hn] at this
  linarith

end GM
