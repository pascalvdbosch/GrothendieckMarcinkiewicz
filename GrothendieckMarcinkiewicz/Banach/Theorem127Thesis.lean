import GrothendieckMarcinkiewicz.Banach.Gantmacher

/-!
# Theorem 1.27 along the thesis

**Thesis, Theorem 1.27.** For a Banach space `E` the following are equivalent:
(i) `E` is Grothendieck; (ii) every operator from `E` into a separable Banach space is weakly
compact; (iii) every operator from `E` into `c₀` is weakly compact
(`thesis_theorem_1_27_via_gantmacher`).

The proof is the thesis's:
* (i) ⇒ (ii): by Gantmacher (Theorem 1.19) it suffices that `T'` is weakly compact. A sequence in
  the dual ball of the separable space `F` has a weak* convergent subsequence (Corollary 1.17);
  `T'` is weak*-to-weak* continuous (Lemma 1.20), and the Grothendieck property makes the image
  weakly convergent. Eberlein–Šmulian (Theorem 1.15) turns this into weak compactness.
* (ii) ⇒ (iii): `c₀` is separable (`c0_separableSpace`).
* (iii) ⇒ (i): for a weak* null `(fₙ)` the operator `T x = (fₙ x)ₙ` into `c₀` is bounded
  (Banach–Steinhaus) and weakly compact, so `T'` is weakly compact (Gantmacher), and
  `{fₙ} = T'{e'ₙ}` is relatively weakly compact. A weakly compact set on which the weak* limit
  is the only possible cluster point gives weak convergence (Lemma 1.10).

The earlier elementary proof of (i) ⇔ (iii) (`thesis_theorem_1_27`, sequential weak compactness)
is kept; `isWeaklyCompactOperator_iff` relates the two notions.
-/

open Filter Topology Set

namespace GM

local notation "C₀" => ZeroAtInftyContinuousMap ℕ ℝ

/-! ### `c₀` is separable -/

/-- The `n`-th unit vector of `c₀`. -/
noncomputable def c0unit (n : ℕ) : C₀ :=
  c0mk (fun j => if j = n then 1 else 0) (by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop n] with j hj
    rw [if_neg (by omega)])

theorem c0cut_mem_span (z : C₀) (N : ℕ) :
    c0cut 0 N z ∈ Submodule.span ℝ (range c0unit) := by
  induction N with
  | zero =>
    have : c0cut 0 0 z = 0 := by ext j; simp
    rw [this]; exact Submodule.zero_mem _
  | succ N ih =>
    have : c0cut 0 (N + 1) z = c0cut 0 N z + z N • c0unit N := by
      ext j
      simp only [c0cut_apply, ZeroAtInftyContinuousMap.add_apply,
        ZeroAtInftyContinuousMap.smul_apply, c0unit, c0mk_apply, smul_eq_mul]
      by_cases hj : j = N
      · subst hj; simp
      · rw [if_neg hj, mul_zero, add_zero]
        split_ifs <;> first | rfl | (exfalso; omega)
    rw [this]
    exact Submodule.add_mem _ ih (Submodule.smul_mem _ _ (Submodule.subset_span ⟨N, rfl⟩))

theorem c0_separableSpace : TopologicalSpace.SeparableSpace C₀ := by
  have hsep : TopologicalSpace.IsSeparable
      (closure (Submodule.span ℝ (range c0unit) : Set C₀)) :=
    ((Set.countable_range c0unit).isSeparable.span (R := ℝ)).closure
  have huniv : closure (Submodule.span ℝ (range c0unit) : Set C₀) = univ := by
    refine eq_univ_of_forall fun z => Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (c0_tendsto z)) (ε / 2) (half_pos hε)
    refine ⟨c0cut 0 N z, c0cut_mem_span z N, ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (c0_norm_le (half_pos hε).le fun j => ?_) (half_lt_self hε)
    simp only [sub_apply, c0cut_apply]
    by_cases hj : j < N
    · rw [if_pos ⟨Nat.zero_le _, hj⟩, sub_self, abs_zero]; exact (half_pos hε).le
    · rw [if_neg (by omega), sub_zero]
      have := hN j (by omega)
      rw [Real.dist_eq, sub_zero] at this
      exact this.le
  rw [huniv] at hsep
  exact TopologicalSpace.isSeparable_univ_iff.1 hsep

/-! ### (i) ⇒ (ii) -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Theorem 1.27, (i) ⇒ (ii).** On a Grothendieck space, every operator into a separable Banach
space is weakly compact. -/
theorem isWeaklyCompactOperator_of_isGrothendieck {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace.SeparableSpace F]
    (hE : IsGrothendieck E) (T : E →L[ℝ] F) : IsWeaklyCompactOperator T := by
  refine isWeaklyCompactOperator_of_adj (isRelWeaklyCompact_of_isRelWeaklySeqCompact ?_)
  intro z hz
  choose g hg hgz using hz
  -- a weak* convergent subsequence (Corollary 1.17)
  obtain ⟨g₀, -, φ, hφ, hlim⟩ := thesis_corollary_1_17 (E := F)
    (x := fun n => StrongDual.toWeakDual (g n)) fun n => hg n
  -- the adjoint is weak*-to-weak* continuous (Lemma 1.20)
  have hcont := ((weakStarContinuous_adj T).tendsto g₀).comp hlim
  have hws : ∀ x : E, Tendsto (fun k => adj T (g (φ k)) x) atTop
      (𝓝 (adj T (WeakDual.toStrongDual g₀) x)) := fun x =>
    ((WeakDual.eval_continuous x).tendsto _).comp hcont
  -- the Grothendieck property
  have hw := (isGrothendieck_iff_convergent.1 hE) _ _ hws
  exact ⟨φ, adj T (WeakDual.toStrongDual g₀), hφ, fun Φ => by simpa [← hgz] using hw Φ⟩

/-! ### (iii) ⇒ (i) -/

theorem norm_c0eval_le (n : ℕ) : ‖c0eval n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- **Theorem 1.27, (iii) ⇒ (i)**, along the thesis (Gantmacher and Lemma 1.10). -/
theorem isGrothendieck_of_isWeaklyCompactOperator [CompleteSpace E]
    (h : ∀ T : E →L[ℝ] C₀, IsWeaklyCompactOperator T) : IsGrothendieck E := by
  intro f hf
  obtain ⟨C, hC⟩ := banach_steinhaus (g := f) fun x => by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ (hf x))
    exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩
  let T : E →L[ℝ] C₀ := LinearMap.mkContinuous
    { toFun := fun x => c0mk (fun n => f n x) (hf x)
      map_add' := fun x y => by ext n; simp
      map_smul' := fun c x => by ext n; simp } (max C 0) fun x =>
        c0_norm_le (by positivity) fun n => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, c0mk_apply]
          rw [← Real.norm_eq_abs]
          exact ((f n).le_opNorm x).trans (by gcongr; exact (hC n).trans (le_max_left _ _))
  -- `T'` is weakly compact (Gantmacher), and `fₙ = T' e'ₙ`
  have hT' : IsWeaklyCompactOperator (adj T) :=
    isWeaklyCompactOperator_of_weakStarWeakContinuous (weakStarWeakContinuous_adj (h T))
  have hadj : ∀ n, adj T (c0eval n) = f n := fun n => rfl
  set K := closure (toWeakSpace ℝ (StrongDual ℝ E) '' (adj T '' Metric.closedBall (0 : StrongDual ℝ C₀) 1))
  have hK : IsCompact K := hT'
  have hfK : ∀ n, toWeakSpace ℝ _ (f n) ∈ K := fun n =>
    subset_closure ⟨f n, ⟨c0eval n, mem_closedBall_zero_iff.2 (norm_c0eval_le n), hadj n⟩, rfl⟩
  -- Lemma 1.10: the only cluster point is the weak* limit `0`
  have hstar : Tendsto (fun n => StrongDual.toWeakDual (f n)) atTop (𝓝 0) :=
    tendsto_iff_forall_eval_tendsto_topDualPairing.2 fun x => by
      show Tendsto (fun i => f i x) atTop (𝓝 ((0 : StrongDual ℝ E) x))
      simpa using hf x
  have huniq : ∀ b ∈ K, MapClusterPt b atTop (fun n => toWeakSpace ℝ _ (f n)) → b = 0 := by
    intro b _ hb
    have hc := (thesis_lemma_1_14_weakStar_le_weak (E := E)).continuousAt.mapClusterPt hb
    have h0 := eq_of_mapClusterPt_of_tendsto hc hstar
    have : (toWeakSpace ℝ (StrongDual ℝ E)).symm b = 0 := by
      have := congrArg WeakDual.toStrongDual h0
      simpa using this
    simpa using congrArg (toWeakSpace ℝ (StrongDual ℝ E)) this
  have hconv := hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hfK) huniq
  intro Φ
  have := ((continuous_weakSpace_eval Φ).tendsto 0).comp hconv
  simpa [Function.comp_def] using this

/-- **Thesis, Theorem 1.27**, with the thesis's proof through Gantmacher's theorem, Lemma 1.20,
Corollary 1.17 and Eberlein–Šmulian. -/
theorem thesis_theorem_1_27_via_gantmacher [CompleteSpace E] :
    List.TFAE [IsGrothendieck E,
      ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
        [TopologicalSpace.SeparableSpace F] (T : E →L[ℝ] F), IsWeaklyCompactOperator T,
      ∀ T : E →L[ℝ] C₀, IsWeaklyCompactOperator T] := by
  tfae_have 1 → 2 := fun hE F _ _ _ _ T => isWeaklyCompactOperator_of_isGrothendieck hE T
  tfae_have 2 → 3 := fun h T => by
    haveI := c0_separableSpace
    exact h C₀ T
  tfae_have 3 → 1 := isGrothendieck_of_isWeaklyCompactOperator
  tfae_finish

end GM
