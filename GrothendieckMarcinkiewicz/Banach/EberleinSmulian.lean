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
* **Eberlein** (`isRelWeaklyCompact_of_isRelWeaklySeqCompact`), Whitley's proof. The set is bounded
  (Banach–Steinhaus), so the weak* closure `C` of `j(A)` in `E''` is weak* compact (Alaoglu). For
  `Φ ∈ C`, choose recursively `xₙ ∈ A` with `|f(xₙ) - Φ(f)| < 1/(n+1)` on finite sets of norm one
  functionals that norm (up to `2`) the spans of `Φ, j x₁, …, j xₙ` (`exists_norming_finset`).
  A weak limit `y` of a subsequence satisfies `Φ(f) = f(y)` on all those functionals and lies in
  the closed span of the `xₙ` (Mazur), so `Φ = j y`. Hence `C ⊆ j(E)`, and the weak closure of `A`
  is the preimage of `C` under the weak–weak* embedding `j`, which is compact.
* `thesis_theorem_1_15`: the equivalence.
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

/-- Weak convergence of a sequence, from convergence against every functional. -/
theorem tendsto_toWeakSpace_iff' {u : ℕ → E} {y : E}
    (hu : ∀ f : StrongDual ℝ E, Tendsto (fun n => f (u n)) atTop (𝓝 (f y))) :
    Tendsto (fun n => toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E y)) := by
  have hB : Function.Injective (topDualPairing ℝ E).flip := fun x y hxy =>
    SeparatingDual.eq_iff_forall_dual_eq.2 fun g => by
      have := LinearMap.congr_fun hxy g
      simpa using this
  refine (WeakBilin.tendsto_iff_forall_eval_tendsto (B := (topDualPairing ℝ E).flip) hB).2
    fun f => ?_
  exact hu f

/-- A relatively weakly sequentially compact set is bounded (Banach–Steinhaus). -/
theorem bounded_of_isRelWeaklySeqCompact {A : Set E} (hA : IsRelWeaklySeqCompact A) :
    ∃ R, ∀ x ∈ A, ‖x‖ ≤ R := by
  by_contra h
  push Not at h
  choose x hxA hx using fun n : ℕ => h n
  obtain ⟨φ, y, hφ, hy⟩ := hA x hxA
  have hb : ∀ f : StrongDual ℝ E, ∃ C, ∀ k,
      ‖NormedSpace.inclusionInDoubleDual ℝ E (x (φ k)) f‖ ≤ C := by
    intro f
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ (hy f))
    exact ⟨C, fun k => hC _ ⟨k, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hb
  set k := ⌈C⌉₊
  have h1 := hC k
  rw [norm_inclusionInDoubleDual] at h1
  have h2 := hx (φ k)
  have h3 : (k : ℝ) ≤ φ k := by exact_mod_cast hφ.id_le k
  have h4 : C ≤ k := Nat.le_ceil C
  linarith

/-- A point of the weak* closure of `j(A)` is approximated by `A` on finitely many functionals. -/
theorem approx_of_mem_closure {A : Set E} {Ψ : WeakDual ℝ (StrongDual ℝ E)}
    (hΨ : Ψ ∈ closure (StrongDual.toWeakDual ∘ NormedSpace.inclusionInDoubleDual ℝ E '' A))
    (T : Finset (StrongDual ℝ E)) (η : ℝ) (hη : 0 < η) :
    ∃ x ∈ A, ∀ f ∈ T, |f x - Ψ f| < η := by
  set U : Set (WeakDual ℝ (StrongDual ℝ E)) := ⋂ f ∈ T, {Ψ' | |Ψ' f - Ψ f| < η}
  have hU : IsOpen U := isOpen_biInter_finset fun f _ =>
    isOpen_lt ((WeakDual.eval_continuous f).sub continuous_const).abs continuous_const
  have hΨU : Ψ ∈ U := mem_iInter₂.2 fun f _ => by simp [hη]
  obtain ⟨_, hV, x, hx, rfl⟩ := mem_closure_iff.1 hΨ U hU hΨU
  refine ⟨x, hx, fun f hf => ?_⟩
  have := mem_iInter₂.1 hV f hf
  exact this

/-- **Whitley's construction.** If `A` is relatively weakly sequentially compact and `Φ ∈ E''` is
approximated by `A` on every finite set of functionals, then `Φ` lies in the range of `E`. -/
theorem exists_eq_of_approx {A : Set E} (hA : IsRelWeaklySeqCompact A)
    {Φ : StrongDual ℝ (StrongDual ℝ E)}
    (hΦ : ∀ (T : Finset (StrongDual ℝ E)) (η : ℝ), 0 < η → ∃ x ∈ A, ∀ f ∈ T, |f x - Φ f| < η) :
    ∃ y : E, NormedSpace.inclusionInDoubleDual ℝ E y = Φ := by
  classical
  set j := NormedSpace.inclusionInDoubleDual ℝ E
  have hj : ∀ z f, j z f = f z := fun z f => rfl
  -- finite norming sets for the spans of `Φ, j x₁, …, j xₙ`
  have hnorm : ∀ X : Finset E, ∃ S : Finset (StrongDual ℝ E), (∀ f ∈ S, ‖f‖ ≤ 1) ∧
      ∀ Ψ ∈ Submodule.span ℝ (↑(insert Φ (X.image j)) : Set (StrongDual ℝ (StrongDual ℝ E))),
        ∃ f ∈ S, ‖Ψ‖ ≤ 2 * |Ψ f| := fun X => exists_norming_finset (Submodule.span ℝ _)
  choose N hN1 hN using hnorm
  choose nx hnxA hnx using fun (n : ℕ) (T : Finset (StrongDual ℝ E)) =>
    hΦ T (1 / (n + 1)) (by positivity)
  -- the recursion: the chosen points `X n` and the functionals `T n` used so far
  let st : ℕ → Finset E × Finset (StrongDual ℝ E) := fun n =>
    Nat.rec (motive := fun _ => Finset E × Finset (StrongDual ℝ E)) (∅, ∅)
      (fun n p => (insert (nx n (p.2 ∪ N p.1)) p.1, p.2 ∪ N p.1)) n
  set X := fun n => (st n).1
  set T := fun n => (st n).2
  set x : ℕ → E := fun n => nx n (T n ∪ N (X n))
  have hX : ∀ n, X (n + 1) = insert (x n) (X n) := fun n => rfl
  have hT : ∀ n, T (n + 1) = T n ∪ N (X n) := fun n => rfl
  have hxA : ∀ n, x n ∈ A := fun n => hnxA _ _
  have hxT : ∀ n, ∀ f ∈ T (n + 1), |f (x n) - Φ f| < 1 / (n + 1) := fun n f hf =>
    hnx n _ f (by rw [← hT]; exact hf)
  have hTmono : Monotone T := monotone_nat_of_le_succ fun n => by
    rw [hT]; exact Finset.subset_union_left
  have hXmem : ∀ n, ∀ k < n, x k ∈ X n := by
    intro n
    induction n with
    | zero => intro k hk; omega
    | succ n ih =>
      intro k hk
      rw [hX]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact Finset.mem_insert_of_mem (ih k hk)
      · exact Finset.mem_insert_self _ _
  -- a weakly convergent subsequence
  obtain ⟨φ, y, hφ, hy⟩ := hA x hxA
  have hzero : ∀ m, ∀ f ∈ T m, f y = Φ f := by
    intro m f hf
    have hlim : Tendsto (fun k => f (x (φ k))) atTop (𝓝 (Φ f)) := by
      have h0 : Tendsto (fun k => f (x (φ k)) - Φ f) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ tendsto_one_div_add_atTop_nhds_zero_nat
        filter_upwards [eventually_ge_atTop m] with k hk
        have hφk : k ≤ φ k := hφ.id_le k
        have hfk : f ∈ T (φ k + 1) := hTmono (show m ≤ φ k + 1 by omega) hf
        rw [Real.norm_eq_abs]
        refine (hxT _ f hfk).le.trans ?_
        gcongr
      simpa using h0.add_const (Φ f)
    exact tendsto_nhds_unique (hy f) hlim
  -- `y` lies in the closed span of the `x n` (Mazur)
  set Y := Submodule.span ℝ (range x)
  have hyY : y ∈ closure (Y : Set E) := by
    have hw := tendsto_toWeakSpace_iff' (u := fun k => x (φ k)) hy
    have hmem : toWeakSpace ℝ E y ∈ closure (toWeakSpace ℝ E '' (Y : Set E)) :=
      mem_closure_of_tendsto hw (Eventually.of_forall fun k =>
        ⟨x (φ k), Submodule.subset_span ⟨_, rfl⟩, rfl⟩)
    rw [← Y.convex.toWeakSpace_closure ℝ] at hmem
    obtain ⟨z, hz, hzy⟩ := hmem
    rwa [(toWeakSpace ℝ E).injective hzy] at hz
  -- `Φ - j y` vanishes
  set Ψ₀ := Φ - j y
  have hsmall : ∀ ε > 0, ‖Ψ₀‖ ≤ 3 * ε := by
    intro ε hε
    obtain ⟨z, hzY, hyz⟩ := Metric.mem_closure_iff.1 hyY ε hε
    obtain ⟨s, hsx, hzs⟩ := Submodule.mem_span_finite_of_mem_span hzY
    have hidx : ∀ a ∈ s, ∃ k, x k = a := fun a ha => hsx ha
    choose! idx hidx using hidx
    set n := s.sup idx + 1
    have hsX : (s : Set E) ⊆ X n := fun a ha => by
      rw [← hidx a ha]
      exact hXmem n _ (Nat.lt_succ_of_le (Finset.le_sup ha))
    have hzX : z ∈ Submodule.span ℝ (X n : Set E) := Submodule.span_mono hsX hzs
    set Ψ := Φ - j z
    have hΨ : Ψ ∈ Submodule.span ℝ
        (↑(insert Φ ((X n).image j)) : Set (StrongDual ℝ (StrongDual ℝ E))) := by
      show Φ - j z ∈ Submodule.span ℝ
        (↑(insert Φ ((X n).image j)) : Set (StrongDual ℝ (StrongDual ℝ E)))
      refine Submodule.sub_mem _ (Submodule.subset_span
        (Finset.mem_insert_self Φ ((X n).image j))) ?_
      refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span j.toLinearMap hzX)
      rintro _ ⟨a, ha, rfl⟩
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)
    obtain ⟨f, hfN, hf⟩ := hN (X n) Ψ hΨ
    have hfT : f ∈ T (n + 1) := by rw [hT]; exact Finset.mem_union_right _ hfN
    have hΨf : Ψ f = f (y - z) := by
      show Φ f - j z f = f (y - z)
      rw [hj, map_sub, hzero (n + 1) f hfT]
    have hfyz : |f (y - z)| ≤ ε := by
      rw [← Real.norm_eq_abs]
      calc ‖f (y - z)‖ ≤ ‖f‖ * ‖y - z‖ := f.le_opNorm _
        _ ≤ 1 * ε := by
          gcongr
          · exact hN1 _ f hfN
          · rw [← dist_eq_norm]; exact hyz.le
        _ = ε := one_mul ε
    have hΨ₀ : Ψ₀ = Ψ + j (z - y) := by
      simp only [Ψ₀, Ψ, map_sub]; abel
    calc ‖Ψ₀‖ = ‖Ψ + j (z - y)‖ := by rw [hΨ₀]
      _ ≤ ‖Ψ‖ + ‖j (z - y)‖ := ContinuousLinearMap.opNorm_add_le _ _
      _ ≤ 2 * ε + ε := by
          gcongr
          · rw [hΨf] at hf; linarith
          · rw [norm_inclusionInDoubleDual, ← dist_eq_norm, dist_comm]; exact hyz.le
      _ = 3 * ε := by ring
  have h0 : ‖Ψ₀‖ = 0 := le_antisymm (le_of_forall_pos_le_add fun ε hε => by
    have := hsmall (ε / 3) (by positivity); linarith) (ContinuousLinearMap.opNorm_nonneg _)
  refine ⟨y, ?_⟩
  have : Ψ₀ = 0 := (ContinuousLinearMap.opNorm_zero_iff Ψ₀).1 h0
  exact (sub_eq_zero.1 this).symm

/-- **Thesis, Theorem 1.15 (Eberlein's half), Whitley's proof.** -/
theorem isRelWeaklyCompact_of_isRelWeaklySeqCompact {A : Set E} (hA : IsRelWeaklySeqCompact A) :
    IsRelWeaklyCompact A := by
  obtain ⟨R, hR⟩ := bounded_of_isRelWeaklySeqCompact hA
  set j := NormedSpace.inclusionInDoubleDual ℝ E
  set C := closure (StrongDual.toWeakDual ∘ j '' A)
  have hball := WeakDual.isCompact_closedBall (𝕜 := ℝ) (0 : StrongDual ℝ (StrongDual ℝ E)) R
  have hCcomp : IsCompact C := by
    refine hball.of_isClosed_subset isClosed_closure (closure_minimal ?_ hball.isClosed)
    rintro _ ⟨x, hx, rfl⟩
    simp only [mem_preimage, Function.comp_apply, Metric.mem_closedBall, dist_zero_right]
    show ‖j x‖ ≤ R
    rw [norm_inclusionInDoubleDual]; exact hR x hx
  have hCrange : C ⊆ range (evalWeak E) := by
    intro Ψ hΨ
    obtain ⟨y, hy⟩ := exists_eq_of_approx hA (Φ := WeakDual.toStrongDual Ψ)
      (approx_of_mem_closure hΨ)
    exact ⟨toWeakSpace ℝ E y, by simp [evalWeak, hy]⟩
  have hinj : Function.Injective (evalWeak E) := fun a b hab => by
    have h := congrArg WeakDual.toStrongDual hab
    simp only [evalWeak] at h
    exact (toWeakSpace ℝ E).symm.injective
      ((NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := E)).injective h)
  have hemb : IsEmbedding (evalWeak E) := ⟨isInducing_evalWeak, hinj⟩
  unfold IsRelWeaklyCompact
  rw [hemb.closure_eq_preimage_closure_image, image_image]
  exact (isInducing_evalWeak.isCompact_preimage_iff hCrange).2 hCcomp

/-- **Thesis, Theorem 1.15 (Eberlein–Šmulian).** -/
theorem thesis_theorem_1_15 {A : Set E} : IsRelWeaklyCompact A ↔ IsRelWeaklySeqCompact A :=
  ⟨isRelWeaklySeqCompact_of_isRelWeaklyCompact, isRelWeaklyCompact_of_isRelWeaklySeqCompact⟩

end GM
