import GrothendieckMarcinkiewicz.Lattice.CKMeasures

/-!
# Infinite disjoint extraction in `C(X)`

The measure-theoretic heart of Proposition 2.33 (replacing the Dunford–Pettis theorem and
Grothendieck's weak compactness criterion). Let `X` be compact Hausdorff and `(ψ_n)` a finitely
disjoint sequence of positive functionals on `C(X)` with `ψ_n(1) = 1`. Then there are pairwise
disjoint `h_m ∈ C(X)`, `0 ≤ h_m ≤ 1`, and strictly increasing `σ` with `ψ_{σ m}(h_m) ≥ 1/8`
(`exists_disjoint_extraction`).

Proof. Let `ρ` be the limit along a free ultrafilter of the averages of `ψ` over blocks of
mutually disjoint indices of growing size, `ν_ρ` its Riesz measure. Step `m` (`extraction_step`)
starts from a closed set `Z` with `ν_ρ(Z) ≤ 1/8`:

* an Urysohn function `g ≥ 1_Z` with small `ρ(g)` shows that in a large block, at least half of
  the functionals have mass `≥ 1/2` off `Z`;
* below an Urysohn function `w` that vanishes on `Z` and is `1` on a compact set carrying most of
  that mass, the finite block lemma gives disjoint pieces `v_i`;
* the closed sets `D_i = {v_i ≥ 1/4}` are disjoint, so one has `ν_ρ(D_i)` small; it gives
  `h = (v_i - 1/4)⁺`, and `Z ∪ D_i` is the next excluded set.
-/

open MeasureTheory Set Filter Topology Finset
open scoped ENNReal

namespace GM

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X]

/-- One step of the extraction. -/
theorem extraction_step (ψ : ℕ → StrongDual ℝ C(X, ℝ)) (hpos : ∀ n, IsPosFun (ψ n))
    (μ : ℕ → Measure X) [∀ n, IsFiniteMeasure (μ n)] (hμreg : ∀ n, (μ n).Regular)
    (hrep : ∀ n f, ψ n f = ∫ x, f x ∂μ n) (hμ1 : ∀ n, (μ n).real univ = 1)
    (P : ℕ → Finset ℕ) (hPcard : ∀ j, (P j).card = j + 1)
    (hPdis : ∀ j, ∀ a ∈ P j, ∀ b ∈ P j, a ≠ b → FDisjoint (ψ a) (ψ b))
    (ρ : StrongDual ℝ C(X, ℝ))
    (hρ : ∀ f, Tendsto (fun j : ℕ => (1 / ((j : ℝ) + 1)) * ∑ i ∈ P j, ψ i f)
      (hyperfilter ℕ : Filter ℕ) (𝓝 (ρ f)))
    (νρ : Measure X) [IsFiniteMeasure νρ] (hνreg : νρ.Regular) (hνrep : ∀ f, ρ f = ∫ x, f x ∂νρ)
    (hν1 : νρ.real univ = 1)
    {Z : Set X} (hZ : IsClosed Z) (hZρ : νρ.real Z ≤ 1 / 8) (M k : ℕ) :
    ∃ n, M ≤ n ∧ ∃ (h : C(X, ℝ)) (D : Set X), IsClosed D ∧ (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧
      1 / 8 ≤ ψ n h ∧ (∀ x ∈ Z, h x = 0) ∧ (∀ x, 0 < h x → x ∈ D) ∧ Disjoint D Z ∧
      νρ.real D ≤ (1 / 2) ^ (k + 4) := by
  set L : ℕ := 2 ^ (k + 4)
  have hL : 0 < L := by positivity
  -- an open `O ⊇ Z` with small measure and an Urysohn function `g`
  have hZlt : νρ Z < ENNReal.ofReal (3 / 16) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top νρ Z)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by
      have : νρ.real Z = (νρ Z).toReal := rfl; linarith)
  obtain ⟨O, hZO, hOopen, hOν⟩ := Set.exists_isOpen_lt_of_lt Z _ hZlt
  have hOreal : νρ.real O < 3 / 16 := by
    have := (ENNReal.toReal_lt_toReal (measure_ne_top νρ O) ENNReal.ofReal_ne_top).2 hOν
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  obtain ⟨g, hg0, hg1, hg01⟩ := exists_continuous_zero_one_of_isClosed hOopen.isClosed_compl hZ
    (disjoint_compl_left_iff_subset.2 hZO)
  have hρg : ρ g < 3 / 16 := by
    rw [hνrep]
    refine lt_of_le_of_lt (integral_le_measureReal (fun x => (hg01 x).2) hOopen.measurableSet
      fun x hx => le_of_eq (hg0 hx)) hOreal
  -- a block in which the average of `ψ g` is small
  have hev : ∀ᶠ j : ℕ in (hyperfilter ℕ : Filter ℕ),
      (1 / ((j : ℝ) + 1)) * ∑ i ∈ P j, ψ i g < 1 / 4 ∧ 2 * (M + L) + 2 ≤ j :=
    ((hρ g).eventually (gt_mem_nhds (by linarith))).and
      (hyperfilter_le_cofinite (Nat.cofinite_eq_atTop ▸ eventually_ge_atTop _))
  obtain ⟨j, hjavg, hjbig⟩ := hev.exists
  set S := P j
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hsumZ : ∑ i ∈ S, (μ i).real Z < ((j : ℝ) + 1) / 4 := by
    have h1 : ∀ i ∈ S, (μ i).real Z ≤ ψ i g := fun i _ => by
      rw [hrep]
      exact measureReal_le_integral (fun x => (hg01 x).1) hZ.measurableSet fun x hx => (hg1 hx).ge
    have h2 := Finset.sum_le_sum h1
    rw [one_div, inv_mul_lt_iff₀ hj1] at hjavg
    linarith
  -- the good indices
  classical
  set good := S.filter fun i => (μ i).real Z ≤ 1 / 2 ∧ M ≤ i
  have hgood : L ≤ good.card := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := S) (fun i => (μ i).real Z ≤ 1 / 2 ∧ M ≤ i)
    have hbad : (S.filter fun i => ¬((μ i).real Z ≤ 1 / 2 ∧ M ≤ i)).card ≤
        (S.filter fun i => 1 / 2 < (μ i).real Z).card + (Finset.range M).card := by
      refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      by_cases h : (μ i).real Z ≤ 1 / 2
      · right; push Not at hi; exact hi.2 h
      · left; exact ⟨hi.1, not_le.1 h⟩
    have hhalf : ((S.filter fun i => 1 / 2 < (μ i).real Z).card : ℝ) * (1 / 2) <
        ((j : ℝ) + 1) / 4 := by
      calc ((S.filter fun i => 1 / 2 < (μ i).real Z).card : ℝ) * (1 / 2)
          = ∑ _i ∈ S.filter fun i => 1 / 2 < (μ i).real Z, (1 / 2 : ℝ) := by simp
        _ ≤ ∑ i ∈ S.filter fun i => 1 / 2 < (μ i).real Z, (μ i).real Z :=
            Finset.sum_le_sum fun i hi => (Finset.mem_filter.1 hi).2.le
        _ ≤ ∑ i ∈ S, (μ i).real Z := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun i _ _ => measureReal_nonneg
        _ < _ := hsumZ
    rw [Finset.card_range] at hbad
    have hSc : (S.card : ℝ) = j + 1 := by rw [hPcard]; push_cast; ring
    have hbad' : ((S.filter fun i => ¬((μ i).real Z ≤ 1 / 2 ∧ M ≤ i)).card : ℝ) <
        ((j : ℝ) + 1) / 2 + M := by
      have := (Nat.cast_le (α := ℝ)).2 hbad
      push_cast at this
      linarith
    have hsplit' : (good.card : ℝ) + ((S.filter fun i => ¬((μ i).real Z ≤ 1 / 2 ∧ M ≤ i)).card :
        ℝ) = S.card := by exact_mod_cast hsplit
    have hjbig' : (2 : ℝ) * (M + L) + 2 ≤ j := by exact_mod_cast hjbig
    have : (L : ℝ) ≤ good.card := by linarith
    exact_mod_cast this
  obtain ⟨G, hGgood, hGcard⟩ := Finset.exists_subset_card_eq hgood
  set e := G.orderEmbOfFin hGcard
  have heG : ∀ t, e t ∈ G := fun t => G.orderEmbOfFin_mem hGcard t
  have heS : ∀ t, e t ∈ S := fun t => (Finset.mem_filter.1 (hGgood (heG t))).1
  have heZ : ∀ t, (μ (e t)).real Z ≤ 1 / 2 := fun t => (Finset.mem_filter.1 (hGgood (heG t))).2.1
  have heM : ∀ t, M ≤ e t := fun t => (Finset.mem_filter.1 (hGgood (heG t))).2.2
  -- compact sets off `Z` carrying most of the mass
  have hKex : ∀ t : Fin L, ∃ K ⊆ Zᶜ, IsCompact K ∧ ENNReal.ofReal (7 / 16) < μ (e t) K := by
    intro t
    haveI := hμreg (e t)
    refine hZ.isOpen_compl.exists_lt_isCompact ?_
    have h1 : (μ (e t)).real Zᶜ = 1 - (μ (e t)).real Z := by
      rw [measureReal_compl hZ.measurableSet, hμ1]
    have h2 : (7 / 16 : ℝ) < (μ (e t)).real Zᶜ := by linarith [heZ t]
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μ (e t)) Zᶜ)]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by norm_num) h2)).2 h2
  choose K hKZ hKc hKμ using hKex
  set C := ⋃ t, K t
  have hCc : IsCompact C := isCompact_iUnion hKc
  have hCZ : Disjoint Z C := by
    rw [Set.disjoint_iUnion_right]; intro t
    exact Set.disjoint_left.2 fun x hxZ hxK => hKZ t hxK hxZ
  obtain ⟨w, hw0, hw1, hw01⟩ := exists_continuous_zero_one_of_isClosed hZ hCc.isClosed hCZ
  have hwnn : (0 : C(X, ℝ)) ≤ w := fun x => (hw01 x).1
  have hψw : ∀ t, 7 / 16 < ψ (e t) w := by
    intro t
    rw [hrep]
    have h1 := measureReal_le_integral (ν := μ (e t)) (fun x => (hw01 x).1) hCc.measurableSet
      fun x hx => (hw1 hx).ge
    have h2 : (μ (e t)).real (K t) ≤ (μ (e t)).real C :=
      measureReal_mono (Set.subset_iUnion K t)
    have h3 : (7 / 16 : ℝ) < (μ (e t)).real (K t) := by
      have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).2 (hKμ t)
      rwa [ENNReal.toReal_ofReal (by norm_num)] at this
    linarith
  -- the finite block below `w`
  obtain ⟨v, hv0w, hvdis, hvψ⟩ := exists_disjoint_block (fun t => ψ (e t)) (fun t => hpos _)
    (fun s t hst => hPdis j _ (heS s) _ (heS t) (fun h => hst (e.injective h))) hwnn
    (by norm_num : (0 : ℝ) < 1 / 16)
  set D : Fin L → Set X := fun t => {x | 1 / 4 ≤ v t x}
  have hDc : ∀ t, IsClosed (D t) := fun t => isClosed_le continuous_const (v t).continuous
  have hDdis : ∀ s t, s ≠ t → Disjoint (D s) (D t) := by
    intro s t hst
    refine Set.disjoint_left.2 fun x hxs hxt => ?_
    have h := congrArg (fun f : C(X, ℝ) => f x) (hvdis s t hst)
    simp only [ContinuousMap.inf_apply, ContinuousMap.zero_apply] at h
    have : (1 / 4 : ℝ) ≤ min (v s x) (v t x) := le_min hxs hxt
    linarith
  -- some `D t` has small `ν_ρ`-measure
  have hsumD : ∑ t, νρ.real (D t) ≤ 1 := by
    have h1 : νρ (⋃ t ∈ (Finset.univ : Finset (Fin L)), D t) = ∑ t, νρ (D t) :=
      measure_biUnion_finset (fun s _ t _ hst => hDdis s t hst) fun t _ => (hDc t).measurableSet
    have h2 : ∑ t, νρ.real (D t) = (∑ t, νρ (D t)).toReal := by
      rw [ENNReal.toReal_sum fun t _ => measure_ne_top νρ _]; rfl
    rw [h2, ← h1, ← hν1]
    exact ENNReal.toReal_mono (measure_ne_top νρ univ) (measure_mono (Set.subset_univ _))
  obtain ⟨t, -, ht⟩ : ∃ t ∈ (Finset.univ : Finset (Fin L)), νρ.real (D t) ≤ 1 / (L : ℝ) := by
    refine Finset.exists_le_of_sum_le (Finset.univ_nonempty_iff.2 ⟨⟨0, hL⟩⟩) ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel (by exact_mod_cast hL.ne')]
    exact hsumD
  -- the selected piece
  set hh : C(X, ℝ) := (v t - (1 / 4 : ℝ) • (1 : C(X, ℝ))) ⊔ 0
  have hhx : ∀ x, hh x = max (v t x - 1 / 4) 0 := fun x => by
    simp [hh, ContinuousMap.sup_apply]
  have hvw : ∀ x, v t x ≤ w x := fun x => (hv0w t).2 x
  refine ⟨e t, heM t, hh, D t, hDc t, fun x => ⟨by rw [hhx]; exact le_max_right _ _, ?_⟩, ?_,
    fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [hhx]
    exact max_le (by linarith [hvw x, (hw01 x).2]) zero_le_one
  · have hle : v t ≤ hh + (1 / 4 : ℝ) • (1 : C(X, ℝ)) := fun x => by
      change v t x ≤ hh x + 1 / 4 * 1
      rw [hhx]; linarith [le_max_left (v t x - 1 / 4) 0]
    have h1 := (hpos (e t)).mono_apply hle
    rw [map_add, map_smul, smul_eq_mul] at h1
    have h1' : ψ (e t) 1 = 1 := by
      rw [hrep]
      show ∫ _x, (1 : ℝ) ∂μ (e t) = 1
      rw [integral_const, smul_eq_mul, mul_one]; exact hμ1 _
    rw [h1'] at h1
    have h2 := hvψ t
    have h3 := hψw t
    linarith
  · rw [hhx]
    have : v t x ≤ 0 := (hvw x).trans (le_of_eq (hw0 hx))
    exact max_eq_right (by linarith)
  · show 1 / 4 ≤ v t x
    rw [hhx] at hx
    by_contra h; push Not at h
    have : max (v t x - 1 / 4) 0 = 0 := max_eq_right (by linarith)
    linarith
  · refine Set.disjoint_left.2 fun x hxD hxZ => ?_
    have h1 : v t x ≤ 0 := (hvw x).trans (le_of_eq (hw0 hxZ))
    have h2 : (1 / 4 : ℝ) ≤ v t x := hxD
    linarith
  · calc νρ.real (D t) ≤ 1 / (L : ℝ) := ht
      _ = (1 / 2) ^ (k + 4) := by simp [L, one_div, inv_pow]

/-- **Infinite disjoint extraction in `C(X)`.** A finitely disjoint sequence of positive
functionals with `ψ_n(1) = 1` has a subsequence `ψ_{σ m}` and pairwise disjoint `h_m ∈ [0, 1]`
with `ψ_{σ m}(h_m) ≥ 1/8`. -/
theorem exists_disjoint_extraction (ψ : ℕ → StrongDual ℝ C(X, ℝ)) (hpos : ∀ n, IsPosFun (ψ n))
    (hone : ∀ n, ψ n 1 = 1) (hfd : FinitelyDisjoint ψ) :
    ∃ (σ : ℕ → ℕ) (h : ℕ → C(X, ℝ)), StrictMono σ ∧ (∀ m x, 0 ≤ h m x ∧ h m x ≤ 1) ∧
      (∀ i j, i ≠ j → h i ⊓ h j = 0) ∧ ∀ m, 1 / 8 ≤ ψ (σ m) (h m) := by
  classical
  -- blocks
  choose P hPcard hPdis using fun j : ℕ => hfd (j + 1)
  -- measures of the `ψ n`
  choose μ hμfin hμreg hμrep using fun n => exists_regular_rep (ψ n) (hpos n)
  haveI : ∀ n, IsFiniteMeasure (μ n) := hμfin
  have hμ1 : ∀ n, (μ n).real univ = 1 := fun n => by
    have := hμrep n 1
    rw [hone] at this
    rw [this]
    show (μ n).real univ = ∫ _x, (1 : ℝ) ∂μ n
    rw [integral_const, smul_eq_mul, mul_one]
  -- block averages and their ultralimit
  set ρseq : ℕ → StrongDual ℝ C(X, ℝ) := fun j => (1 / ((j : ℝ) + 1)) • ∑ i ∈ P j, ψ i
  have hρseq : ∀ j f, ρseq j f = (1 / ((j : ℝ) + 1)) * ∑ i ∈ P j, ψ i f := fun j f => by
    simp [ρseq]
  have hρb : ∀ j f, |ρseq j f| ≤ 1 * ‖f‖ := by
    intro j f
    rw [hρseq, abs_mul, abs_of_pos (by positivity), one_mul]
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    calc 1 / ((j : ℝ) + 1) * |∑ i ∈ P j, ψ i f|
        ≤ 1 / ((j : ℝ) + 1) * ∑ i ∈ P j, |ψ i f| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ 1 / ((j : ℝ) + 1) * ∑ _i ∈ P j, ‖f‖ := by
          gcongr with i _; exact abs_apply_le_of_pos (hpos i) (hone i) f
      _ = ‖f‖ := by
          rw [Finset.sum_const, hPcard, nsmul_eq_mul]; push_cast; field_simp
  obtain ⟨ρ, hρ⟩ := exists_weakStar_ultralimit ρseq hρb
  have hρ' : ∀ f, Tendsto (fun j : ℕ => (1 / ((j : ℝ) + 1)) * ∑ i ∈ P j, ψ i f)
      (hyperfilter ℕ : Filter ℕ) (𝓝 (ρ f)) := fun f => by
    have := hρ f; simp only [hρseq] at this; exact this
  have hρpos : IsPosFun ρ := fun f hf =>
    ge_of_tendsto (hρ' f) (Eventually.of_forall fun j => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => hpos i f hf))
  have hρ1 : ρ 1 = 1 := by
    refine tendsto_nhds_unique (hρ' 1) (tendsto_const_nhds.congr fun j => ?_)
    simp only [hone, Finset.sum_const, hPcard, nsmul_eq_mul, mul_one]
    push_cast; field_simp
  obtain ⟨νρ, hνfin, hνreg, hνrep⟩ := exists_regular_rep ρ hρpos
  haveI := hνfin
  have hν1 : νρ.real univ = 1 := by
    have := hνrep 1
    rw [hρ1] at this
    rw [this]
    show νρ.real univ = ∫ _x, (1 : ℝ) ∂νρ
    rw [integral_const, smul_eq_mul, mul_one]
  -- the step as a total function
  have step : ∀ (Z : Set X) (M k : ℕ), ∃ (n : ℕ) (h : C(X, ℝ)) (D : Set X),
      (IsClosed Z ∧ νρ.real Z ≤ 1 / 8) → (M ≤ n ∧ IsClosed D ∧ (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧
        1 / 8 ≤ ψ n h ∧ (∀ x ∈ Z, h x = 0) ∧ (∀ x, 0 < h x → x ∈ D) ∧ Disjoint D Z ∧
        νρ.real D ≤ (1 / 2) ^ (k + 4)) := by
    intro Z M k
    by_cases hZ : IsClosed Z ∧ νρ.real Z ≤ 1 / 8
    · obtain ⟨n, hn, h, D, hD⟩ := extraction_step ψ hpos μ hμreg hμrep hμ1 P hPcard hPdis ρ hρ'
        νρ hνreg hνrep hν1 hZ.1 hZ.2 M k
      exact ⟨n, h, D, fun _ => ⟨hn, hD⟩⟩
    · exact ⟨0, 0, ∅, fun h => absurd h hZ⟩
  choose nf hf Df hprop using step
  set seq : ℕ → Set X × ℕ := fun m =>
    Nat.rec ((∅ : Set X), 0) (fun m p => (p.1 ∪ Df p.1 p.2 m, nf p.1 p.2 m + 1)) m
  have hseq0 : seq 0 = (∅, 0) := rfl
  have hseqs : ∀ m, seq (m + 1) =
      ((seq m).1 ∪ Df (seq m).1 (seq m).2 m, nf (seq m).1 (seq m).2 m + 1) := fun m => rfl
  have hinv : ∀ m, IsClosed (seq m).1 ∧ νρ.real (seq m).1 ≤ 1 / 8 - (1 / 2) ^ (m + 3) := by
    intro m
    induction m with
    | zero => rw [hseq0]; simp only [isClosed_empty, measureReal_empty, true_and]; norm_num
    | succ m ih =>
      have hZ : IsClosed (seq m).1 ∧ νρ.real (seq m).1 ≤ 1 / 8 :=
        ⟨ih.1, ih.2.trans (by linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (m + 3)])⟩
      have hp := hprop (seq m).1 (seq m).2 m hZ
      rw [hseqs]
      refine ⟨ih.1.union hp.2.1, ?_⟩
      have h1 := measureReal_union_le (μ := νρ) (seq m).1 (Df (seq m).1 (seq m).2 m)
      have h2 : (1 / 2 : ℝ) ^ (m + 3) = 2 * (1 / 2) ^ (m + 1 + 3) := by ring
      have h3 := hp.2.2.2.2.2.2.2
      have h4 : (1 / 2 : ℝ) ^ (m + 4) = (1 / 2) ^ (m + 1 + 3) := by ring_nf
      linarith
  have hZ : ∀ m, IsClosed (seq m).1 ∧ νρ.real (seq m).1 ≤ 1 / 8 := fun m =>
    ⟨(hinv m).1, (hinv m).2.trans (by linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (m + 3)])⟩
  set σ : ℕ → ℕ := fun m => nf (seq m).1 (seq m).2 m
  set H : ℕ → C(X, ℝ) := fun m => hf (seq m).1 (seq m).2 m
  set D : ℕ → Set X := fun m => Df (seq m).1 (seq m).2 m
  have hP := fun m => hprop (seq m).1 (seq m).2 m (hZ m)
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun m => by
    have h1 : (seq (m + 1)).2 ≤ σ (m + 1) := (hP (m + 1)).1
    have h2 : (seq (m + 1)).2 = σ m + 1 := by rw [hseqs]
    omega
  have hZmono : Monotone fun m => (seq m).1 := monotone_nat_of_le_succ fun m => by
    show (seq m).1 ⊆ (seq (m + 1)).1
    rw [hseqs]; exact Set.subset_union_left
  have hDZ : ∀ m m', m < m' → D m ⊆ (seq m').1 := fun m m' hmm' => by
    refine subset_trans ?_ (hZmono (Nat.succ_le_of_lt hmm'))
    show Df (seq m).1 (seq m).2 m ⊆ (seq (m + 1)).1
    rw [hseqs]; exact Set.subset_union_right
  refine ⟨σ, H, hσ, fun m x => (hP m).2.2.1 x, fun i j hij => ?_, fun m => (hP m).2.2.2.1⟩
  have key : ∀ a b, a < b → ∀ x, H a x = 0 ∨ H b x = 0 := by
    intro a b hab x
    by_cases hx : 0 < H a x
    · right
      exact (hP b).2.2.2.2.1 x (hDZ a b hab ((hP a).2.2.2.2.2.1 x hx))
    · left
      exact le_antisymm (not_lt.1 hx) ((hP a).2.2.1 x).1
  ext x
  simp only [ContinuousMap.inf_apply, ContinuousMap.zero_apply]
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · rcases key i j h x with h' | h'
    · rw [h', min_eq_left ((hP j).2.2.1 x).1]
    · rw [h', min_eq_right ((hP i).2.2.1 x).1]
  · rcases key j i h x with h' | h'
    · rw [h', min_eq_right ((hP i).2.2.1 x).1]
    · rw [h', min_eq_left ((hP j).2.2.1 x).1]

end GM
