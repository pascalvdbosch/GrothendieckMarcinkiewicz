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

end GM
