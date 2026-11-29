import GrothendieckMarcinkiewicz.Lattice.GrothendieckCriterion
import GrothendieckMarcinkiewicz.Lattice.Phillips
import GrothendieckMarcinkiewicz.Banach.Ch1Thesis

/-!
# Grothendieck's theorem (Theorem 1.31)

**Thesis, Theorem 1.31 (Grothendieck).** `C(K)` is a Grothendieck space for `K` Stonean. We prove
it for every compact Hausdorff `K` such that `C(K)` is Dedekind σ-complete (countable order bounded
families have suprema; this holds for Stonean `K`, and also for basically disconnected `K`).

Proof. Let `fₙ → 0` weak* in `C(K)'`. If `{fₙ}` were not relatively weakly compact, it would not be
almost order bounded (converse of Dunford–Pettis in `C(K)'`), so there are disjoint `h_m ∈ [0,1]`
and `b_m = f_{n_m}` with `|b_m(h_m)| ≥ γ` (`exists_testfun_of_not_isAlmostOrderBounded`); the
indices `n_m` tend to infinity since disjoint sequences in `[0, 1]` are weakly null (Lemma 2.5).
For `S ⊆ ℕ` let `g_S = sup_{k ∈ S} h_k`; then `S ↦ b_m(g_S)` is finitely additive and tends to `0`
for each `S`, so by Phillips' lemma `b_m(h_m) = b_m(g_{{m}}) → 0`, a contradiction. Hence `{fₙ}` is
relatively weakly compact, and a weak* null sequence with relatively weakly compact range is
weakly null (Lemma 1.10, `tendsto_weak_of_isRelWeaklyCompact`).
-/

open Filter Topology Set MeasureTheory

namespace GM

/-- In a lattice ordered group, the supremum of a set of positive elements disjoint from `g ≥ 0`
is disjoint from `g`. -/
theorem IsLUB.inf_eq_zero {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    {A : Set E} {a g : E} (ha : IsLUB A a) (hA : ∀ x ∈ A, 0 ≤ x ∧ x ⊓ g = 0) (ha0 : 0 ≤ a)
    (hg : 0 ≤ g) : a ⊓ g = 0 := by
  set h := a ⊓ g
  have hh0 : 0 ≤ h := le_inf ha0 hg
  have hub : a - h ∈ upperBounds A := by
    intro x hx
    obtain ⟨hx0, hxg⟩ := hA x hx
    have h1 : x ⊓ h = 0 :=
      le_antisymm ((inf_le_inf_left _ inf_le_right).trans hxg.le) (le_inf hx0 hh0)
    have h2 : x + h = x ⊔ h := by have := inf_add_sup x h; rw [h1, zero_add] at this; exact this.symm
    have h3 : x ⊔ h ≤ a := sup_le (ha.1 hx) inf_le_left
    rw [le_sub_iff_add_le, h2]; exact h3
  have := ha.2 hub
  exact le_antisymm ((add_le_iff_nonpos_right a).1 (le_sub_iff_add_le.1 this)) hh0

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]

section Glue

variable (hσ : ∀ f : ℕ → C(K, ℝ), BddAbove (range f) → ∃ g, IsLUB (range f) g)
  {h : ℕ → C(K, ℝ)} (h01 : ∀ k x, 0 ≤ h k x ∧ h k x ≤ 1) (hdis : ∀ i j, i ≠ j → h i ⊓ h j = 0)
include hσ h01 hdis

theorem bddAbove_glue (S : Set ℕ) [DecidablePred (· ∈ S)] :
    BddAbove (range fun k => if k ∈ S then h k else 0) :=
  ⟨1, by
    rintro _ ⟨k, rfl⟩
    intro x
    by_cases hk : k ∈ S <;> simp [hk, (h01 k x).2]⟩

end Glue

variable (hσ : ∀ f : ℕ → C(K, ℝ), BddAbove (range f) → ∃ g, IsLUB (range f) g)
include hσ

/-- **Thesis, Theorem 1.31 (Grothendieck).** If `C(K)` is Dedekind σ-complete (for instance `K`
Stonean), then `C(K)` is a Grothendieck space. -/
theorem thesis_theorem_1_31 : IsGrothendieck C(K, ℝ) := by
  classical
  letI : MeasurableSpace K := borel K
  haveI : BorelSpace K := ⟨rfl⟩
  refine isGrothendieck_iff_convergent.2 fun f f₀ hf => ?_
  -- it suffices to show the weak* null sequence `fₙ - f₀` has relatively weakly compact range
  set f' : ℕ → StrongDual ℝ C(K, ℝ) := fun n => f n - f₀
  have hf' : ∀ x, Tendsto (fun n => f' n x) atTop (𝓝 0) := fun x => by
    simpa [f'] using (hf x).sub_const (f₀ x)
  suffices hK : IsRelWeaklyCompact (range f') by
    intro Φ
    have := tendsto_weak_of_isRelWeaklyCompact (f₀ := 0) (by simpa using hf') hK Φ
    have h2 := this.add_const (Φ f₀)
    simpa [f'] using h2
  -- boundedness
  obtain ⟨M, hM⟩ := banach_steinhaus (g := f') fun x => by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ (hf' x))
    exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩
  set A : Set (LDual C(K, ℝ)) := LDual.ofDual '' range f'
  have hA : LDual.toDual '' A = range f' := by
    simp only [A, image_image]; exact Set.image_id' _
  rw [← hA]
  by_contra hnot
  have hnAOB : ¬ IsAlmostOrderBounded A := fun h => hnot
    (isRelWeaklyCompact_of_isAlmostOrderBounded h)
  have hbd : ∃ M', ∀ a ∈ A, ‖a‖ ≤ M' := ⟨M, by rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact hM n⟩
  obtain ⟨γ, hγ, hh, b, hbA, hh01, hhdis, hb⟩ :=
    exists_testfun_of_not_isAlmostOrderBounded hbd hnAOB
  choose idx hidx using fun m => (show ∃ n, LDual.ofDual (f' n) = b m by
    obtain ⟨_, ⟨n, rfl⟩, h⟩ := hbA m; exact ⟨n, h⟩)
  have hbval : ∀ m x, b m x = f' (idx m) x := fun m x => by rw [← hidx m]; rfl
  -- the test functions are weakly null (Lemma 2.5)
  have hh0 : ∀ m, 0 ≤ hh m := fun m x => (hh01 m x).1
  have hhabs : ∀ m, |hh m| ≤ 1 := fun m => by
    rw [abs_of_nonneg (hh0 m)]; exact fun x => (hh01 m x).2
  have hnull : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ Λ : StrongDual ℝ C(K, ℝ),
      Tendsto (fun k => Λ (hh (φ k))) atTop (𝓝 0) := fun φ hφ Λ =>
    thesis_lemma_2_5 (fun k => hh (φ k)) (v := 1) (fun k => hhabs _) (fun i j hij => by
      show |hh (φ i)| ⊓ |hh (φ j)| = 0
      rw [abs_of_nonneg (hh0 _), abs_of_nonneg (hh0 _)]
      exact hhdis _ _ (hφ.injective.ne hij)) Λ
  -- each index is used only finitely often
  have hfin : ∀ n, (setOf fun m => idx m = n).Finite := by
    intro n
    by_contra hinf
    have hinf' : (setOf fun m => idx m = n).Infinite := hinf
    set φ := Nat.nth fun m => idx m = n
    have hφ : StrictMono φ := Nat.nth_strictMono hinf'
    have hφn : ∀ k, idx (φ k) = n := fun k => Nat.nth_mem_of_infinite hinf' k
    have hlim := (hnull φ hφ (f' n)).abs
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (show |(0 : ℝ)| < γ by
      rw [abs_zero]; exact hγ))).exists
    have := hb (φ k)
    rw [hbval, hφn] at this
    linarith
  have hidx_tendsto : Tendsto idx atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    have hfinN : (⋃ n ∈ Finset.range N, setOf fun m => idx m = n).Finite :=
      (Finset.range N).finite_toSet.biUnion fun n _ => hfin n
    obtain ⟨B, hB⟩ := hfinN.bddAbove
    refine ⟨B + 1, fun m hm => ?_⟩
    by_contra hlt
    push Not at hlt
    have : m ∈ ⋃ n ∈ Finset.range N, setOf fun m => idx m = n :=
      mem_iUnion₂.2 ⟨idx m, Finset.mem_range.2 hlt, rfl⟩
    have := hB this
    omega
  -- gluing: `g_S = sup_{k ∈ S} h_k`
  have hglue : ∀ S : Set ℕ, ∃ g, IsLUB (range fun k => if k ∈ S then hh k else 0) g :=
    fun S => hσ _ (bddAbove_glue hσ hh01 hhdis S)
  choose g hg using hglue
  have hg0 : ∀ S, 0 ≤ g S := fun S => by
    have := (hg S).1 ⟨0, rfl⟩
    by_cases h0 : (0 : ℕ) ∈ S
    · simp only [h0, ite_true] at this; exact (hh0 0).trans this
    · simp only [h0, ite_false] at this; exact this
  have hg1 : ∀ S, g S ≤ 1 := fun S => (hg S).2 fun _ ⟨k, hk⟩ => by
    rw [← hk]; by_cases h : k ∈ S
    · simp only [h, ite_true]; exact fun x => (hh01 k x).2
    · simp only [h, ite_false]; exact fun x => zero_le_one
  have hgnorm : ∀ S, ‖g S‖ ≤ 1 := fun S =>
    (ContinuousMap.norm_le_one_iff_abs_le _).2 (by rw [abs_of_nonneg (hg0 S)]; exact hg1 S)
  have hgsingle : ∀ m, g {m} = hh m := by
    intro m
    refine (hg {m}).unique ⟨?_, fun u hu => hu ⟨m, by simp⟩⟩
    rintro _ ⟨k, rfl⟩
    by_cases hk : k = m
    · subst hk; simp
    · simp only [mem_singleton_iff, hk, ite_false]; exact hh0 m
  have hgdisj : ∀ k S, k ∉ S → hh k ⊓ g S = 0 := by
    intro k S hk
    rw [inf_comm]
    refine IsLUB.inf_eq_zero (hg S) (fun x hx => ?_) (hg0 S) (hh0 k)
    obtain ⟨j, rfl⟩ := hx
    by_cases hj : j ∈ S
    · simp only [hj, ite_true]
      exact ⟨hh0 j, hhdis j k (fun h => hk (h ▸ hj))⟩
    · simp only [hj, ite_false]; exact ⟨le_rfl, inf_eq_left.2 (hh0 k)⟩
  have hgadd : ∀ S T, Disjoint S T → g (S ∪ T) = g S + g T := by
    intro S T hST
    have hST0 : g S ⊓ g T = 0 := by
      refine IsLUB.inf_eq_zero (hg S) (fun x hx => ?_) (hg0 S) (hg0 T)
      obtain ⟨j, rfl⟩ := hx
      by_cases hj : j ∈ S
      · simp only [hj, ite_true]
        exact ⟨hh0 j, hgdisj j T (Set.disjoint_left.1 hST hj)⟩
      · simp only [hj, ite_false]; exact ⟨le_rfl, inf_eq_left.2 (hg0 T)⟩
    have hsup : g S + g T = g S ⊔ g T := by
      have := inf_add_sup (g S) (g T); rw [hST0, zero_add] at this; exact this.symm
    rw [hsup]
    refine (hg (S ∪ T)).unique ⟨?_, fun u hu => sup_le ((hg S).2 ?_) ((hg T).2 ?_)⟩
    · rintro _ ⟨k, rfl⟩
      by_cases hS : k ∈ S
      · have := (hg S).1 ⟨k, rfl⟩
        simp only [hS, ite_true, mem_union, true_or] at this ⊢
        exact this.trans le_sup_left
      by_cases hT : k ∈ T
      · have := (hg T).1 ⟨k, rfl⟩
        simp only [hT, ite_true, mem_union, or_true] at this ⊢
        exact this.trans le_sup_right
      · simp only [mem_union, hS, hT, or_self, ite_false]
        exact (hg0 S).trans le_sup_left
    · rintro _ ⟨k, rfl⟩
      by_cases hS : k ∈ S
      · have := hu ⟨k, rfl⟩
        simp only [mem_union, hS, true_or, ite_true] at this ⊢; exact this
      · simp only [hS, ite_false]
        have := hu ⟨k, rfl⟩
        by_cases hT : k ∈ T
        · simp only [mem_union, hT, or_true, ite_true] at this; exact (hh0 k).trans this
        · simp only [mem_union, hS, hT, or_self, ite_false] at this; exact this
    · rintro _ ⟨k, rfl⟩
      by_cases hT : k ∈ T
      · have := hu ⟨k, rfl⟩
        simp only [mem_union, hT, or_true, ite_true] at this ⊢; exact this
      · simp only [hT, ite_false]
        have := hu ⟨k, rfl⟩
        by_cases hS : k ∈ S
        · simp only [mem_union, hS, true_or, ite_true] at this; exact (hh0 k).trans this
        · simp only [mem_union, hS, hT, or_self, ite_false] at this; exact this
  -- Phillips' lemma
  set ν : ℕ → Set ℕ → ℝ := fun m S => b m (g S)
  have hνadd : ∀ m, IsFinAdd (ν m) := fun m S T hST => by
    simp only [ν, hgadd S T hST, map_add]
  have hνB : ∀ m S, |ν m S| ≤ M := fun m S => by
    simp only [ν, hbval, ← Real.norm_eq_abs]
    calc ‖f' (idx m) (g S)‖ ≤ ‖f' (idx m)‖ * ‖g S‖ := (f' (idx m)).le_opNorm _
      _ ≤ M * 1 := mul_le_mul (hM _) (hgnorm S) (norm_nonneg _) ((norm_nonneg _).trans (hM 0))
      _ = M := mul_one M
  have hνconv : ∀ S, Tendsto (fun m => ν m S) atTop (𝓝 0) := fun S => by
    simp only [ν, hbval]
    exact (hf' (g S)).comp hidx_tendsto
  have hdiag := phillips_diag ν hνadd hνB hνconv
  obtain ⟨m, hm⟩ := (hdiag.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < γ by
    rw [abs_zero]; exact hγ))).exists
  simp only [ν, hgsingle] at hm
  linarith [hb m]

/-! ### Stonean spaces -/

/-- In an extremally disconnected compact space, countable order bounded families in `C(K)` have
suprema (Stone; the supremum is the regularization `g(x) = sup {r : x ∈ closure {h > r}}` of the
pointwise supremum `h`). -/
omit hσ in
theorem exists_isLUB_of_extremallyDisconnected [ExtremallyDisconnected K] (f : ℕ → C(K, ℝ))
    (hf : BddAbove (range f)) : ∃ g, IsLUB (range f) g := by
  classical
  obtain ⟨B, hB⟩ := hf
  have hfB : ∀ n x, f n x ≤ ‖B‖ := fun n x =>
    ((hB ⟨n, rfl⟩) x).trans ((le_abs_self _).trans (by
      rw [← Real.norm_eq_abs]; exact B.norm_coe_le_norm x))
  have hbdd : ∀ x, BddAbove (range fun n => f n x) := fun x => ⟨‖B‖, by
    rintro _ ⟨n, rfl⟩; exact hfB n x⟩
  set h : K → ℝ := fun x => ⨆ n, f n x
  have hle_h : ∀ n x, f n x ≤ h x := fun n x => le_ciSup (hbdd x) n
  set U : ℝ → Set K := fun r => {y | r < h y}
  have hUopen : ∀ r, IsOpen (U r) := by
    intro r
    have : U r = ⋃ n, {y | r < f n y} := by
      ext y; simp only [U, mem_setOf_eq, mem_iUnion]; exact lt_ciSup_iff (hbdd y)
    rw [this]; exact isOpen_iUnion fun n => isOpen_lt continuous_const (f n).continuous
  set V : ℝ → Set K := fun r => closure (U r)
  have hVopen : ∀ r, IsOpen (V r) := fun r => ExtremallyDisconnected.open_closure _ (hUopen r)
  have hVclosed : ∀ r, IsClosed (V r) := fun r => isClosed_closure
  have hVanti : ∀ r r', r ≤ r' → V r' ⊆ V r := fun r r' hrr' =>
    closure_mono fun y (hy : r' < h y) => (lt_of_le_of_lt hrr' hy : r < h y)
  set c := -‖f 0‖ - 1
  have hVc : ∀ x, x ∈ V c := fun x => subset_closure (show c < h x from by
    have := hle_h 0 x
    have := neg_abs_le (f 0 x)
    have := (f 0).norm_coe_le_norm x
    rw [Real.norm_eq_abs] at this
    simp only [c]; linarith)
  have hVB : ∀ r, ‖B‖ ≤ r → V r = ∅ := fun r hr => by
    have : U r = ∅ := eq_empty_of_forall_notMem fun y (hy : r < h y) => by
      have : h y ≤ ‖B‖ := ciSup_le fun n => hfB n y
      linarith
    simp only [V, this, closure_empty]
  set R : K → Set ℝ := fun x => {r | x ∈ V r}
  have hRne : ∀ x, (R x).Nonempty := fun x => ⟨c, hVc x⟩
  have hRbdd : ∀ x, BddAbove (R x) := fun x => ⟨‖B‖, fun r hr => by
    by_contra h'; push Not at h'
    have hV := hVB r h'.le
    have hr' : x ∈ V r := hr
    rw [hV] at hr'
    exact hr'⟩
  set g : K → ℝ := fun x => sSup (R x)
  have hgt : ∀ x s, s < g x ↔ ∃ r, s < r ∧ x ∈ V r := by
    intro x s
    constructor
    · intro hs
      obtain ⟨r, hr, hsr⟩ := exists_lt_of_lt_csSup (hRne x) hs
      exact ⟨r, hsr, hr⟩
    · rintro ⟨r, hsr, hr⟩
      exact lt_of_lt_of_le hsr (le_csSup (hRbdd x) hr)
  have hlt : ∀ x s, g x < s ↔ ∃ s', s' < s ∧ x ∉ V s' := by
    intro x s
    constructor
    · intro hs
      obtain ⟨s', h1, h2⟩ := exists_between hs
      refine ⟨s', h2, fun hx => ?_⟩
      have := le_csSup (hRbdd x) hx
      linarith
    · rintro ⟨s', hs', hx⟩
      refine lt_of_le_of_lt (csSup_le (hRne x) fun r hr => ?_) hs'
      by_contra h'; push Not at h'
      exact hx (hVanti s' r h'.le hr)
  have hgcont : Continuous g := by
    refine continuous_iff_continuousAt.2 fun x => tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · obtain ⟨r, har, hr⟩ := (hgt x a).1 ha
      filter_upwards [(hVopen r).mem_nhds hr] with y hy
      exact (hgt y a).2 ⟨r, har, hy⟩
    · obtain ⟨s', hs', hx⟩ := (hlt x b).1 hb
      filter_upwards [(hVclosed s').isOpen_compl.mem_nhds hx] with y hy
      exact (hlt y b).2 ⟨s', hs', hy⟩
  refine ⟨⟨g, hgcont⟩, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩ x
    show f n x ≤ g x
    refine le_of_forall_lt fun r hr => (hgt x r).2 ?_
    obtain ⟨r', hr1, hr2⟩ := exists_between hr
    exact ⟨r', hr1, subset_closure (show r' < h x from lt_of_lt_of_le hr2 (hle_h n x))⟩
  · intro u hu x
    show g x ≤ u x
    refine csSup_le (hRne x) fun r hr => ?_
    have hsub : V r ⊆ {y | r ≤ u y} := closure_minimal (fun y (hy : r < h y) => by
      have : h y ≤ u y := ciSup_le fun n => (hu ⟨n, rfl⟩) y
      exact (hy.trans_le this).le) (isClosed_le continuous_const u.continuous)
    exact hsub hr

/-- **Thesis, Theorem 1.31 (Grothendieck)**, for Stonean (extremally disconnected compact
Hausdorff) `K`. -/
omit hσ in
theorem thesis_theorem_1_31_stonean [ExtremallyDisconnected K] : IsGrothendieck C(K, ℝ) :=
  thesis_theorem_1_31 exists_isLUB_of_extremallyDisconnected

end GM
