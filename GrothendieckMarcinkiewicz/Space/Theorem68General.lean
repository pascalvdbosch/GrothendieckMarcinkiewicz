import GrothendieckMarcinkiewicz.Space.Theorem68
import GrothendieckMarcinkiewicz.Banach.Lemma130

/-!
# Theorem 6.8 for arbitrary σ-finite measure spaces

**Thesis, Proposition 6.7, step 3, and Theorem 6.8 / Corollary 6.9 in full generality.**

Given a sequence `(fₙ)` in `M_ψ(μ)`, choose measurable representatives `f̃ₙ` and let `k(x)` be
the index of the first spanning set of `μ` containing `x`. The measurable map
`H x = (f̃ₙ(x))ₙ ⊕ k(x)` into the standard Borel space `(ℕ ⊕ Unit) → ℝ` pushes `μ` to a
σ-finite measure `ν`. Composition with `H` is an isometry `M_ψ(ν) → M_ψ(μ)` whose range is a
closed subspace containing every `fₙ` (the coordinate functions are mapped to the `fₙ`), and
`M_ψ(ν)` is Grothendieck by the standard Borel case. Lemma 1.30 concludes. This replaces the
thesis's countably generated sub-σ-algebra with the factorization through `H`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GM

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] {ψ : ℝ → ℝ}

/-- The index of the first spanning set containing `x`. -/
noncomputable def firstIndex (μ : Measure X) [SigmaFinite μ] (x : X) : ℕ := by
  classical
  exact Nat.find (⟨_, mem_spanningSetsIndex μ x⟩ : ∃ n, x ∈ spanningSets μ n)

theorem firstIndex_le_iff (x : X) (m : ℕ) : firstIndex μ x ≤ m ↔ x ∈ spanningSets μ m := by
  classical
  unfold firstIndex
  rw [Nat.find_le_iff]
  constructor
  · rintro ⟨n, hn, hx⟩; exact monotone_spanningSets μ hn hx
  · intro hx; exact ⟨m, le_rfl, hx⟩

theorem measurable_firstIndex : Measurable (firstIndex μ) := by
  refine measurable_to_countable' fun m => ?_
  have : firstIndex μ ⁻¹' {m} =
      spanningSets μ m \ (if m = 0 then ∅ else spanningSets μ (m - 1)) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff]
    split_ifs with hm
    · subst hm
      constructor
      · intro h; exact ⟨(firstIndex_le_iff x 0).1 h.le, notMem_empty x⟩
      · rintro ⟨h, -⟩; exact Nat.le_zero.1 ((firstIndex_le_iff x 0).2 h)
    · rw [← firstIndex_le_iff x m, ← firstIndex_le_iff x (m - 1)]; omega
  rw [this]
  split_ifs
  · exact (measurableSet_spanningSets μ m).diff MeasurableSet.empty
  · exact (measurableSet_spanningSets μ m).diff (measurableSet_spanningSets μ _)

/-- **Reduction to standard Borel spaces** (via Lemma 1.30). -/
theorem MSp.isGrothendieck_of_standard (h127 : Imported.Theorem127)
    (hall : ∀ (ν : Measure ((ℕ ⊕ Unit) → ℝ)) [SigmaFinite ν], ν univ = μ univ →
      IsGrothendieck (MSp ν ψ)) : IsGrothendieck (MSp μ ψ) := by
  refine thesis_lemma_1_30 h127 fun f => ?_
  -- measurable representatives and the map `H`
  set r : ℕ → X → ℝ := fun n => (f n : X →ₘ[μ] ℝ).aestronglyMeasurable.mk _
  have hr : ∀ n, Measurable (r n) := fun n =>
    (f n : X →ₘ[μ] ℝ).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hrf : ∀ n, (f n : X →ₘ[μ] ℝ) =ᵐ[μ] r n := fun n =>
    (f n : X →ₘ[μ] ℝ).aestronglyMeasurable.ae_eq_mk
  set H : X → (ℕ ⊕ Unit) → ℝ := fun x => Sum.elim (fun n => r n x) fun _ => (firstIndex μ x : ℝ)
  have hH : Measurable H := by
    rw [measurable_pi_iff]
    rintro (n | u)
    · exact hr n
    · exact (measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp (measurable_firstIndex (μ := μ))
  set ν := Measure.map H μ
  have hHmp : MeasurePreserving H μ ν := ⟨hH, rfl⟩
  -- `ν` is σ-finite
  have hT : ∀ m : ℕ, H ⁻¹' {z | z (Sum.inr ()) ≤ m} = spanningSets μ m := by
    intro m; ext x
    show (firstIndex μ x : ℝ) ≤ m ↔ _
    rw [Nat.cast_le]; exact firstIndex_le_iff x m
  have hTm : ∀ m : ℕ, MeasurableSet {z : (ℕ ⊕ Unit) → ℝ | z (Sum.inr ()) ≤ m} := fun m =>
    measurableSet_le (measurable_pi_apply _) measurable_const
  have : SigmaFinite ν := Measure.FiniteSpanningSetsIn.sigmaFinite (C := univ)
    { set := fun m => {z | z (Sum.inr ()) ≤ m}
      set_mem := fun _ => mem_univ _
      finite := fun m => by
        rw [Measure.map_apply hH (hTm m), hT]; exact measure_spanningSets_lt_top μ m
      spanning := by
        ext z
        simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
        exact exists_nat_ge _ }
  have hνuniv : ν univ = μ univ := by rw [Measure.map_apply hH MeasurableSet.univ, preimage_univ]
  have hG := hall ν hνuniv
  -- the coordinate functions
  set g : ℕ → ((ℕ ⊕ Unit) → ℝ) →ₘ[ν] ℝ := fun n =>
    AEEqFun.mk (fun z => z (Sum.inl n)) (measurable_pi_apply _).aestronglyMeasurable
  have hgf : ∀ n, AEEqFun'.compMP hHmp (g n) = (f n : X →ₘ[μ] ℝ) := by
    intro n
    rw [AEEqFun.ext_iff]
    filter_upwards [AEEqFun'.coeFn_compMP hHmp (g n), AEEqFun'.ae_compMP hHmp
      (AEEqFun.coeFn_mk (fun z : (ℕ ⊕ Unit) → ℝ => z (Sum.inl n))
        (measurable_pi_apply _).aestronglyMeasurable), hrf n] with x h1 h2 h3
    rw [h1, Function.comp_apply, h2, h3]
    rfl
  have hgmem : ∀ n, g n ∈ MSubmodule ν ψ := fun n => by
    show mnorm ν ψ (g n) < ⊤
    rw [← AEEqFun'.mnorm_compMP hHmp, hgf]; exact (f n).2
  -- the closed subspace
  set T := MSp.compMPL (ψ := ψ) hHmp
  have hiso : Isometry T := AddMonoidHomClass.isometry_of_norm T (MSp.norm_compMPL hHmp)
  set F : Submodule ℝ (MSp μ ψ) := LinearMap.range T.toLinearMap
  have hFc : IsClosed (F : Set (MSp μ ψ)) := by
    have : (F : Set (MSp μ ψ)) = range T := by ext; simp [F]
    rw [this]; exact hiso.isClosedEmbedding.isClosed_range
  have : CompleteSpace F := hFc.completeSpace_coe
  have hinj : Function.Injective T.toLinearMap := hiso.injective
  set e := LinearEquiv.ofInjective T.toLinearMap hinj
  have he : ∀ x, ‖e x‖ = ‖x‖ := fun x => by
    rw [show ‖e x‖ = ‖T x‖ from rfl, MSp.norm_compMPL]
  refine ⟨F, hFc, hG.of_equiv (e.toContinuousLinearEquivOfBounds 1 1
    (fun x => by rw [he, one_mul]) (fun y => by
      have := he (e.symm y)
      rw [LinearEquiv.apply_symm_apply] at this
      rw [one_mul, ← this])), fun n => ⟨⟨g n, hgmem n⟩, Subtype.ext (hgf n)⟩⟩

/-- **Thesis, Theorem 6.8, condition (20)**, for every σ-finite measure space. -/
theorem thesis_theorem_6_8_general (h127 : Imported.Theorem127)
    (hstd : Imported.IsoTheoremStd) (hiso : Imported.IsoTheorem)
    (hK : Imported.KuehnSufficiency (MSp (μγ (μ univ)) ψ))
    (h233 : Imported.Prop233 (MSp (μγ (μ univ)) ψ))
    (h27 : Imported.Theorem27 (MSp (μγ (μ univ)) ψ)) (hψ : IsGauge ψ)
    (hgap : ∃ s > 1, LowerGap ψ s) : IsGrothendieck (MSp μ ψ) := by
  refine MSp.isGrothendieck_of_standard h127 fun ν _ hν => ?_
  rw [← hν] at hK h233 h27
  exact thesis_theorem_6_8 hstd hiso hK h233 h27 hψ hgap

/-- **Thesis, Theorem 6.8, finite measure**, for every finite measure space. -/
theorem thesis_theorem_6_8_general_finite (h127 : Imported.Theorem127)
    (hstd : Imported.IsoTheoremStd) (hiso : Imported.IsoTheorem)
    {γr : ℝ} (hγr : 0 < γr) (hμ : μ univ = ENNReal.ofReal γr)
    (hK : Imported.KuehnSufficiency (MSp (μγ (ENNReal.ofReal γr)) fun t => ψ t + t))
    (h233 : Imported.Prop233 (MSp (μγ (ENNReal.ofReal γr)) fun t => ψ t + t))
    (h27 : Imported.Theorem27 (MSp (μγ (ENNReal.ofReal γr)) fun t => ψ t + t))
    (hψ : IsGauge ψ) {s : ℝ} (hs : 1 < s) (h0 : LowerGapAtZero ψ s) :
    IsGrothendieck (MSp μ ψ) :=
  MSp.isGrothendieck_of_standard h127 fun _ _ hν =>
    thesis_theorem_6_8_finite hstd hiso hγr (hν.trans hμ) hK h233 h27 hψ hs h0

/-- **Thesis, Corollary 6.9**: weak `Lᵖ(μ)` is Grothendieck for every σ-finite measure. -/
theorem thesis_corollary_6_9_general (h127 : Imported.Theorem127)
    (hstd : Imported.IsoTheoremStd) (hiso : Imported.IsoTheorem) {p : ℝ} (hp : 1 < p)
    (hK : Imported.KuehnSufficiency (MSp (μγ (μ univ)) fun t => t ^ (1 / p)))
    (h233 : Imported.Prop233 (MSp (μγ (μ univ)) fun t => t ^ (1 / p)))
    (h27 : Imported.Theorem27 (MSp (μγ (μ univ)) fun t => t ^ (1 / p))) :
    IsGrothendieck (MSp μ fun t => t ^ (1 / p)) :=
  thesis_theorem_6_8_general h127 hstd hiso hK h233 h27 (isGauge_rpow hp)
    ⟨2, one_lt_two, lowerGap_rpow hp⟩

end GM
