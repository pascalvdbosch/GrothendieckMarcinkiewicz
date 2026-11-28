import GrothendieckMarcinkiewicz.Measure.RoydenGeneral
import GrothendieckMarcinkiewicz.Measure.Lemma42

/-!
# The isomorphism theorem for standard Borel spaces

**Thesis, Theorem 6.4** (measure-space form; Kechris, *Classical Descriptive Set Theory*,
Theorem 17.41). Let `Z` be a nonempty standard Borel space and `ρ` a σ-finite measure on `Z`
with null singletons. Then `(Z, ρ)` is isomorphic modulo null sets to `(0, ρ(Z))` with
Lebesgue measure.

Proof. Let `k(z)` be the index of the first spanning set of `ρ` containing `z`, and let
`g : Z → ℝ` be a measurable embedding. The map `e(z) = k(z) + 1 + h(g(z))`, with
`h = arctan/π + 1/2 : ℝ → (0, 1)`, is measurable and injective, hence a measurable embedding
(Lusin–Souslin). The image measure `ν = e_* ρ` lives on `(1, ∞)`, is finite on every
`(-∞, x]` (that set pulls back into the spanning set with index `⌊x⌋`), and has null
singletons. The cumulative-function isomorphism `isoCum` maps `ν` onto `[0, ν(ℝ))`, which
agrees with `(0, ρ(Z))` up to the point `0`.

Nonemptiness is needed: for empty `Z` there is no map `ℝ → Z`. (The statement imported
earlier as `Imported.IsoTheoremStd` omitted it and was therefore false.)
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace GM

section FirstIndex

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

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

end FirstIndex

/-- `h(x) = arctan(x)/π + 1/2`, an injection of `ℝ` into `(0, 1)`. -/
noncomputable def squash (x : ℝ) : ℝ := Real.arctan x / Real.pi + 1 / 2

theorem squash_pos (x : ℝ) : 0 < squash x := by
  have h := Real.neg_pi_div_two_lt_arctan x
  have : -(1 / 2) < Real.arctan x / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]; linarith
  unfold squash; linarith

theorem squash_lt_one (x : ℝ) : squash x < 1 := by
  have h := Real.arctan_lt_pi_div_two x
  have : Real.arctan x / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ Real.pi_pos]; linarith
  unfold squash; linarith

theorem squash_injective : Function.Injective squash := fun x y h => by
  unfold squash at h
  have : Real.arctan x / Real.pi = Real.arctan y / Real.pi := by linarith
  exact Real.arctan_injective ((div_left_inj₀ Real.pi_ne_zero).1 this)

theorem measurable_squash : Measurable squash :=
  ((Real.continuous_arctan.div_const _).add continuous_const).measurable

section Std

variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] (ρ : Measure Z) [SigmaFinite ρ]

/-- The embedding `e(z) = k(z) + 1 + h(g(z))`. -/
noncomputable def stdEmb (z : Z) : ℝ :=
  (firstIndex ρ z : ℝ) + 1 + squash (embeddingReal Z z)

theorem one_lt_stdEmb (z : Z) : 1 < stdEmb ρ z := by
  have := squash_pos (embeddingReal Z z)
  have : (0 : ℝ) ≤ firstIndex ρ z := Nat.cast_nonneg _
  unfold stdEmb; linarith

theorem measurable_stdEmb : Measurable (stdEmb ρ) :=
  (((measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp measurable_firstIndex).add
    measurable_const).add (measurable_squash.comp (measurableEmbedding_embeddingReal Z).measurable)

theorem injective_stdEmb : Function.Injective (stdEmb ρ) := by
  intro z w h
  unfold stdEmb at h
  have ha0 := squash_pos (embeddingReal Z z)
  have ha1 := squash_lt_one (embeddingReal Z z)
  have hb0 := squash_pos (embeddingReal Z w)
  have hb1 := squash_lt_one (embeddingReal Z w)
  have hk : firstIndex ρ z = firstIndex ρ w := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have : ((firstIndex ρ z : ℕ) : ℝ) + 1 ≤ firstIndex ρ w := by exact_mod_cast hlt
      linarith
    · have : ((firstIndex ρ w : ℕ) : ℝ) + 1 ≤ firstIndex ρ z := by exact_mod_cast hlt
      linarith
  rw [hk] at h
  exact (measurableEmbedding_embeddingReal Z).injective
    (squash_injective (by linarith))

theorem measurableEmbedding_stdEmb : MeasurableEmbedding (stdEmb ρ) :=
  (measurable_stdEmb ρ).measurableEmbedding (injective_stdEmb ρ)

theorem stdEmb_preimage_Iic (x : ℝ) : stdEmb ρ ⁻¹' Iic x ⊆ spanningSets ρ ⌊x⌋₊ := by
  intro z (hz : stdEmb ρ z ≤ x)
  have := squash_pos (embeddingReal Z z)
  have hk : (firstIndex ρ z : ℝ) ≤ x := by unfold stdEmb at hz; linarith
  exact (firstIndex_le_iff z _).1 (Nat.le_floor hk)

end Std

/-- `[0, m)` and `(0, m)` carry the same Lebesgue measure. -/
theorem restrict_tgtI (m : ℝ≥0∞) : volume.restrict (tgtI m) = μγ m := by
  refine Measure.restrict_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
  · refine measure_mono_null (fun y hy => ?_) (measure_singleton (0 : ℝ))
    obtain ⟨⟨hy0, hym⟩, hy⟩ := hy
    have : ¬ 0 < y := fun h => hy ⟨hym, h⟩
    exact le_antisymm (not_lt.1 this) hy0
  · refine measure_mono_null (fun y hy => ?_) measure_empty
    obtain ⟨⟨hym, hy0⟩, hy⟩ := hy
    exact hy ⟨le_of_lt hy0, hym⟩

/-- An isomorphism of the image of a measurable embedding transfers back. -/
theorem exists_iso_of_embedding {Z : Type*} [MeasurableSpace Z] [Nonempty Z] {ρ : Measure Z}
    {e : Z → ℝ} (he : MeasurableEmbedding e) {T : Measure ℝ} (I : AEIso (ρ.map e) T) :
    ∃ (φ : Z → ℝ) (χ : ℝ → Z), MeasurePreserving φ ρ T ∧ MeasurePreserving χ T ρ ∧
      (∀ᵐ z ∂ρ, χ (φ z) = z) ∧ ∀ᵐ t ∂T, φ (χ t) = t := by
  have hemp : MeasurePreserving e ρ (ρ.map e) := ⟨he.measurable, rfl⟩
  have hinvmp : MeasurePreserving he.invFun (ρ.map e) ρ := by
    refine ⟨he.measurable_invFun, ?_⟩
    rw [Measure.map_map he.measurable_invFun he.measurable]
    have : he.invFun ∘ e = id := funext fun z => he.leftInverse_invFun z
    rw [this, Measure.map_id]
  refine ⟨I.toFun ∘ e, he.invFun ∘ I.invFun, I.measurePreserving.comp hemp,
    hinvmp.comp I.measurePreserving_inv, ?_, ?_⟩
  · filter_upwards [hemp.quasiMeasurePreserving.ae I.left_inv] with z hz
    simp only [Function.comp_apply, hz]
    exact he.leftInverse_invFun z
  · have hrange : ∀ᵐ y ∂(ρ.map e), y ∈ range e := by
      rw [ae_iff, he.map_apply]
      refine measure_mono_null (fun z hz => ?_) measure_empty
      exact hz ⟨z, rfl⟩
    filter_upwards [I.measurePreserving_inv.quasiMeasurePreserving.ae hrange, I.right_inv]
      with t ht1 ht2
    obtain ⟨w, hw⟩ := ht1
    simp only [Function.comp_apply]
    rw [← hw, he.leftInverse_invFun w, hw, ht2]

/-- **The isomorphism theorem for standard Borel spaces.** -/
theorem isoTheoremStd {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    (ρ : Measure Z) [SigmaFinite ρ] [NullSingletonClass ρ] :
    ∃ (φ : Z → ℝ) (χ : ℝ → Z), MeasurePreserving φ ρ (μγ (ρ univ)) ∧
      MeasurePreserving χ (μγ (ρ univ)) ρ ∧ (∀ᵐ z ∂ρ, χ (φ z) = z) ∧
      ∀ᵐ t ∂(μγ (ρ univ)), φ (χ t) = t := by
  set e := stdEmb ρ
  have he : MeasurableEmbedding e := measurableEmbedding_stdEmb ρ
  set ν := ρ.map e
  have h0 : ν (Iic 0) = 0 := by
    rw [he.map_apply]
    refine measure_mono_null (fun z (hz : e z ≤ 0) => ?_) measure_empty
    have := one_lt_stdEmb ρ z
    linarith
  have hfin : ∀ x, ν (Iic x) ≠ ∞ := fun x => by
    rw [he.map_apply]
    exact ne_top_of_le_ne_top (measure_spanningSets_lt_top ρ _).ne
      (measure_mono (stdEmb_preimage_Iic ρ x))
  have : NullSingletonClass ν := ⟨fun x => by
    rw [he.map_apply]
    have hs : (e ⁻¹' {x}).Subsingleton := fun a (ha : e a = x) b (hb : e b = x) =>
      he.injective (ha.trans hb.symm)
    exact hs.measure_zero ρ⟩
  have hνu : ν univ = ρ univ := by rw [he.map_apply, preimage_univ]
  have I : AEIso ν (μγ (ρ univ)) := by
    rw [← restrict_tgtI, ← hνu]; exact isoCum h0 hfin
  exact exists_iso_of_embedding he I

end GM
