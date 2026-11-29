import GrothendieckMarcinkiewicz.Lattice.LSpace

/-!
# The L-space `ca(Σ)` (Definition 2.16, Lemma 2.17)

**Thesis, Definition 2.16.** The signed measures `ca(Σ)` on a σ-algebra, ordered setwise, form a
vector lattice with
`(μ ⊔ ν)(A) = sup_{B ⊆ A} (μ(B) + ν(A \ B))`, `|μ|(A) = sup_{B ⊆ A} (μ(B) - μ(A \ B))`.

**Thesis, Lemma 2.17.** With `‖μ‖ = |μ|(X)` it is an L-space.

The type synonym `CA X` of Mathlib's `SignedMeasure X` carries the lattice operations
`μ ⊔ ν = ν + (μ - ν)⁺`, where `ρ⁺` is the positive part of the Jordan decomposition (the
restriction of `ρ` to a Hahn positive set). The norm is the total variation.
-/

open MeasureTheory Set Filter Topology

namespace GM

variable (X : Type*) [MeasurableSpace X]

/-- **Thesis, Definition 2.16**: the space `ca(Σ)` of signed (countably additive, real valued)
measures. -/
def CA : Type _ := SignedMeasure X

namespace CA

variable {X}

instance : AddCommGroup (CA X) := inferInstanceAs (AddCommGroup (SignedMeasure X))
instance : Module ℝ (CA X) := inferInstanceAs (Module ℝ (SignedMeasure X))
instance : PartialOrder (CA X) := inferInstanceAs (PartialOrder (SignedMeasure X))

/-- The underlying signed measure. -/
def toSM (μ : CA X) : SignedMeasure X := μ
/-- A signed measure as an element of `ca(Σ)`. -/
def ofSM (μ : SignedMeasure X) : CA X := μ

@[simp] theorem toSM_ofSM (μ : SignedMeasure X) : toSM (ofSM μ) = μ := rfl
@[simp] theorem ofSM_toSM (μ : CA X) : ofSM (toSM μ) = μ := rfl
@[simp] theorem toSM_add (μ ν : CA X) : toSM (μ + ν) = toSM μ + toSM ν := rfl
@[simp] theorem toSM_sub (μ ν : CA X) : toSM (μ - ν) = toSM μ - toSM ν := rfl
@[simp] theorem toSM_neg (μ : CA X) : toSM (-μ) = -toSM μ := rfl
@[simp] theorem toSM_zero : toSM (0 : CA X) = 0 := rfl
@[simp] theorem toSM_smul (c : ℝ) (μ : CA X) : toSM (c • μ) = c • toSM μ := rfl

theorem ext {μ ν : CA X} (h : ∀ A, MeasurableSet A → toSM μ A = toSM ν A) : μ = ν :=
  VectorMeasure.ext h

theorem le_iff {μ ν : CA X} : μ ≤ ν ↔ ∀ A, MeasurableSet A → toSM μ A ≤ toSM ν A := Iff.rfl

theorem apply_union {μ : CA X} {A B : Set X} (hAB : Disjoint A B) (hA : MeasurableSet A)
    (hB : MeasurableSet B) : toSM μ (A ∪ B) = toSM μ A + toSM μ B :=
  VectorMeasure.of_union hAB hA hB

theorem apply_split (μ : CA X) {A i : Set X} (hA : MeasurableSet A) (hi : MeasurableSet i) :
    toSM μ A = toSM μ (i ∩ A) + toSM μ (A \ i) := by
  rw [← apply_union (Disjoint.mono_left inter_subset_left disjoint_sdiff_right)
    (hi.inter hA) (hA.diff hi)]
  congr 1; ext x; simp only [mem_union, mem_inter_iff, mem_diff]; tauto

/-! ### The positive part -/

/-- The positive part `μ⁺` of the Jordan decomposition. -/
noncomputable def pos (μ : CA X) : CA X :=
  ofSM (toSM μ).toJordanDecomposition.posPart.toSignedMeasure

/-- Hahn decomposition: `μ⁺(A) = μ(i ∩ A)` for a positive set `i` with negative complement. -/
theorem pos_spec (μ : CA X) : ∃ i, MeasurableSet i ∧
    (∀ A, MeasurableSet A → toSM (pos μ) A = toSM μ (i ∩ A)) ∧
    (∀ A, MeasurableSet A → A ⊆ i → 0 ≤ toSM μ A) ∧
    (∀ A, MeasurableSet A → A ⊆ iᶜ → toSM μ A ≤ 0) := by
  obtain ⟨i, hi₁, hi₂, hi₃, hμ, -⟩ := (toSM μ).toJordanDecomposition_spec
  refine ⟨i, hi₁, fun A hA => ?_, fun A hA hAi => ?_, fun A hA hAi => ?_⟩
  · simp only [pos, toSM_ofSM]
    rw [Measure.toSignedMeasure_apply_measurable hA, hμ,
      SignedMeasure.toMeasureOfZeroLE_real_apply _ hi₂ hi₁ hA]
  · have := (VectorMeasure.restrict_le_restrict_iff _ _ hi₁).1 hi₂ hA hAi
    simpa using this
  · have := (VectorMeasure.restrict_le_restrict_iff _ _ hi₁.compl).1 hi₃ hA hAi
    simpa using this

theorem le_pos (μ : CA X) : μ ≤ pos μ := le_iff.2 fun A hA => by
  obtain ⟨i, hi, hpos, -, hneg⟩ := pos_spec μ
  rw [hpos A hA, apply_split μ hA hi]
  linarith [hneg (A \ i) (hA.diff hi) fun x hx => hx.2]

theorem pos_nonneg (μ : CA X) : 0 ≤ pos μ := le_iff.2 fun A hA => by
  obtain ⟨i, hi, hpos, hP, -⟩ := pos_spec μ
  rw [hpos A hA]
  exact hP _ (hi.inter hA) inter_subset_left

theorem pos_le {μ σ : CA X} (h0 : 0 ≤ σ) (h : μ ≤ σ) : pos μ ≤ σ := le_iff.2 fun A hA => by
  obtain ⟨i, hi, hpos, -, -⟩ := pos_spec μ
  rw [hpos A hA, apply_split σ hA hi]
  have h1 := le_iff.1 h _ (hi.inter hA)
  have h2 := le_iff.1 h0 _ (hA.diff hi)
  simp only [toSM_zero, FunLike.coe_zero, Pi.zero_apply] at h2
  linarith

/-! ### The lattice -/

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (CA X) where
  add_le_add_left a b h c := le_iff.2 fun A hA => by
    have := le_iff.1 h A hA
    simp only [toSM_add, FunLike.coe_add, Pi.add_apply]
    linarith


noncomputable instance instLattice : Lattice (CA X) where
  sup μ ν := ν + pos (μ - ν)
  le_sup_left μ ν := by
    have := le_pos (μ - ν)
    show μ ≤ ν + pos (μ - ν)
    rw [← sub_le_iff_le_add']; exact this
  le_sup_right μ ν := le_add_of_nonneg_right (pos_nonneg _)
  sup_le μ ν σ hμ hν := by
    show ν + pos (μ - ν) ≤ σ
    rw [← le_sub_iff_add_le']
    exact pos_le (sub_nonneg.2 hν) (sub_le_sub_right hμ ν)
  inf μ ν := μ - pos (μ - ν)
  inf_le_left μ ν := sub_le_self _ (pos_nonneg _)
  inf_le_right μ ν := by
    show μ - pos (μ - ν) ≤ ν
    rw [sub_le_comm]; exact le_pos _
  le_inf σ μ ν hμ hν := by
    show σ ≤ μ - pos (μ - ν)
    rw [le_sub_comm]
    exact pos_le (sub_nonneg.2 hμ) (sub_le_sub_left hν μ)

theorem sup_def (μ ν : CA X) : μ ⊔ ν = ν + pos (μ - ν) := rfl
theorem inf_def (μ ν : CA X) : μ ⊓ ν = μ - pos (μ - ν) := rfl

theorem posPart_eq (μ : CA X) : μ⁺ = pos μ := by
  rw [posPart_def, sup_def, sub_zero, zero_add]

theorem negPart_eq (μ : CA X) : μ⁻ = pos (-μ) := by
  rw [negPart_def, sup_def, sub_zero, zero_add]

/-- `μ⁺(A) = max_{B ⊆ A} μ(B)`. -/
theorem isGreatest_pos (μ : CA X) {A : Set X} (hA : MeasurableSet A) :
    IsGreatest ((fun B => toSM μ B) '' {B | MeasurableSet B ∧ B ⊆ A}) (toSM (pos μ) A) := by
  obtain ⟨i, hi, hpos, hP, -⟩ := pos_spec μ
  refine ⟨⟨i ∩ A, ⟨hi.inter hA, inter_subset_right⟩, (hpos A hA).symm⟩, ?_⟩
  rintro _ ⟨B, ⟨hB, hBA⟩, rfl⟩
  have h1 := le_iff.1 (le_pos μ) B hB
  have h2 : toSM (pos μ) B ≤ toSM (pos μ) A := by
    rw [apply_split (pos μ) hA hB, inter_eq_left.2 hBA]
    have := le_iff.1 (pos_nonneg μ) _ (hA.diff hB)
    simp only [toSM_zero, FunLike.coe_zero, Pi.zero_apply] at this
    linarith
  exact h1.trans h2

/-- **Definition 2.16, supremum formula**: `(μ ⊔ ν)(A) = max_{B ⊆ A} (μ(B) + ν(A \ B))`. -/
theorem isGreatest_sup (μ ν : CA X) {A : Set X} (hA : MeasurableSet A) :
    IsGreatest ((fun B => toSM μ B + toSM ν (A \ B)) '' {B | MeasurableSet B ∧ B ⊆ A})
      (toSM (μ ⊔ ν) A) := by
  obtain ⟨⟨B, ⟨hB, hBA⟩, hBeq⟩, hmax⟩ := isGreatest_pos (μ - ν) hA
  have hsplit : ∀ B, MeasurableSet B → B ⊆ A → toSM ν A = toSM ν B + toSM ν (A \ B) := fun B hB hBA => by
    rw [apply_split ν hA hB, inter_eq_left.2 hBA]
  refine ⟨⟨B, ⟨hB, hBA⟩, ?_⟩, ?_⟩
  · simp only [sup_def, toSM_add, FunLike.coe_add, Pi.add_apply, ← hBeq, toSM_sub,
      FunLike.coe_sub, Pi.sub_apply]
    rw [hsplit B hB hBA]; ring
  · rintro _ ⟨C, ⟨hC, hCA⟩, rfl⟩
    have := hmax ⟨C, ⟨hC, hCA⟩, rfl⟩
    simp only [toSM_sub, FunLike.coe_sub, Pi.sub_apply] at this
    simp only [sup_def, toSM_add, FunLike.coe_add, Pi.add_apply]
    rw [hsplit C hC hCA]; linarith

/-- **Definition 2.16, variation formula**: `|μ|(A) = max_{B ⊆ A} (μ(B) - μ(A \ B))`. -/
theorem isGreatest_abs (μ : CA X) {A : Set X} (hA : MeasurableSet A) :
    IsGreatest ((fun B => toSM μ B - toSM μ (A \ B)) '' {B | MeasurableSet B ∧ B ⊆ A})
      (toSM |μ| A) := by
  have h := isGreatest_sup μ (-μ) hA
  simp only [toSM_neg, FunLike.coe_neg, Pi.neg_apply, ← sub_eq_add_neg] at h
  exact h

/-! ### The total variation norm -/

theorem pos_neg (μ : CA X) :
    pos (-μ) = ofSM (toSM μ).toJordanDecomposition.negPart.toSignedMeasure := by
  simp only [pos, toSM_neg, SignedMeasure.toJordanDecomposition_neg,
    JordanDecomposition.neg_posPart]

theorem abs_apply (μ : CA X) {A : Set X} (hA : MeasurableSet A) :
    toSM |μ| A = (toSM μ).totalVariation.real A := by
  rw [← posPart_add_negPart, posPart_eq, negPart_eq, pos_neg, toSM_add, FunLike.coe_add,
    Pi.add_apply, pos, toSM_ofSM, toSM_ofSM, Measure.toSignedMeasure_apply_measurable hA,
    Measure.toSignedMeasure_apply_measurable hA, SignedMeasure.totalVariation,
    measureReal_add_apply]

theorem totalVariation_real_add_le (μ ν : SignedMeasure X) (A : Set X) :
    (μ + ν).totalVariation.real A ≤ μ.totalVariation.real A + ν.totalVariation.real A := by
  have h : (μ + ν).totalVariation ≤ μ.totalVariation + ν.totalVariation := by
    simpa only [SignedMeasure.totalVariation_eq_variation] using
      VectorMeasure.variation_add_le (μ := μ) (ν := ν)
  rw [← measureReal_add_apply, measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (h A)

/-- The total variation norm, as a group norm. -/
noncomputable def caNorm : AddGroupNorm (CA X) where
  toFun μ := (toSM μ).totalVariation.real univ
  map_zero' := by simp [SignedMeasure.totalVariation_zero]
  add_le' μ ν := totalVariation_real_add_le (toSM μ) (toSM ν) univ
  neg' μ := by simp [SignedMeasure.totalVariation_neg]
  eq_zero_of_map_eq_zero' μ h := by
    have h1 : (toSM μ).totalVariation univ = 0 := by
      rwa [measureReal_eq_zero_iff] at h
    rw [SignedMeasure.totalVariation_eq_variation] at h1
    have : VectorMeasure.etvDist (toSM μ) 0 = 0 := by rwa [VectorMeasure.etvDist_zero_right]
    exact (VectorMeasure.etvDist_eq_zero_iff _ _).1 this

noncomputable instance : NormedAddCommGroup (CA X) := caNorm.toNormedAddCommGroup

theorem norm_def (μ : CA X) : ‖μ‖ = (toSM μ).totalVariation.real univ := rfl

noncomputable instance : NormedSpace ℝ (CA X) where
  norm_smul_le c μ := by
    rw [norm_def, norm_def, toSM_smul, SignedMeasure.totalVariation_eq_variation,
      SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_smul]
    simp [measureReal_def, Real.norm_eq_abs]

/-- **Lemma 2.17**: `‖μ‖ = |μ|(X)`. -/
theorem norm_eq_abs_apply (μ : CA X) : ‖μ‖ = toSM |μ| univ := by
  rw [norm_def, abs_apply μ MeasurableSet.univ]

theorem norm_eq_apply {μ : CA X} (hμ : 0 ≤ μ) : ‖μ‖ = toSM μ univ := by
  rw [norm_eq_abs_apply, abs_of_nonneg hμ]

instance instHasSolidNorm : HasSolidNorm (CA X) where
  solid μ ν h := by
    rw [norm_eq_abs_apply, norm_eq_abs_apply]
    exact le_iff.1 h univ MeasurableSet.univ

/-- **Thesis, Lemma 2.17** (additivity of the norm on the positive cone). -/
theorem isLSpace : IsLSpace (CA X) := fun μ ν hμ hν => by
  rw [norm_eq_apply (add_nonneg hμ hν), norm_eq_apply hμ, norm_eq_apply hν, toSM_add,
    FunLike.coe_add, Pi.add_apply]

end CA

end GM
