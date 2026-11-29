import GrothendieckMarcinkiewicz.Lattice.CaComplete
import GrothendieckMarcinkiewicz.Lattice.SignedRMK
import GrothendieckMarcinkiewicz.Lattice.PrincipalIdeal

/-!
# Regular signed measures as the dual of `C(K)` (Definition 2.18, Theorem 2.19)

**Thesis, Definition 2.18.** `μ ∈ ca(K)` is regular if `|μ|` is inner regular by compact sets and
outer regular by open sets; `rca(K)` is a closed ideal of `ca(K)`.

**Thesis, Theorem 2.19 (Riesz–Markov–Kakutani).** `μ ↦ φ_μ = ∫ · dμ` is an isometric lattice
isomorphism from `rca(K)` onto `C(K)'`.

For finite measures on a compact Hausdorff space, regularity is equivalent to the
`ε`-approximation `C ⊆ A ⊆ O`, `|μ|(O \ C) < ε` (`EpsReg`), which passes to dominated measures,
sums and norm limits. The integral against `μ ∈ ca(K)` is `∫ f dμ⁺ - ∫ f dμ⁻`; it agrees with
`∫ f dα - ∫ f dβ` for any decomposition `μ = α - β` into finite measures, which gives
linearity. Surjectivity and the norm come from `thesis_theorem_2_19` (the Riesz measures of
`ν⁺, ν⁻`), injectivity from uniqueness in the Riesz–Markov–Kakutani theorem.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GM

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K]
  [BorelSpace K]

/-! ### Regularity by `ε`-approximation -/

/-- Compact-open `ε`-approximation of every measurable set. -/
def EpsReg (μ : Measure K) : Prop :=
  ∀ A, MeasurableSet A → ∀ ε : ℝ≥0∞, ε ≠ 0 →
    ∃ C O, IsCompact C ∧ IsOpen O ∧ C ⊆ A ∧ A ⊆ O ∧ μ (O \ C) < ε

theorem epsReg_of_regular (μ : Measure K) [IsFiniteMeasure μ] [μ.Regular] : EpsReg μ := by
  intro A hA ε hε
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  obtain ⟨U, hAU, hUo, -, hU⟩ := hA.exists_isOpen_sdiff_lt (measure_ne_top μ A) hε2
  obtain ⟨C, hCA, hCc, hC⟩ := hA.exists_isCompact_sdiff_lt (measure_ne_top μ A) hε2
  refine ⟨C, U, hCc, hUo, hCA, hAU, ?_⟩
  calc μ (U \ C) ≤ μ ((U \ A) ∪ (A \ C)) := measure_mono fun x hx => by
        by_cases hxA : x ∈ A
        · exact Or.inr ⟨hxA, hx.2⟩
        · exact Or.inl ⟨hx.1, hxA⟩
    _ ≤ μ (U \ A) + μ (A \ C) := measure_union_le _ _
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hU hC
    _ = ε := ENNReal.add_halves ε

theorem regular_of_epsReg {μ : Measure K} [IsFiniteMeasure μ] (h : EpsReg μ) : μ.Regular where
  outerRegular := by
    intro A hA r hr
    obtain ⟨C, O, -, hO, hCA, hAO, hlt⟩ := h A hA (r - μ A) (tsub_pos_of_lt hr).ne'
    refine ⟨O, hAO, hO, ?_⟩
    calc μ O ≤ μ (A ∪ (O \ C)) := measure_mono fun x hx => by
          by_cases hxC : x ∈ C
          · exact Or.inl (hCA hxC)
          · exact Or.inr ⟨hx, hxC⟩
      _ ≤ μ A + μ (O \ C) := measure_union_le _ _
      _ < μ A + (r - μ A) := ENNReal.add_lt_add_left (measure_ne_top μ A) hlt
      _ = r := add_tsub_cancel_of_le hr.le
  innerRegular := by
    intro U hU r hr
    obtain ⟨C, O, hC, -, hCU, hUO, hlt⟩ := h U hU.measurableSet (μ U - r) (tsub_pos_of_lt hr).ne'
    refine ⟨C, hCU, hC, ?_⟩
    by_contra hle
    push Not at hle
    have : μ U < μ U := by
      calc μ U ≤ μ (C ∪ (O \ C)) := measure_mono fun x hx => by
            by_cases hxC : x ∈ C
            · exact Or.inl hxC
            · exact Or.inr ⟨hUO hx, hxC⟩
        _ ≤ μ C + μ (O \ C) := measure_union_le _ _
        _ < r + (μ U - r) := ENNReal.add_lt_add_of_le_of_lt (measure_ne_top μ C) hle hlt
        _ = μ U := add_tsub_cancel_of_le hr.le
    exact lt_irrefl _ this

theorem EpsReg.mono {μ ν : Measure K} (h : EpsReg μ) (hle : ν ≤ μ) : EpsReg ν := by
  intro A hA ε hε
  obtain ⟨C, O, hC, hO, hCA, hAO, hlt⟩ := h A hA ε hε
  exact ⟨C, O, hC, hO, hCA, hAO, (hle _).trans_lt hlt⟩

/-! ### `rca(K)` -/

namespace CA

theorem totalVariation_add_le (μ ν : CA K) :
    (toSM (μ + ν)).totalVariation ≤ (toSM μ).totalVariation + (toSM ν).totalVariation := by
  simpa only [toSM_add, SignedMeasure.totalVariation_eq_variation] using
    VectorMeasure.variation_add_le (μ := toSM μ) (ν := toSM ν)

theorem totalVariation_smul (c : ℝ) (μ : CA K) :
    (toSM (c • μ)).totalVariation = ‖c‖₊ • (toSM μ).totalVariation := by
  simp only [toSM_smul, SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_smul]

theorem totalVariation_le_of_abs_le {μ ν : CA K} (h : |μ| ≤ |ν|) :
    (toSM μ).totalVariation ≤ (toSM ν).totalVariation := by
  refine Measure.le_iff.2 fun A hA => ?_
  have h1 := le_iff.1 h A hA
  rw [abs_apply μ hA, abs_apply ν hA] at h1
  rw [← ofReal_measureReal (measure_ne_top (toSM μ).totalVariation A),
    ← ofReal_measureReal (measure_ne_top (toSM ν).totalVariation A)]
  exact ENNReal.ofReal_le_ofReal h1

/-- **Thesis, Definition 2.18**: regular signed measures. -/
def IsRegular (μ : CA K) : Prop := (toSM μ).totalVariation.Regular

theorem isRegular_iff_epsReg (μ : CA K) : IsRegular μ ↔ EpsReg (toSM μ).totalVariation :=
  ⟨fun h => by haveI : (toSM μ).totalVariation.Regular := h; exact epsReg_of_regular _,
    fun h => regular_of_epsReg h⟩

/-- **Thesis, Definition 2.18**: `rca(K)` as a submodule of `ca(K)`. -/
noncomputable def rca : Submodule ℝ (CA K) where
  carrier := {μ | IsRegular μ}
  add_mem' {μ ν} hμ hν := by
    rw [mem_setOf_eq, isRegular_iff_epsReg] at hμ hν ⊢
    refine EpsReg.mono ?_ (totalVariation_add_le μ ν)
    intro A hA ε hε
    have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
    obtain ⟨C₁, O₁, hC₁, hO₁, hCA₁, hAO₁, h₁⟩ := hμ A hA _ hε2
    obtain ⟨C₂, O₂, hC₂, hO₂, hCA₂, hAO₂, h₂⟩ := hν A hA _ hε2
    refine ⟨C₁ ∪ C₂, O₁ ∩ O₂, hC₁.union hC₂, hO₁.inter hO₂, union_subset hCA₁ hCA₂,
      subset_inter hAO₁ hAO₂, ?_⟩
    rw [Measure.add_apply]
    calc (toSM μ).totalVariation ((O₁ ∩ O₂) \ (C₁ ∪ C₂)) +
          (toSM ν).totalVariation ((O₁ ∩ O₂) \ (C₁ ∪ C₂))
        ≤ (toSM μ).totalVariation (O₁ \ C₁) + (toSM ν).totalVariation (O₂ \ C₂) :=
          add_le_add (measure_mono fun x hx => ⟨hx.1.1, fun h => hx.2 (Or.inl h)⟩)
            (measure_mono fun x hx => ⟨hx.1.2, fun h => hx.2 (Or.inr h)⟩)
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add h₁ h₂
      _ = ε := ENNReal.add_halves ε
  zero_mem' := by
    show IsRegular (0 : CA K)
    simp only [IsRegular, toSM_zero, SignedMeasure.totalVariation_zero]
    infer_instance
  smul_mem' c μ hμ := by
    show IsRegular (c • μ)
    have : (toSM μ).totalVariation.Regular := hμ
    simp only [IsRegular, totalVariation_smul]
    infer_instance

theorem mem_rca {μ : CA K} : μ ∈ rca ↔ IsRegular μ := Iff.rfl

/-- **Thesis, Definition 2.18**: `rca(K)` is an ideal of `ca(K)`. -/
theorem rca_solid {μ ν : CA K} (hν : ν ∈ rca) (h : |μ| ≤ |ν|) : μ ∈ rca := by
  rw [mem_rca, isRegular_iff_epsReg] at hν ⊢
  exact hν.mono (totalVariation_le_of_abs_le h)

/-- **Thesis, Definition 2.18**: `rca(K)` is closed in `ca(K)`. -/
theorem isClosed_rca : IsClosed ((rca : Submodule ℝ (CA K)) : Set (CA K)) := by
  refine isClosed_of_closure_subset fun μ hμ => ?_
  rw [SetLike.mem_coe, mem_rca, isRegular_iff_epsReg]
  intro A hA ε hε
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  obtain ⟨r, hr0, hrε⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < ε / 2 := by
    obtain ⟨r, -, hpos, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 (ENNReal.half_pos hε)
    exact ⟨r, ENNReal.ofReal_pos.1 hpos, hr⟩
  obtain ⟨ν, hν, hdist⟩ := Metric.mem_closure_iff.1 hμ r hr0
  have hν' : EpsReg (toSM ν).totalVariation := (isRegular_iff_epsReg ν).1 hν
  obtain ⟨C, O, hC, hO, hCA, hAO, hlt⟩ := hν' A hA _ hε2
  refine ⟨C, O, hC, hO, hCA, hAO, ?_⟩
  have hsplit : μ = ν + (μ - ν) := by abel
  have hle := totalVariation_add_le ν (μ - ν)
  rw [← hsplit] at hle
  calc (toSM μ).totalVariation (O \ C)
      ≤ (toSM ν).totalVariation (O \ C) + (toSM (μ - ν)).totalVariation (O \ C) := hle _
    _ ≤ (toSM ν).totalVariation (O \ C) + (toSM (μ - ν)).totalVariation univ :=
        add_le_add le_rfl (measure_mono (subset_univ _))
    _ < ε / 2 + ε / 2 := by
        refine ENNReal.add_lt_add hlt (lt_of_le_of_lt ?_ hrε)
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ univ)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : ‖μ - ν‖ = (toSM (μ - ν)).totalVariation.real univ := norm_def _
        rw [measureReal_def] at h3
        rw [← h3, ← dist_eq_norm]
        exact hdist.le
    _ = ε := ENNReal.add_halves ε

/-! ### Integration against signed measures -/

/-- The Jordan parts as finite measures. -/
noncomputable def posM (μ : CA K) : Measure K := (toSM μ).toJordanDecomposition.posPart
/-- The Jordan parts as finite measures. -/
noncomputable def negM (μ : CA K) : Measure K := (toSM μ).toJordanDecomposition.negPart

instance (μ : CA K) : IsFiniteMeasure (posM μ) := by unfold posM; infer_instance
instance (μ : CA K) : IsFiniteMeasure (negM μ) := by unfold negM; infer_instance

theorem toSM_eq_posM_sub_negM (μ : CA K) :
    toSM μ = (posM μ).toSignedMeasure - (negM μ).toSignedMeasure :=
  (SignedMeasure.toSignedMeasure_toJordanDecomposition (toSM μ)).symm

theorem totalVariation_eq (μ : CA K) : (toSM μ).totalVariation = posM μ + negM μ := rfl

/-- `∫ f dμ = ∫ f dμ⁺ - ∫ f dμ⁻`. -/
noncomputable def integral (μ : CA K) (f : C(K, ℝ)) : ℝ :=
  (∫ x, f x ∂posM μ) - ∫ x, f x ∂negM μ

/-- The integral does not depend on the decomposition `μ = α - β`. -/
theorem integral_eq_of_sub {μ : CA K} {α β : Measure K} [IsFiniteMeasure α] [IsFiniteMeasure β]
    (h : toSM μ = α.toSignedMeasure - β.toSignedMeasure) (f : C(K, ℝ)) :
    integral μ f = (∫ x, f x ∂α) - ∫ x, f x ∂β := by
  have hmeas : posM μ + β = α + negM μ := by
    ext s hs
    have h1 := congrArg (fun ρ : SignedMeasure K => ρ s) ((toSM_eq_posM_sub_negM μ).symm.trans h)
    simp only [VectorMeasure.sub_apply, Measure.toSignedMeasure_apply_measurable hs] at h1
    rw [Measure.add_apply, Measure.add_apply, ← ENNReal.ofReal_toReal (measure_ne_top (posM μ) s),
      ← ENNReal.ofReal_toReal (measure_ne_top β s), ← ENNReal.ofReal_toReal (measure_ne_top α s),
      ← ENNReal.ofReal_toReal (measure_ne_top (negM μ) s),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    congr 1
    simp only [measureReal_def] at h1
    linarith
  have hi := congrArg (fun m : Measure K => ∫ x, f x ∂m) hmeas
  rw [integral_add_measure (ContinuousMap.integrable' f) (ContinuousMap.integrable' f),
    integral_add_measure (ContinuousMap.integrable' f) (ContinuousMap.integrable' f)] at hi
  unfold integral
  linarith

theorem integral_add (μ ν : CA K) (f : C(K, ℝ)) :
    integral (μ + ν) f = integral μ f + integral ν f := by
  rw [integral_eq_of_sub (α := posM μ + posM ν) (β := negM μ + negM ν), integral,
    integral, integral_add_measure (ContinuousMap.integrable' f) (ContinuousMap.integrable' f),
    integral_add_measure (ContinuousMap.integrable' f) (ContinuousMap.integrable' f)]
  · ring
  · rw [toSM_add, toSM_eq_posM_sub_negM μ, toSM_eq_posM_sub_negM ν,
      Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
    abel

theorem integral_smul (c : ℝ) (μ : CA K) (f : C(K, ℝ)) :
    integral (c • μ) f = c * integral μ f := by
  rcases le_or_gt 0 c with hc | hc
  · rw [integral_eq_of_sub (α := c.toNNReal • posM μ) (β := c.toNNReal • negM μ) ?_ f]
    · simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
        Real.coe_toNNReal _ hc, integral]
      ring
    · rw [toSM_smul, toSM_eq_posM_sub_negM μ, Measure.toSignedMeasure_smul,
        Measure.toSignedMeasure_smul, NNReal.smul_def, NNReal.smul_def, Real.coe_toNNReal _ hc,
        smul_sub]
  · have hc' : 0 ≤ -c := neg_nonneg.2 hc.le
    rw [integral_eq_of_sub (α := (-c).toNNReal • negM μ) (β := (-c).toNNReal • posM μ) ?_ f]
    · simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
        Real.coe_toNNReal _ hc', integral]
      ring
    · rw [toSM_smul, toSM_eq_posM_sub_negM μ, Measure.toSignedMeasure_smul,
        Measure.toSignedMeasure_smul, NNReal.smul_def, NNReal.smul_def, Real.coe_toNNReal _ hc',
        smul_sub]
      module

theorem abs_integral_le (μ : CA K) (f : C(K, ℝ)) : |integral μ f| ≤ ‖f‖ * ‖μ‖ := by
  have h1 : |∫ x, f x ∂posM μ| ≤ ‖f‖ * (posM μ).real univ := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun x =>
      f.norm_coe_le_norm x)).trans_eq ?_
    ring
  have h2 : |∫ x, f x ∂negM μ| ≤ ‖f‖ * (negM μ).real univ := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun x =>
      f.norm_coe_le_norm x)).trans_eq ?_
    ring
  have hn : ‖μ‖ = (posM μ).real univ + (negM μ).real univ := by
    rw [norm_def, totalVariation_eq, measureReal_add_apply]
  rw [hn, integral]
  calc |(∫ x, f x ∂posM μ) - ∫ x, f x ∂negM μ| ≤ |∫ x, f x ∂posM μ| + |∫ x, f x ∂negM μ| :=
        abs_sub _ _
    _ ≤ _ := by linarith

/-- The functional `φ_μ = ∫ · dμ` on `C(K)`. -/
noncomputable def toFun (μ : CA K) : StrongDual ℝ C(K, ℝ) :=
  LinearMap.mkContinuous
    { toFun := integral μ
      map_add' := fun f g => by
        simp only [integral, ContinuousMap.add_apply]
        rw [MeasureTheory.integral_add (ContinuousMap.integrable' f)
          (ContinuousMap.integrable' g), MeasureTheory.integral_add (ContinuousMap.integrable' f)
          (ContinuousMap.integrable' g)]
        ring
      map_smul' := fun c f => by
        simp only [integral, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply,
          MeasureTheory.integral_const_mul]
        ring }
    ‖μ‖ fun f => by
      rw [Real.norm_eq_abs]
      exact (abs_integral_le μ f).trans_eq (mul_comm _ _)

theorem toFun_apply (μ : CA K) (f : C(K, ℝ)) : toFun μ f = integral μ f := rfl

variable (K) in
/-- `μ ↦ φ_μ` as a linear map. -/
noncomputable def toFunLin : CA K →ₗ[ℝ] StrongDual ℝ C(K, ℝ) where
  toFun := toFun
  map_add' μ ν := ContinuousLinearMap.ext fun f => by
    rw [add_apply]; exact integral_add μ ν f
  map_smul' c μ := ContinuousLinearMap.ext fun f => by
    rw [smul_apply, RingHom.id_apply, smul_eq_mul]
    exact integral_smul c μ f

theorem norm_toFunLin_le (μ : CA K) : ‖toFunLin K μ‖ ≤ 1 * ‖μ‖ := by
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
  rw [Real.norm_eq_abs]
  exact (abs_integral_le μ f).trans_eq (mul_comm _ _)

variable (K) in
/-- `μ ↦ φ_μ` as a continuous linear map `ca(K) → C(K)'`. -/
noncomputable def toFunL : CA K →L[ℝ] StrongDual ℝ C(K, ℝ) where
  toLinearMap := toFunLin K
  cont := AddMonoidHomClass.continuous_of_bound (toFunLin K) 1 norm_toFunLin_le

theorem toFunL_apply (μ : CA K) (f : C(K, ℝ)) : toFunL K μ f = integral μ f := by
  rfl

/-! ### Theorem 2.19 -/

/-- The signed measure `α - β` of two finite measures. -/
noncomputable def ofMeasures (α β : Measure K) [IsFiniteMeasure α] [IsFiniteMeasure β] : CA K :=
  ofSM (α.toSignedMeasure - β.toSignedMeasure)

theorem totalVariation_ofMeasures_le (α β : Measure K) [IsFiniteMeasure α] [IsFiniteMeasure β] :
    (toSM (ofMeasures α β)).totalVariation ≤ α + β := by
  rw [SignedMeasure.totalVariation_eq_variation]
  refine VectorMeasure.variation_le_of_forall_eNorm_le fun E hE => ?_
  simp only [ofMeasures, toSM_ofSM, VectorMeasure.sub_apply,
    Measure.toSignedMeasure_apply_measurable hE, Measure.add_apply]
  calc ‖α.real E - β.real E‖ₑ ≤ ‖α.real E‖ₑ + ‖β.real E‖ₑ := enorm_sub_le
    _ = α E + β E := by
      rw [Real.enorm_eq_ofReal measureReal_nonneg, Real.enorm_eq_ofReal measureReal_nonneg,
        ofReal_measureReal (measure_ne_top _ _), ofReal_measureReal (measure_ne_top _ _)]

theorem ofMeasures_mem_rca (α β : Measure K) [IsFiniteMeasure α] [IsFiniteMeasure β]
    [α.Regular] [β.Regular] : ofMeasures α β ∈ rca := by
  rw [mem_rca, isRegular_iff_epsReg]
  refine EpsReg.mono ?_ (totalVariation_ofMeasures_le α β)
  exact epsReg_of_regular _

theorem toFunL_ofMeasures (α β : Measure K) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (f : C(K, ℝ)) : toFunL K (ofMeasures α β) f = (∫ x, f x ∂α) - ∫ x, f x ∂β := by
  rw [toFunL_apply]; exact integral_eq_of_sub rfl f

theorem posM_le (μ : CA K) : posM μ ≤ (toSM μ).totalVariation := by
  rw [totalVariation_eq]; exact Measure.le_add_right le_rfl

theorem negM_le (μ : CA K) : negM μ ≤ (toSM μ).totalVariation := by
  rw [totalVariation_eq]; exact Measure.le_add_left le_rfl

theorem regular_posM {μ : CA K} (hμ : μ ∈ rca) : (posM μ).Regular :=
  regular_of_epsReg (((isRegular_iff_epsReg μ).1 hμ).mono (posM_le μ))

theorem regular_negM {μ : CA K} (hμ : μ ∈ rca) : (negM μ).Regular :=
  regular_of_epsReg (((isRegular_iff_epsReg μ).1 hμ).mono (negM_le μ))

/-- Uniqueness: `φ_μ = 0` forces `μ = 0` for `μ ∈ rca(K)`. -/
theorem eq_zero_of_toFunL_eq_zero {μ : CA K} (hμ : μ ∈ rca) (h : toFunL K μ = 0) : μ = 0 := by
  haveI := regular_posM hμ
  haveI := regular_negM hμ
  have heq : posM μ = negM μ := Measure.ext_of_integral_eq_on_compactlySupported fun f => by
    have := congrArg (fun φ : StrongDual ℝ C(K, ℝ) => φ (f : C(K, ℝ))) h
    simp only [toFunL_apply, integral, ContinuousLinearMap.zero_apply] at this
    have h2 : ∀ m : Measure K, ∫ x, (f : C(K, ℝ)) x ∂m = ∫ x, f x ∂m := fun m => rfl
    rw [h2, h2] at this
    linarith
  refine ext fun A hA => ?_
  have h1 := congrArg (fun ρ : SignedMeasure K => ρ A) (toSM_eq_posM_sub_negM μ)
  simp only [VectorMeasure.sub_apply, Measure.toSignedMeasure_apply_measurable hA] at h1
  rw [h1, heq, sub_self]; rfl

theorem toFunL_injOn {μ μ' : CA K} (hμ : μ ∈ rca) (hμ' : μ' ∈ rca)
    (h : toFunL K μ = toFunL K μ') : μ = μ' := by
  have := eq_zero_of_toFunL_eq_zero (rca.sub_mem hμ hμ') (by rw [map_sub, h, sub_self])
  exact sub_eq_zero.1 this

/-- Surjectivity with the norm bound. -/
theorem exists_rca_of_dual (ν : StrongDual ℝ C(K, ℝ)) :
    ∃ μ ∈ rca, toFunL K μ = ν ∧ ‖μ‖ ≤ ‖ν‖ := by
  obtain ⟨μ₁, μ₂, h1, h2, hr1, hr2, -, hrep, hnorm⟩ := thesis_theorem_2_19 ν
  haveI := h1; haveI := h2; haveI := hr1; haveI := hr2
  refine ⟨ofMeasures μ₁ μ₂, ofMeasures_mem_rca μ₁ μ₂, ContinuousLinearMap.ext fun f => ?_, ?_⟩
  · rw [toFunL_ofMeasures, hrep]
  · rw [norm_def, hnorm, ← measureReal_add_apply, measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (totalVariation_ofMeasures_le μ₁ μ₂ univ)

theorem norm_toFunL_le (μ : CA K) : ‖toFunL K μ‖ ≤ ‖μ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => by
    rw [Real.norm_eq_abs, toFunL_apply]
    exact (abs_integral_le μ f).trans_eq (mul_comm _ _)

theorem norm_toFunL {μ : CA K} (hμ : μ ∈ rca) : ‖toFunL K μ‖ = ‖μ‖ := by
  obtain ⟨μ', hμ', heq, hle⟩ := exists_rca_of_dual (toFunL K μ)
  rw [← toFunL_injOn hμ' hμ heq] at hle ⊢
  exact le_antisymm (norm_toFunL_le μ') (by rw [toFunL_injOn hμ' hμ heq] at hle ⊢; exact hle)

theorem negM_eq_zero_of_nonneg {μ : CA K} (hμ : 0 ≤ μ) : negM μ = 0 := by
  have h1 : μ⁻ = 0 := negPart_eq_zero.2 hμ
  rw [negPart_eq, pos_neg] at h1
  ext A hA
  have := congrArg (fun ρ : CA K => toSM ρ A) h1
  simp only [toSM_ofSM, toSM_zero, Measure.toSignedMeasure_apply_measurable hA] at this
  rw [Measure.coe_zero, Pi.zero_apply, ← ofReal_measureReal (measure_ne_top _ _)]
  change ENNReal.ofReal ((negM μ).real A) = 0
  rw [show (negM μ).real A = 0 by simpa [negM] using this, ENNReal.ofReal_zero]

theorem toFunL_nonneg {μ : CA K} (hμ : 0 ≤ μ) : 0 ≤ LDual.ofDual (toFunL K μ) :=
  LDual.le_def.2 fun f hf => by
    rw [LDual.zero_apply, LDual.ofDual_apply, toFunL_apply, integral, negM_eq_zero_of_nonneg hμ,
      MeasureTheory.integral_zero_measure, sub_zero]
    exact integral_nonneg fun x => hf x

theorem nonneg_of_toFunL_nonneg {μ : CA K} (hμ : μ ∈ rca) (h : 0 ≤ LDual.ofDual (toFunL K μ)) :
    0 ≤ μ := by
  obtain ⟨α, hα, hαr, hrep⟩ := exists_regular_rep (toFunL K μ) h
  haveI := hα; haveI := hαr
  have heq : toFunL K (ofMeasures α 0) = toFunL K μ := ContinuousLinearMap.ext fun f => by
    rw [toFunL_ofMeasures, hrep f, MeasureTheory.integral_zero_measure, sub_zero]
  rw [← toFunL_injOn (ofMeasures_mem_rca α 0) hμ heq]
  refine le_iff.2 fun A hA => ?_
  simp only [ofMeasures, toSM_ofSM, toSM_zero, VectorMeasure.sub_apply,
    Measure.toSignedMeasure_apply_measurable hA]
  simp [measureReal_nonneg]

/-- **Thesis, Theorem 2.19 (Riesz–Markov–Kakutani)**: `μ ↦ ∫ · dμ` maps `rca(K)` bijectively and
isometrically onto `C(K)'`, and it is an order isomorphism and a lattice homomorphism. -/
theorem thesis_theorem_2_19_iso :
    (∀ ν : StrongDual ℝ C(K, ℝ), ∃ μ ∈ rca, toFunL K μ = ν) ∧
    (∀ μ ∈ rca, ∀ μ' ∈ rca, toFunL K μ = toFunL K μ' → μ = μ') ∧
    (∀ μ ∈ rca, ‖toFunL K μ‖ = ‖μ‖) ∧
    (∀ μ ∈ rca, ∀ μ' ∈ rca, μ ≤ μ' ↔ LDual.ofDual (toFunL K μ) ≤ LDual.ofDual (toFunL K μ')) ∧
    (∀ μ ∈ rca, ∀ μ' ∈ rca, μ ⊔ μ' ∈ rca ∧
      LDual.ofDual (toFunL K (μ ⊔ μ')) = LDual.ofDual (toFunL K μ) ⊔ LDual.ofDual (toFunL K μ')) := by
  have hord : ∀ μ ∈ rca, ∀ μ' ∈ rca,
      μ ≤ μ' ↔ LDual.ofDual (toFunL K μ) ≤ LDual.ofDual (toFunL K μ') := by
    intro μ hμ μ' hμ'
    have hsub : LDual.ofDual (toFunL K (μ' - μ)) =
        LDual.ofDual (toFunL K μ') - LDual.ofDual (toFunL K μ) := by rw [map_sub]; rfl
    constructor
    · intro h
      have := toFunL_nonneg (sub_nonneg.2 h)
      rw [hsub] at this
      exact sub_nonneg.1 this
    · intro h
      have := nonneg_of_toFunL_nonneg (rca.sub_mem hμ' hμ) (by rw [hsub]; exact sub_nonneg.2 h)
      exact sub_nonneg.1 this
  refine ⟨fun ν => let ⟨μ, hμ, h, _⟩ := exists_rca_of_dual ν; ⟨μ, hμ, h⟩,
    fun (μ : CA K) hμ (μ' : CA K) hμ' h => toFunL_injOn hμ hμ' h,
    fun (μ : CA K) hμ => norm_toFunL hμ, hord, fun (μ : CA K) hμ (μ' : CA K) hμ' => ?_⟩
  have habs : ∀ ρ : CA K, ρ ∈ rca → |ρ| ∈ rca := fun ρ hρ => rca_solid hρ (by rw [abs_abs])
  have hsup : μ ⊔ μ' ∈ rca := rca_solid (ν := |μ| + |μ'|)
    (rca.add_mem (habs μ hμ) (habs μ' hμ'))
    (by rw [abs_of_nonneg (add_nonneg (abs_nonneg μ) (abs_nonneg μ'))]; exact abs_sup_le_add μ μ')
  refine ⟨hsup, le_antisymm ?_ (sup_le ((hord _ hμ _ hsup).1 le_sup_left)
    ((hord _ hμ' _ hsup).1 le_sup_right))⟩
  obtain ⟨σ, hσ, hσeq, -⟩ := exists_rca_of_dual
    (LDual.toDual (LDual.ofDual (toFunL K μ) ⊔ LDual.ofDual (toFunL K μ')))
  have h1 : μ ≤ σ := (hord _ hμ _ hσ).2 (by rw [hσeq]; exact le_sup_left)
  have h2 : μ' ≤ σ := (hord _ hμ' _ hσ).2 (by rw [hσeq]; exact le_sup_right)
  have := (hord _ hsup _ hσ).1 (sup_le h1 h2)
  rw [hσeq] at this
  exact this

end CA

end GM
