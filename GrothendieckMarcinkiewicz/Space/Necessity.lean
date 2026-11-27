import GrothendieckMarcinkiewicz.Space.Corollaries

/-!
# Necessity: Lemma 5.2

**Thesis, Lemma 5.2.** If bounded disjoint sequences in `M_ψ(0, γ)` are weakly null (by
Theorem 2.7, equivalently the dual has order continuous norm), then `ψ(0+) = 0`, and for
`γ = ∞` also `ψ(∞) = ∞`.

The thesis embeds `ℓ¹`. Here the obstruction is a bounded disjoint sequence on which one
explicit functional is constant: `f ↦ ∫ f` (if `ψ` is bounded) or `f ↦ ∫₀^δ f` (if
`ψ(0+) > 0`). Both are bounded by the Hardy–Littlewood inequality `∫_S |f| ≤ ∫₀^{μ(S)} f*`,
which follows from the truncation formula.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GM

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Hardy–Littlewood inequality** `∫_S g ≤ ∫₀^{μ(S)} g*` (thesis, proof of Theorem 3.25). -/
theorem setLIntegral_le_lintegral_rearr [SFinite μ] {g : X → ℝ≥0∞} (hg : Measurable g)
    {S : Set X} (hSfin : μ S < ∞) :
    ∫⁻ x in S, g x ∂μ ≤ ∫⁻ r in Ioc 0 (μ S).toReal, rearr μ g r := by
  rw [lintegral_Ioc_rearr_eq_iInf hg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hSfin.ne]
  refine le_iInf fun c => ?_
  calc ∫⁻ x in S, g x ∂μ ≤ ∫⁻ x in S, ((g x - c) + c) ∂μ := lintegral_mono fun x => le_tsub_add
    _ = (∫⁻ x in S, (g x - c) ∂μ) + c * μ S := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ (∫⁻ x, (g x - c) ∂μ) + μ S * c := by
        rw [mul_comm]; exact add_le_add_left (setLIntegral_le_lintegral S _) _

variable {ψ : ℝ → ℝ} [SFinite μ]

/-- A functional `f ↦ ∫_S f` on `M_ψ(μ)`, given a bound `∫_S |f| ≤ C ‖f‖`. -/
noncomputable def MSp.setIntegralL (S : Set X) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ f : MSp μ ψ, ∫⁻ x in S, ‖(f : X →ₘ[μ] ℝ) x‖ₑ ∂μ ≤
      ENNReal.ofReal C * mnorm μ ψ (f : X →ₘ[μ] ℝ)) : StrongDual ℝ (MSp μ ψ) :=
  have hint : ∀ f : MSp μ ψ, IntegrableOn (fun x => (f : X →ₘ[μ] ℝ) x) S μ := fun f =>
    ⟨(f : X →ₘ[μ] ℝ).aestronglyMeasurable.restrict, lt_of_le_of_lt (hbound f)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top f.2)⟩
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x in S, (f : X →ₘ[μ] ℝ) x ∂μ
      map_add' := fun f g => by
        simp only [Submodule.coe_add]
        rw [← integral_add (hint f) (hint g)]
        exact integral_congr_ae (ae_restrict_of_ae (AEEqFun.coeFn_add _ _))
      map_smul' := fun c f => by
        simp only [Submodule.coe_smul, RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_restrict_of_ae (AEEqFun.coeFn_smul _ _)) }
    C (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [MSp.norm_def, Real.norm_eq_abs]
      calc |∫ x in S, (f : X →ₘ[μ] ℝ) x ∂μ| ≤ ∫ x in S, |(f : X →ₘ[μ] ℝ) x| ∂μ :=
            abs_integral_le_integral_abs
        _ = (∫⁻ x in S, ‖(f : X →ₘ[μ] ℝ) x‖ₑ ∂μ).toReal := by
            rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => abs_nonneg _)
              (hint f).aestronglyMeasurable.norm]
            congr 1; exact lintegral_congr fun x => by simp [Real.eNorm_eq_ofReal_abs]
        _ ≤ (ENNReal.ofReal C * mnorm μ ψ (f : X →ₘ[μ] ℝ)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top f.2).ne (hbound f)
        _ = C * (mnorm μ ψ (f : X →ₘ[μ] ℝ)).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC])

theorem MSp.setIntegralL_apply (S : Set X) (C : ℝ) (hC : 0 ≤ C) (hbound) (f : MSp μ ψ) :
    MSp.setIntegralL S C hC hbound f = ∫ x in S, (f : X →ₘ[μ] ℝ) x ∂μ := rfl

/-- A bounded disjoint sequence on which one functional is constant `1` is not weakly null. -/
theorem not_disjointWeaklyNull {E : Type*} [NormedAddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [HasSolidNorm E] [NormedSpace ℝ E] (u : ℕ → E) (C : ℝ)
    (hC : ∀ n, ‖u n‖ ≤ C) (hdis : Pairwise fun i j => LDisjoint (u i) (u j))
    (φ : StrongDual ℝ E) (hφ : ∀ n, φ (u n) = 1) : ¬ DisjointWeaklyNull E := by
  intro h
  have := h u C hC hdis φ
  simp only [hφ] at this
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

/-! ### Indicator elements -/

/-- The element `c · 1_J` of `M_ψ(0, γ)` for an interval `J = (a, b] ⊆ (0, γ)`. -/
theorem indicator_mem (γ : ℝ≥0∞) (hψ : IsGauge ψ) {a b c M : ℝ}
    (hc : 0 ≤ c) (hM : 0 ≤ M) (hbound : ∀ t > 0, min (c * t) (c * (b - a)) ≤ M * ψ t) :
    marcNorm (μγ γ) ψ (fun x => ‖(Ioc a b).indicator (fun _ => c) x‖ₑ) ≤ ENNReal.ofReal M := by
  set g : ℝ → ℝ≥0∞ := fun x => ‖(Ioc a b).indicator (fun _ => c) x‖ₑ
  have hg : Measurable g := (measurable_const.indicator measurableSet_Ioc).enorm
  have hgc : ∀ x, g x ≤ ENNReal.ofReal c := fun x => by
    simp only [g, Real.eNorm_eq_ofReal_abs]
    apply ENNReal.ofReal_le_ofReal
    by_cases hx : x ∈ Ioc a b <;> simp [hx, abs_of_nonneg hc, hc]
  have hrc : ∀ t, rearr (μγ γ) g t ≤ ENNReal.ofReal c := fun t => by
    rw [rearr_le_iff]
    unfold distrib
    simp only [fun x => not_lt.2 (hgc x), setOf_false, measure_empty, zero_le]
  have htot : ∫⁻ x, g x ∂(μγ γ) ≤ ENNReal.ofReal (c * (b - a)) := by
    calc ∫⁻ x, g x ∂(μγ γ) ≤ ∫⁻ x, g x := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∫⁻ x in Ioc a b, ENNReal.ofReal c := by
          rw [← lintegral_indicator measurableSet_Ioc]
          congr 1; ext x
          simp only [g, Real.eNorm_eq_ofReal_abs]
          by_cases hx : x ∈ Ioc a b <;> simp [hx, abs_of_nonneg hc]
      _ = ENNReal.ofReal (c * (b - a)) := by
          rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul hc]
  refine iSup₂_le fun t ht => ?_
  have hψt := hψ.pos ht
  have h1 : ∫⁻ r in Ioc 0 t, rearr (μγ γ) g r ≤ ENNReal.ofReal (c * t) := by
    calc ∫⁻ r in Ioc 0 t, rearr (μγ γ) g r ≤ ∫⁻ _ in Ioc 0 t, ENNReal.ofReal c :=
          lintegral_mono fun r => hrc r
      _ = ENNReal.ofReal (c * t) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul hc]
  have h2 : ∫⁻ r in Ioc 0 t, rearr (μγ γ) g r ≤ ENNReal.ofReal (c * (b - a)) := by
    calc ∫⁻ r in Ioc 0 t, rearr (μγ γ) g r ≤ ∫⁻ r in Ioi (0:ℝ), rearr (μγ γ) g r :=
          lintegral_mono_set Ioc_subset_Ioi_self
      _ = ∫⁻ x, g x ∂(μγ γ) := lintegral_rearr hg
      _ ≤ _ := htot
  have h3 : ∫⁻ r in Ioc 0 t, rearr (μγ γ) g r ≤ ENNReal.ofReal (M * ψ t) := by
    refine (le_min h1 h2).trans ?_
    rw [← ENNReal.ofReal_min]
    exact ENNReal.ofReal_le_ofReal (hbound t ht)
  calc (ENNReal.ofReal (ψ t))⁻¹ * ∫⁻ r in Ioc 0 t, rearr (μγ γ) g r
      ≤ (ENNReal.ofReal (ψ t))⁻¹ * ENNReal.ofReal (M * ψ t) := by gcongr
    _ = ENNReal.ofReal M := by
        rw [ENNReal.ofReal_mul hM, mul_comm, mul_assoc, ENNReal.mul_inv_cancel
          (by simpa using hψt) ENNReal.ofReal_ne_top, mul_one]

section Indicators

variable (γ : ℝ≥0∞) (hψ : IsGauge ψ)

theorem measurable_ind (a b c : ℝ) : Measurable ((Ioc a b).indicator fun _ : ℝ => c) :=
  measurable_const.indicator measurableSet_Ioc

include hψ in
/-- The element `c 1_{(a,b]}` of `M_ψ(0, γ)`, given a norm bound `M`. -/
noncomputable def indEl {a b c M : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hbound : ∀ t > 0, min (c * t) (c * (b - a)) ≤ M * ψ t) : MSp (μγ γ) ψ :=
  ⟨AEEqFun.mk _ (measurable_ind a b c).aestronglyMeasurable, by
    show mnorm _ _ _ < ⊤
    refine lt_of_le_of_lt (le_of_eq ?_) (lt_of_le_of_lt (indicator_mem γ hψ hc hM hbound)
      ENNReal.ofReal_lt_top)
    exact marcNorm_congr_ae ((AEEqFun.coeFn_mk ((Ioc a b).indicator fun _ => c)
      (measurable_ind a b c).aestronglyMeasurable).mono fun x hx => by
        show ‖_‖ₑ = ‖_‖ₑ; rw [hx])⟩

theorem coeFn_indEl {a b c M : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M) (hbound) :
    ⇑((indEl γ hψ (a := a) (b := b) hc hM hbound : MSp (μγ γ) ψ) : ℝ →ₘ[μγ γ] ℝ) =ᵐ[μγ γ]
      (Ioc a b).indicator fun _ => c :=
  AEEqFun.coeFn_mk _ _

theorem norm_indEl_le {a b c M : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M) (hbound) :
    ‖(indEl γ hψ (a := a) (b := b) hc hM hbound : MSp (μγ γ) ψ)‖ ≤ M := by
  rw [MSp.norm_def]
  have : mnorm (μγ γ) ψ ((indEl γ hψ (a := a) (b := b) hc hM hbound : MSp (μγ γ) ψ) :
      ℝ →ₘ[μγ γ] ℝ) ≤ ENNReal.ofReal M :=
    le_trans (le_of_eq (marcNorm_congr_ae ((coeFn_indEl γ hψ hc hM hbound).mono
      fun x hx => by simp only [hx]))) (indicator_mem γ hψ hc hM hbound)
  calc _ ≤ (ENNReal.ofReal M).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top this
    _ = M := ENNReal.toReal_ofReal hM

theorem lDisjoint_indEl {a b c M a' b' c' M' : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M) (hbound)
    (hc' : 0 ≤ c') (hM' : 0 ≤ M') (hbound') (hd : Disjoint (Ioc a b) (Ioc a' b')) :
    LDisjoint (indEl γ hψ (a := a) (b := b) hc hM hbound)
      (indEl γ hψ (a := a') (b := b') hc' hM' hbound') := by
  apply Subtype.ext
  rw [MSp.coe_inf, MSp.coe_abs, MSp.coe_abs, Submodule.coe_zero, AEEqFun.ext_iff]
  filter_upwards [AEEqFun.coeFn_inf |((indEl γ hψ (a := a) (b := b) hc hM hbound :
      MSp (μγ γ) ψ) : ℝ →ₘ[μγ γ] ℝ)| |((indEl γ hψ (a := a') (b := b') hc' hM' hbound' :
      MSp (μγ γ) ψ) : ℝ →ₘ[μγ γ] ℝ)|,
    AEEqFun.coeFn_abs ((indEl γ hψ (a := a) (b := b) hc hM hbound : MSp (μγ γ) ψ) :
      ℝ →ₘ[μγ γ] ℝ),
    AEEqFun.coeFn_abs ((indEl γ hψ (a := a') (b := b') hc' hM' hbound' : MSp (μγ γ) ψ) :
      ℝ →ₘ[μγ γ] ℝ),
    coeFn_indEl γ hψ hc hM hbound, coeFn_indEl γ hψ hc' hM' hbound',
    AEEqFun.coeFn_zero (μ := μγ γ) (β := ℝ)] with x h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, h4, h5, h6]
  simp only [Pi.zero_apply]
  by_cases hx : x ∈ Ioc a b
  · have hx' : x ∉ Ioc a' b' := Set.disjoint_left.1 hd hx
    simp [hx']
  · simp [hx]

end Indicators

/-- **Thesis, Lemma 5.2, at infinity.** If bounded disjoint sequences in `M_ψ(0, ∞)` are weakly
null, then `ψ` is unbounded. -/
theorem thesis_lemma_5_2_top (hψ : IsGauge ψ) (hD : DisjointWeaklyNull (MSp (μγ ∞) ψ)) :
    ∀ L : ℝ, ∃ t > 0, L < ψ t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨L, hL⟩ := hcon
  have hψ1 := hψ.pos one_pos
  have hL0 : 0 ≤ L := (hψ1.le).trans (hL 1 one_pos)
  -- the integral is bounded on `M_ψ(0, ∞)`
  have hbound : ∀ f : MSp (μγ ∞) ψ, ∫⁻ x in univ, ‖(f : ℝ →ₘ[μγ ∞] ℝ) x‖ₑ ∂(μγ ∞) ≤
      ENNReal.ofReal L * mnorm (μγ ∞) ψ (f : ℝ →ₘ[μγ ∞] ℝ) := by
    intro f
    set g := fun x => ‖(f : ℝ →ₘ[μγ ∞] ℝ) x‖ₑ
    have hg : AEMeasurable g (μγ ∞) := (f : ℝ →ₘ[μγ ∞] ℝ).aestronglyMeasurable.eNorm
    rw [Measure.restrict_univ, lintegral_congr_ae hg.ae_eq_mk, ← lintegral_rearr hg.measurable_mk,
      lintegral_Ioi_eq_iSup_Ioc, ← rearr_congr_ae hg.ae_eq_mk]
    refine iSup_le fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have h := le_marcNorm (μ := μγ ∞) (ψ := ψ) g hnpos
    rw [ENNReal.inv_mul_le_iff (by simpa using hψ.pos hnpos) ENNReal.ofReal_ne_top] at h
    exact h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hL n hnpos)) _)
  set φ := MSp.setIntegralL (μ := μγ ∞) (ψ := ψ) univ L hL0 hbound
  have hb : ∀ (i : ℕ), ∀ t > 0, min (1 * t) (1 * (((i : ℝ) + 1) - i)) ≤ (1 / ψ 1) * ψ t := by
    intro i t ht
    simp only [one_mul, add_sub_cancel_left]
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hψ1]
    rcases le_or_gt t 1 with h | h
    · rw [min_eq_left h]
      have := hψ.div_anti ht h
      rw [div_one, le_div_iff₀ ht] at this
      linarith
    · rw [min_eq_right h.le, one_mul]
      exact hψ.mono one_pos h.le
  set u : ℕ → MSp (μγ ∞) ψ := fun i =>
    indEl ∞ hψ (a := i) (b := i + 1) zero_le_one (by positivity) (hb i)
  refine not_disjointWeaklyNull u (1 / ψ 1) (fun i => norm_indEl_le ∞ hψ _ _ _)
    (fun i j hij => lDisjoint_indEl ∞ hψ _ _ _ _ _ _ ?_) φ (fun i => ?_) hD
  · rw [Set.disjoint_left]
    rintro x ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    rcases lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith
  · rw [MSp.setIntegralL_apply, Measure.restrict_univ,
      integral_congr_ae (coeFn_indEl ∞ hψ _ _ _), integral_indicator_const _ measurableSet_Ioc,
      Measure.real, Measure.restrict_apply measurableSet_Ioc]
    have : Ioc (i : ℝ) (i + 1) ∩ Iγ ∞ = Ioc (i : ℝ) (i + 1) := by
      refine inter_eq_left.2 fun x hx => ⟨by simp, lt_of_le_of_lt (Nat.cast_nonneg i) hx.1⟩
    rw [this, Real.volume_Ioc, add_sub_cancel_left, ENNReal.toReal_ofReal zero_le_one]
    simp

/-- **Thesis, Lemma 5.2, at zero.** If bounded disjoint sequences in `M_ψ(0, γ)` are weakly
null, then `ψ(0+) = 0`. -/
theorem thesis_lemma_5_2_zero (γ : ℝ≥0∞) (hγ : 0 < γ) (hψ : IsGauge ψ)
    (hD : DisjointWeaklyNull (MSp (μγ γ) ψ)) : ∀ L > 0, ∃ t > 0, ψ t < L := by
  by_contra hcon
  push Not at hcon
  obtain ⟨L, hL0, hL⟩ := hcon
  -- a point `δ ∈ (0, γ)`
  obtain ⟨δ, hδ, hδγ⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < γ := by
    rcases eq_or_ne γ ∞ with rfl | hγt
    · exact ⟨1, one_pos, ENNReal.ofReal_lt_top⟩
    · have hγr : 0 < γ.toReal := ENNReal.toReal_pos hγ.ne' hγt
      refine ⟨γ.toReal / 2, half_pos hγr, ?_⟩
      rw [ENNReal.ofReal_lt_iff_lt_toReal (half_pos hγr).le hγt]
      linarith
  have hS : (μγ γ) (Ioc 0 δ) = ENNReal.ofReal δ := by
    rw [Measure.restrict_apply measurableSet_Ioc]
    have : Ioc 0 δ ∩ Iγ γ = Ioc 0 δ := inter_eq_left.2 fun x hx =>
      ⟨lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hx.2) hδγ, hx.1⟩
    rw [this, Real.volume_Ioc, sub_zero]
  have hψδ := hψ.pos hδ
  have hbound : ∀ f : MSp (μγ γ) ψ, ∫⁻ x in Ioc 0 δ, ‖(f : ℝ →ₘ[μγ γ] ℝ) x‖ₑ ∂(μγ γ) ≤
      ENNReal.ofReal (ψ δ) * mnorm (μγ γ) ψ (f : ℝ →ₘ[μγ γ] ℝ) := by
    intro f
    set g := fun x => ‖(f : ℝ →ₘ[μγ γ] ℝ) x‖ₑ
    have hg : AEMeasurable g (μγ γ) := (f : ℝ →ₘ[μγ γ] ℝ).aestronglyMeasurable.eNorm
    calc ∫⁻ x in Ioc 0 δ, g x ∂(μγ γ) = ∫⁻ x in Ioc 0 δ, hg.mk g x ∂(μγ γ) :=
          lintegral_congr_ae (ae_restrict_of_ae hg.ae_eq_mk)
      _ ≤ ∫⁻ r in Ioc 0 ((μγ γ) (Ioc 0 δ)).toReal, rearr (μγ γ) (hg.mk g) r :=
          setLIntegral_le_lintegral_rearr hg.measurable_mk (by rw [hS]; exact ENNReal.ofReal_lt_top)
      _ = ∫⁻ r in Ioc 0 δ, rearr (μγ γ) g r := by
          rw [hS, ENNReal.toReal_ofReal hδ.le, rearr_congr_ae hg.ae_eq_mk]
      _ ≤ ENNReal.ofReal (ψ δ) * mnorm (μγ γ) ψ (f : ℝ →ₘ[μγ γ] ℝ) := by
          have h := le_marcNorm (μ := μγ γ) (ψ := ψ) g hδ
          rw [ENNReal.inv_mul_le_iff (by simpa using hψδ) ENNReal.ofReal_ne_top] at h
          exact h
  set φ := MSp.setIntegralL (μ := μγ γ) (ψ := ψ) (Ioc 0 δ) (ψ δ) hψδ.le hbound
  -- the dyadic spikes `2^{i+1}/δ · 1_{(δ/2^{i+1}, δ/2^i]}`
  set a : ℕ → ℝ := fun i => δ / 2 ^ (i + 1)
  set b : ℕ → ℝ := fun i => δ / 2 ^ i
  set c : ℕ → ℝ := fun i => 2 ^ (i + 1) / δ
  have hc : ∀ i, 0 ≤ c i := fun i => by positivity
  have hcl : ∀ i, c i * (b i - a i) = 1 := fun i => by
    simp only [a, b, c, pow_succ]; field_simp; ring
  have hb : ∀ i, ∀ t > 0, min (c i * t) (c i * (b i - a i)) ≤ (1 / L) * ψ t := by
    intro i t ht
    rw [hcl]
    refine (min_le_right _ _).trans ?_
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hL0, one_mul]
    exact hL t ht
  set u : ℕ → MSp (μγ γ) ψ := fun i =>
    indEl γ hψ (a := a i) (b := b i) (hc i) (by positivity) (hb i)
  refine not_disjointWeaklyNull u (1 / L) (fun i => norm_indEl_le γ hψ _ _ _)
    (fun i j hij => lDisjoint_indEl γ hψ _ _ _ _ _ _ ?_) φ (fun i => ?_) hD
  · rw [Set.disjoint_left]
    rintro x ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    simp only [a, b] at hx1 hx2 hy1 hy2
    rcases lt_or_gt_of_ne hij with h | h
    · have : δ / 2 ^ j ≤ δ / 2 ^ (i + 1) :=
        div_le_div_of_nonneg_left hδ.le (by positivity) (pow_le_pow_right₀ one_le_two h)
      linarith
    · have : δ / 2 ^ i ≤ δ / 2 ^ (j + 1) :=
        div_le_div_of_nonneg_left hδ.le (by positivity) (pow_le_pow_right₀ one_le_two h)
      linarith
  · rw [MSp.setIntegralL_apply, integral_congr_ae (ae_restrict_of_ae (coeFn_indEl γ hψ _ _ _)),
      integral_indicator_const _ measurableSet_Ioc, Measure.real,
      Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply
        (measurableSet_Ioc.inter measurableSet_Ioc)]
    have hsub : Ioc (a i) (b i) ⊆ Ioc 0 δ := fun x hx =>
      ⟨lt_trans (by positivity) hx.1, hx.2.trans (div_le_self hδ.le (one_le_pow₀ one_le_two))⟩
    have : Ioc (a i) (b i) ∩ Ioc 0 δ ∩ Iγ γ = Ioc (a i) (b i) := by
      rw [inter_eq_left.2 hsub]
      exact inter_eq_left.2 fun x hx => ⟨lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (hsub hx).2)
        hδγ, (hsub hx).1⟩
    have hab : a i ≤ b i := by
      simp only [a, b]
      exact div_le_div_of_nonneg_left hδ.le (by positivity) (pow_le_pow_right₀ one_le_two
        (Nat.le_succ i))
    rw [this, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hab), smul_eq_mul, mul_comm,
      hcl]

end GM
