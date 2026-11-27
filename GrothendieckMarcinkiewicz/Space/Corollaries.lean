import GrothendieckMarcinkiewicz.Space.Theorem55

/-!
# Theorem 4.3 and the two cases of Theorem 5.5 (sufficiency)

* `thesis_theorem_5_5_ii`: `γ = ∞` and the two endpoint conditions (21).
* `thesis_theorem_5_5_i`: `γ < ∞` and only the condition (23) at `0`. The thesis reduces to
  `(0, ∞)` with the linearly extended gauge `ψ_δ` (Lemma 5.4). Here the gauge `ψ(t) + t` is
  used instead: on `(0, γ]` it is comparable to `ψ`, so it gives the same space with an
  equivalent norm, and it satisfies (20).
* `thesis_theorem_4_3`: weak `Lᵖ(0, γ)`, `1 < p < ∞`, every `γ ∈ (0, ∞]`, in its
  Marcinkiewicz form `ψ(t) = t^{1/p}` (equivalent norm by Lemma 3.31 = Lemma 3.20).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GM

variable {ψ : ℝ → ℝ}

/-- **Thesis, Theorem 5.5 (ii), sufficiency.** -/
theorem thesis_theorem_5_5_ii (hiso : Imported.IsoTheorem)
    (hK : Imported.KuehnSufficiency (MSp (μγ ∞) ψ)) (h233 : Imported.Prop233 (MSp (μγ ∞) ψ))
    (h27 : Imported.Theorem27 (MSp (μγ ∞) ψ)) (hψ : IsGauge ψ) {s : ℝ} (hs : 1 < s)
    (h0 : LowerGapAtZero ψ s) (htop : LowerGapAtTop ψ s) : IsGrothendieck (MSp (μγ ∞) ψ) :=
  thesis_theorem_5_5_sufficiency ∞ hiso hK h233 h27 hψ
    ⟨s, hs, (hψ.thesis_lemma_3_32 hs).2 ⟨h0, htop⟩⟩

/-! ### Weak `Lᵖ` -/

theorem isGauge_rpow {p : ℝ} (hp : 1 < p) : IsGauge fun t => t ^ (1 / p) :=
  ⟨fun t ht => Real.rpow_pos_of_pos ht _,
    (Real.concaveOn_rpow (by positivity) (by rw [div_le_one (by linarith)]; linarith)).subset
      Ioi_subset_Ici_self (convex_Ioi 0)⟩

theorem lowerGap_rpow {p : ℝ} (hp : 1 < p) : LowerGap (fun t => t ^ (1 / p)) 2 := by
  refine ⟨2 ^ (1 / p), Real.one_lt_rpow one_lt_two (by positivity), fun t ht => ?_⟩
  show 2 ^ (1 / p) * t ^ (1 / p) ≤ (2 * t) ^ (1 / p)
  rw [Real.mul_rpow (by norm_num) ht.le]

/-- **Thesis, Theorem 4.3** (Lotz): weak `Lᵖ(0, γ)` is Grothendieck, for every `γ ∈ (0, ∞]`. -/
theorem thesis_theorem_4_3 (γ : ℝ≥0∞) {p : ℝ} (hp : 1 < p) (hiso : Imported.IsoTheorem)
    (hK : Imported.KuehnSufficiency (MSp (μγ γ) fun t => t ^ (1 / p)))
    (h233 : Imported.Prop233 (MSp (μγ γ) fun t => t ^ (1 / p)))
    (h27 : Imported.Theorem27 (MSp (μγ γ) fun t => t ^ (1 / p))) :
    IsGrothendieck (MSp (μγ γ) fun t => t ^ (1 / p)) :=
  thesis_theorem_5_5_sufficiency γ hiso hK h233 h27 (isGauge_rpow hp)
    ⟨2, one_lt_two, lowerGap_rpow hp⟩

/-! ### Finite `γ` -/

section Finite

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem rearr_eq_zero_of_ge {f : X → ℝ≥0∞} {t : ℝ} (ht : μ univ ≤ ENNReal.ofReal t) :
    rearr μ f t = 0 := by
  apply le_antisymm _ bot_le
  rw [rearr_le_iff]
  exact (measure_mono (subset_univ _)).trans ht

/-- Comparison of Marcinkiewicz norms for gauges comparable on `(0, μ(X)]`. -/
theorem marcNorm_le_of_le_on {ψ₁ ψ₂ : ℝ → ℝ} (h₁ : IsGauge ψ₁) (h₂ : IsGauge ψ₂) {γr K : ℝ}
    (hγr : 0 < γr) (hμ : μ univ = ENNReal.ofReal γr) (hK : 0 < K)
    (hle : ∀ t, 0 < t → t ≤ γr → ψ₂ t ≤ K * ψ₁ t) (f : X → ℝ≥0∞) :
    marcNorm μ ψ₁ f ≤ ENNReal.ofReal K * marcNorm μ ψ₂ f := by
  -- the term at `t ≤ γr`
  have hterm : ∀ t, 0 < t → t ≤ γr → (ENNReal.ofReal (ψ₁ t))⁻¹ *
      ∫⁻ r in Ioc 0 t, rearr μ f r ≤ ENNReal.ofReal K * marcNorm μ ψ₂ f := by
    intro t ht htγ
    have hinv : (ENNReal.ofReal (ψ₁ t))⁻¹ ≤ ENNReal.ofReal K * (ENNReal.ofReal (ψ₂ t))⁻¹ := by
      have h1 := h₁.pos ht
      have h2 := h₂.pos ht
      rw [← ENNReal.ofReal_inv_of_pos h1, ← ENNReal.ofReal_inv_of_pos h2,
        ← ENNReal.ofReal_mul hK.le]
      apply ENNReal.ofReal_le_ofReal
      rw [inv_le_comm₀ h1 (by positivity), mul_inv, inv_inv]
      calc K⁻¹ * ψ₂ t ≤ K⁻¹ * (K * ψ₁ t) := by gcongr; exact hle t ht htγ
        _ = ψ₁ t := by field_simp
    calc (ENNReal.ofReal (ψ₁ t))⁻¹ * ∫⁻ r in Ioc 0 t, rearr μ f r
        ≤ ENNReal.ofReal K * (ENNReal.ofReal (ψ₂ t))⁻¹ * ∫⁻ r in Ioc 0 t, rearr μ f r := by
          gcongr
      _ ≤ ENNReal.ofReal K * marcNorm μ ψ₂ f := by
          rw [mul_assoc]; gcongr; exact le_marcNorm f ht
  refine iSup₂_le fun t ht => ?_
  rcases le_or_gt t γr with htγ | htγ
  · exact hterm t ht htγ
  · refine le_trans ?_ (hterm γr hγr le_rfl)
    have hint : ∫⁻ r in Ioc 0 t, rearr μ f r = ∫⁻ r in Ioc 0 γr, rearr μ f r := by
      rw [← Ioc_union_Ioc_eq_Ioc hγr.le htγ.le, lintegral_union measurableSet_Ioc
        (Ioc_disjoint_Ioc_of_le le_rfl)]
      rw [setLIntegral_congr_fun (s := Ioc γr t) measurableSet_Ioc (g := fun _ => 0) fun r hr =>
        rearr_eq_zero_of_ge (by rw [hμ]; exact ENNReal.ofReal_le_ofReal hr.1.le)]
      simp
    rw [hint]
    gcongr
    exact h₁.mono hγr htγ.le

theorem IsGauge.add_id (hψ : IsGauge ψ) : IsGauge fun t => ψ t + t :=
  ⟨fun t ht => add_pos (hψ.pos ht) ht, hψ.concave.add (concaveOn_id (convex_Ioi 0))⟩

/-- The gauge `ψ(t) + t` keeps the gap at `0` and has one at `∞`. -/
theorem IsGauge.lowerGap_add_id (hψ : IsGauge ψ) {s : ℝ} (hs : 1 < s)
    (h0 : LowerGapAtZero ψ s) : LowerGap (fun t => ψ t + t) s := by
  have hψ' := hψ.add_id
  refine (hψ'.thesis_lemma_3_32 hs).2 ⟨?_, ?_⟩
  · obtain ⟨α, hα, hev⟩ := h0
    refine ⟨min α s, lt_min hα hs, ?_⟩
    filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
    have htpos' : (0:ℝ) < t := htpos
    unfold dil at ht ⊢
    have hψt := hψ.pos htpos'
    rw [le_div_iff₀ hψt] at ht
    rw [le_div_iff₀ (by positivity)]
    have h1 : min α s * ψ t ≤ ψ (s * t) := (mul_le_mul_of_nonneg_right (min_le_left _ _)
      hψt.le).trans ht
    have h2 : min α s * t ≤ s * t := mul_le_mul_of_nonneg_right (min_le_right _ _) htpos'.le
    linarith
  · refine ⟨(ψ 1 + s) / (ψ 1 + 1), (one_lt_div (by linarith [hψ.pos one_pos])).2
      (by linarith), ?_⟩
    filter_upwards [eventually_ge_atTop 1] with t ht
    have htpos : (0:ℝ) < t := by linarith
    unfold dil
    have hψt := hψ.pos htpos
    have hψ1 := hψ.pos one_pos
    have hmono : ψ t ≤ ψ (s * t) := hψ.mono htpos (by nlinarith)
    have hlin : ψ t ≤ ψ 1 * t := by
      have := hψ.div_anti one_pos ht
      rw [div_one, div_le_iff₀ htpos] at this; exact this
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith

variable [SFinite μ]

/-- Two comparable gauges give the same Marcinkiewicz space with equivalent norms. -/
noncomputable def MSp.equivOfComparable {ψ₁ ψ₂ : ℝ → ℝ} (h₁ : IsGauge ψ₁) (h₂ : IsGauge ψ₂)
    {γr K₁ K₂ : ℝ} (hγr : 0 < γr) (hμ : μ univ = ENNReal.ofReal γr) (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) (hle₁ : ∀ t, 0 < t → t ≤ γr → ψ₂ t ≤ K₁ * ψ₁ t)
    (hle₂ : ∀ t, 0 < t → t ≤ γr → ψ₁ t ≤ K₂ * ψ₂ t) : MSp μ ψ₁ ≃L[ℝ] MSp μ ψ₂ := by
  have hA : ∀ f : X →ₘ[μ] ℝ, mnorm μ ψ₁ f ≤ ENNReal.ofReal K₁ * mnorm μ ψ₂ f := fun f =>
    marcNorm_le_of_le_on h₁ h₂ hγr hμ hK₁ hle₁ _
  have hB : ∀ f : X →ₘ[μ] ℝ, mnorm μ ψ₂ f ≤ ENNReal.ofReal K₂ * mnorm μ ψ₁ f := fun f =>
    marcNorm_le_of_le_on h₂ h₁ hγr hμ hK₂ hle₂ _
  let e : MSp μ ψ₁ ≃ₗ[ℝ] MSp μ ψ₂ :=
    { toFun := fun f => ⟨f.1, lt_of_le_of_lt (hB f.1)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top f.2)⟩
      invFun := fun f => ⟨f.1, lt_of_le_of_lt (hA f.1)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top f.2)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine e.toContinuousLinearEquivOfBounds K₂ K₁ (fun f => ?_) (fun f => ?_)
  · show (mnorm μ ψ₂ f.1).toReal ≤ K₂ * (mnorm μ ψ₁ f.1).toReal
    calc (mnorm μ ψ₂ f.1).toReal ≤ (ENNReal.ofReal K₂ * mnorm μ ψ₁ f.1).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top f.2).ne (hB f.1)
      _ = K₂ * (mnorm μ ψ₁ f.1).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK₂.le]
  · show (mnorm μ ψ₁ f.1).toReal ≤ K₁ * (mnorm μ ψ₂ f.1).toReal
    calc (mnorm μ ψ₁ f.1).toReal ≤ (ENNReal.ofReal K₁ * mnorm μ ψ₂ f.1).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top f.2).ne (hA f.1)
      _ = K₁ * (mnorm μ ψ₂ f.1).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK₁.le]

end Finite

/-- **Thesis, Theorem 5.5 (i), sufficiency.** For finite `γ`, condition (23) at `0` suffices.
(The imported statements are needed for the space of the auxiliary gauge `ψ(t) + t`.) -/
theorem thesis_theorem_5_5_i {γr : ℝ} (hγr : 0 < γr) (hiso : Imported.IsoTheorem)
    (hK : Imported.KuehnSufficiency (MSp (μγ (ENNReal.ofReal γr)) fun t => ψ t + t))
    (h233 : Imported.Prop233 (MSp (μγ (ENNReal.ofReal γr)) fun t => ψ t + t))
    (h27 : Imported.Theorem27 (MSp (μγ (ENNReal.ofReal γr)) fun t => ψ t + t))
    (hψ : IsGauge ψ) {s : ℝ} (hs : 1 < s) (h0 : LowerGapAtZero ψ s) :
    IsGrothendieck (MSp (μγ (ENNReal.ofReal γr)) ψ) := by
  have hG := thesis_theorem_5_5_sufficiency (ENNReal.ofReal γr) hiso hK h233 h27 hψ.add_id
    ⟨s, hs, hψ.lowerGap_add_id hs h0⟩
  have hμ : (μγ (ENNReal.ofReal γr)) univ = ENNReal.ofReal γr := by
    rw [Measure.restrict_apply_univ, volume_Iγ]
  have hψγ := hψ.pos hγr
  refine hG.of_equiv (MSp.equivOfComparable hψ.add_id hψ hγr hμ one_pos
    (show 0 < 1 + γr / ψ γr by positivity) (fun t ht _ => by
      simp only [one_mul]; linarith) (fun t ht htγ => ?_))
  -- `t ≤ (γr / ψ γr) ψ t` since `ψ(t)/t` is nonincreasing
  have h := hψ.div_anti ht htγ
  rw [div_le_div_iff₀ hγr ht] at h
  have : t ≤ γr / ψ γr * ψ t := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hψγ]; linarith
  linarith

end GM
