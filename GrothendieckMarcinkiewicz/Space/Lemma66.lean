import GrothendieckMarcinkiewicz.Space.Prop67

/-!
# Lemma 6.6: conditional expectations on fully symmetric spaces

**Thesis, Lemma 6.6.** Let `Λ ⊆ Σ` be a σ-finite sub-σ-algebra and `E` a fully symmetric
rearrangement invariant Banach function space. The conditional expectation `E(· | Λ)`, defined by
`∫_A E(f | Λ) dμ = ∫_A f dμ` for all `Λ`-measurable `A` of finite measure, is a well-defined
contraction on `E`.

Construction (`exists_condExp_local`). Elements of `E` are integrable on sets of finite measure.
Split `X` along the disjointed spanning sets `Dₖ` of `μ|Λ` and put `G = μ[1_{Dₖ} f | Λ]` on `Dₖ`.
Then `G` is `Λ`-measurable with the defining property, and, by Jensen's inequality on each
piece, `∫ (|G| - c)⁺ ≤ ∫ (|f| - c)⁺` for every level `c`. By the truncation formula this gives
`∫₀ᵗ G* ≤ ∫₀ᵗ f*`, so `‖G‖_E ≤ ‖f‖_E` by full symmetry. Uniqueness (`Λ`-measurable functions
are determined by their integrals over `Λ`-sets of finite measure) gives linearity.

The thesis obtains the estimate from the `K`-functional of `(L¹, L^∞)`; the truncation formula
is the same formula.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GM

variable {X : Type*} {m m₀ : MeasurableSpace X} {μ : Measure X}

section Core

variable (μ) (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
include hm

/-- The disjointed spanning sets of `μ|Λ`. -/
noncomputable def cePiece (k : ℕ) : Set X := disjointed (spanningSets (μ.trim hm)) k

theorem measurableSet_cePiece (k : ℕ) : MeasurableSet[m] (cePiece μ hm k) :=
  MeasurableSet.disjointed (fun j => measurableSet_spanningSets (μ.trim hm) j) k

theorem measure_cePiece_lt_top (k : ℕ) : μ (cePiece μ hm k) < ∞ := by
  have h := measure_spanningSets_lt_top (μ.trim hm) k
  rw [trim_measurableSet_eq hm (measurableSet_spanningSets (μ.trim hm) k)] at h
  exact lt_of_le_of_lt (measure_mono (disjointed_subset _ k)) h

theorem pairwise_disjoint_cePiece : Pairwise (Function.onFun Disjoint (cePiece μ hm)) :=
  disjoint_disjointed _

theorem iUnion_cePiece : ⋃ k, cePiece μ hm k = univ := by
  show ⋃ k, disjointed (spanningSets (μ.trim hm)) k = univ
  rw [iUnion_disjointed, iUnion_spanningSets]

theorem exists_mem_cePiece (x : X) : ∃ k, x ∈ cePiece μ hm k := by
  have : x ∈ ⋃ k, cePiece μ hm k := by rw [iUnion_cePiece]; trivial
  exact mem_iUnion.1 this

open Classical in
/-- The index of the piece containing `x`. -/
noncomputable def cePieceIdx (x : X) : ℕ := Nat.find (exists_mem_cePiece μ hm x)

theorem mem_cePiece_cePieceIdx (x : X) : x ∈ cePiece μ hm (cePieceIdx μ hm x) :=
  by classical exact Nat.find_spec (exists_mem_cePiece μ hm x)

theorem cePieceIdx_eq_iff {x : X} {k : ℕ} : cePieceIdx μ hm x = k ↔ x ∈ cePiece μ hm k := by
  constructor
  · rintro rfl; exact mem_cePiece_cePieceIdx μ hm x
  · intro hk
    by_contra hne
    exact Set.disjoint_left.1 (pairwise_disjoint_cePiece μ hm hne) (mem_cePiece_cePieceIdx μ hm x) hk

/-- **Lemma 6.6, construction.** For `f` integrable on sets of finite measure there is a
`Λ`-measurable `G`, integrable on `Λ`-sets of finite measure, with `∫_A G = ∫_A f` on them and
`∫ (|G| - c)⁺ ≤ ∫ (|f| - c)⁺` for every level `c`. -/
theorem exists_condExp_local {f : X → ℝ} (hfm : AEStronglyMeasurable f μ)
    (hfint : ∀ s, MeasurableSet s → μ s < ∞ → IntegrableOn f s μ) :
    ∃ G : X → ℝ, StronglyMeasurable[m] G ∧
      (∀ s, MeasurableSet[m] s → μ s < ∞ → IntegrableOn G s μ) ∧
      (∀ s, MeasurableSet[m] s → μ s < ∞ → ∫ x in s, G x ∂μ = ∫ x in s, f x ∂μ) ∧
      ∀ c : ℝ≥0∞, ∫⁻ x, (‖G x‖ₑ - c) ∂μ ≤ ∫⁻ x, (‖f x‖ₑ - c) ∂μ := by
  set D := cePiece μ hm
  have hD : ∀ k, MeasurableSet[m] (D k) := measurableSet_cePiece μ hm
  have hD₀ : ∀ k, MeasurableSet (D k) := fun k => hm _ (hD k)
  have hDfin : ∀ k, μ (D k) < ∞ := measure_cePiece_lt_top μ hm
  set h : ℕ → X → ℝ := fun k => (D k).indicator f
  have hint : ∀ k, Integrable (h k) μ := fun k =>
    (integrable_indicator_iff (hD₀ k)).2 (hfint _ (hD₀ k) (hDfin k))
  set F : ℕ → X → ℝ := fun k => μ[h k | m]
  set G : X → ℝ := fun x => F (cePieceIdx μ hm x) x
  have hGD : ∀ k, ∀ x ∈ D k, G x = F k x := fun k x hx => by
    show F (cePieceIdx μ hm x) x = F k x
    rw [(cePieceIdx_eq_iff μ hm).2 hx]
  -- measurability
  have hGm : StronglyMeasurable[m] G := by
    refine Measurable.stronglyMeasurable fun U hU => ?_
    have : G ⁻¹' U = ⋃ k, D k ∩ F k ⁻¹' U := by
      ext x
      simp only [mem_preimage, mem_iUnion, mem_inter_iff]
      constructor
      · intro hx; exact ⟨cePieceIdx μ hm x, mem_cePiece_cePieceIdx μ hm x, hx⟩
      · rintro ⟨k, hk, hx⟩; rwa [hGD k x hk]
    rw [this]
    exact MeasurableSet.iUnion fun k =>
      (hD k).inter (stronglyMeasurable_condExp.measurable hU)
  have hdis : Pairwise (Function.onFun Disjoint D) := pairwise_disjoint_cePiece μ hm
  have hsplit : ∀ t : Set X, t = ⋃ k, t ∩ D k := fun t => by
    rw [← inter_iUnion, iUnion_cePiece μ hm, inter_univ]
  have hdis' : ∀ t : Set X, Pairwise (Function.onFun Disjoint fun k => t ∩ D k) :=
    fun t i j hij => (hdis hij).mono inter_subset_right inter_subset_right
  -- the estimate on each piece (Jensen)
  have key : ∀ c : ℝ, 0 ≤ c → ∀ k, ∀ t, MeasurableSet[m] t →
      ∫⁻ x in t ∩ D k, ENNReal.ofReal (‖G x‖ - c) ∂μ ≤
        ∫⁻ x in t ∩ D k, ENNReal.ofReal (‖f x‖ - c) ∂μ := by
    intro c hc k t ht
    set u : X → ℝ := fun y => max (‖h k y‖ - c) 0
    have hu_int : Integrable u μ := by
      refine Integrable.mono' (hint k).norm
        (((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable
          (hint k).norm.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
      simp only [u, Real.norm_eq_abs]
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [abs_nonneg (h k y)]) (abs_nonneg _)
    set w : X → ℝ := (D k).indicator fun _ => c
    haveI : IsFiniteMeasure (μ.restrict (D k)) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hDfin k⟩
    have hw_int : Integrable w μ := (integrable_indicator_iff (hD₀ k)).2 (integrable_const c)
    have hw_m : StronglyMeasurable[m] w := stronglyMeasurable_const.indicator (hD k)
    have hle1 : (fun y => ‖h k y‖) ≤ᵐ[μ] u + w := Eventually.of_forall fun y => by
      by_cases hy : y ∈ D k
      · simp only [Pi.add_apply, u, w, indicator_of_mem hy]
        linarith [le_max_left (‖h k y‖ - c) 0]
      · simp only [Pi.add_apply, u, w, h, indicator_of_notMem hy, norm_zero, add_zero]
        exact le_max_right _ _
    have hce : μ[(fun y => ‖h k y‖) | m] ≤ᵐ[μ] μ[u | m] + w := by
      have h1 := condExp_mono (m := m) (hint k).norm (hu_int.add hw_int) hle1
      have h2 := condExp_add hu_int hw_int m
      have h3 : μ[w | m] = w := condExp_of_stronglyMeasurable hm hw_m hw_int
      filter_upwards [h1, h2] with y hy1 hy2
      rw [hy2, h3] at hy1
      exact hy1
    have hnorm := norm_condExp_le (μ := μ) (m := m) (h k)
    have hpt : ∀ᵐ x ∂μ.restrict (t ∩ D k),
        ENNReal.ofReal (‖G x‖ - c) ≤ ENNReal.ofReal (μ[u | m] x) := by
      rw [ae_restrict_iff' ((hm _ ht).inter (hD₀ k))]
      filter_upwards [hce, hnorm] with x hx1 hx2 hxs
      rw [hGD k x hxs.2]
      refine ENNReal.ofReal_le_ofReal ?_
      have : w x = c := by simp [w, indicator_of_mem hxs.2]
      simp only [Pi.add_apply, this] at hx1
      show ‖F k x‖ - c ≤ _
      linarith
    have hnn : 0 ≤ᵐ[μ.restrict (t ∩ D k)] μ[u | m] :=
      ae_restrict_of_ae (condExp_nonneg (Eventually.of_forall fun y => le_max_right _ _))
    calc ∫⁻ x in t ∩ D k, ENNReal.ofReal (‖G x‖ - c) ∂μ
        ≤ ∫⁻ x in t ∩ D k, ENNReal.ofReal (μ[u | m] x) ∂μ := lintegral_mono_ae hpt
      _ = ENNReal.ofReal (∫ x in t ∩ D k, μ[u | m] x ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn hnn).symm
      _ = ENNReal.ofReal (∫ x in t ∩ D k, u x ∂μ) := by
          rw [setIntegral_condExp hm hu_int (ht.inter (hD k))]
      _ = ∫⁻ x in t ∩ D k, ENNReal.ofReal (u x) ∂μ :=
          ofReal_integral_eq_lintegral_ofReal hu_int.integrableOn
            (ae_restrict_of_ae (Eventually.of_forall fun y => le_max_right _ _))
      _ = ∫⁻ x in t ∩ D k, ENNReal.ofReal (‖f x‖ - c) ∂μ := by
          refine setLIntegral_congr_fun ((hm _ ht).inter (hD₀ k)) fun x hx => ?_
          simp only [u, h, indicator_of_mem hx.2]
          rw [ENNReal.ofReal_max, ENNReal.ofReal_zero]
          exact max_eq_left zero_le
  -- summing over the pieces
  have hsum : ∀ c : ℝ, 0 ≤ c → ∀ t, MeasurableSet[m] t →
      ∫⁻ x in t, ENNReal.ofReal (‖G x‖ - c) ∂μ ≤ ∫⁻ x in t, ENNReal.ofReal (‖f x‖ - c) ∂μ := by
    intro c hc t ht
    rw [hsplit t, lintegral_iUnion (fun k => (hm _ ht).inter (hD₀ k)) (hdis' t),
      lintegral_iUnion (fun k => (hm _ ht).inter (hD₀ k)) (hdis' t)]
    exact ENNReal.tsum_le_tsum fun k => key c hc k t ht
  have hofReal : ∀ (g : X → ℝ) x, ENNReal.ofReal (‖g x‖ - 0) = ‖g x‖ₑ := fun g x => by
    rw [sub_zero, ofReal_norm_eq_enorm]
  have hGint : ∀ s, MeasurableSet[m] s → μ s < ∞ → IntegrableOn G s μ := by
    intro s hs hμs
    refine ⟨hGm.aestronglyMeasurable.mono hm |>.restrict, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have h1 := hsum 0 le_rfl s hs
    simp only [hofReal] at h1
    exact lt_of_le_of_lt h1 (hfint s (hm _ hs) hμs).2
  refine ⟨G, hGm, hGint, fun s hs hμs => ?_, fun c => ?_⟩
  · -- the defining property
    have hGs := hGint s hs hμs
    have hfs := hfint s (hm _ hs) hμs
    rw [hsplit s] at hGs hfs ⊢
    rw [integral_iUnion (fun k => (hm _ hs).inter (hD₀ k)) (hdis' s) hGs,
      integral_iUnion (fun k => (hm _ hs).inter (hD₀ k)) (hdis' s) hfs]
    refine tsum_congr fun k => ?_
    calc ∫ x in s ∩ D k, G x ∂μ = ∫ x in s ∩ D k, F k x ∂μ :=
          setIntegral_congr_fun ((hm _ hs).inter (hD₀ k)) fun x hx => hGD k x hx.2
      _ = ∫ x in s ∩ D k, h k x ∂μ := setIntegral_condExp hm (hint k) (hs.inter (hD k))
      _ = ∫ x in s ∩ D k, f x ∂μ := setIntegral_congr_fun ((hm _ hs).inter (hD₀ k))
          fun x hx => by simp [h, indicator_of_mem hx.2]
  · -- the truncated integrals
    rcases eq_or_ne c ∞ with rfl | hc
    · simp
    have h1 := hsum c.toReal ENNReal.toReal_nonneg univ MeasurableSet.univ
    simp only [Measure.restrict_univ] at h1
    have hconv : ∀ (g : X → ℝ) x, ‖g x‖ₑ - c = ENNReal.ofReal (‖g x‖ - c.toReal) := fun g x => by
      rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc,
        ofReal_norm_eq_enorm]
    simp only [hconv]
    exact h1

end Core

/-! ### The operator on `E(μ)` -/

section ESp

variable {ρ₀ : (ℝ → ℝ≥0∞) → ℝ≥0∞}

/-- Elements of `E(μ)` are integrable on sets of finite measure. -/
theorem ESp.integrableOn [SFinite μ] {hρ : SymData (μ univ) ρ₀} (f : ESp μ hρ) {s : Set X}
    (hs : MeasurableSet s) (hμs : μ s < ∞) :
    IntegrableOn (f : X →ₘ[μ] ℝ) s μ := by
  refine ⟨(f : X →ₘ[μ] ℝ).aestronglyMeasurable.restrict, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  set g : X → ℝ≥0∞ := fun x => ‖(f : X →ₘ[μ] ℝ) x‖ₑ
  have hg : AEMeasurable g μ := (f : X →ₘ[μ] ℝ).aestronglyMeasurable.eNorm
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · rw [Measure.restrict_eq_zero.2 h0, lintegral_zero_measure]; exact ENNReal.zero_lt_top
  have h1 : ∫⁻ x in s, g x ∂μ = ∫⁻ x in s, hg.mk g x ∂μ :=
    lintegral_congr_ae (ae_restrict_of_ae hg.ae_eq_mk)
  rw [show (∫⁻ x in s, ‖(f : X →ₘ[μ] ℝ) x‖ₑ ∂μ) = ∫⁻ x in s, g x ∂μ from rfl, h1]
  refine lt_of_le_of_lt (setLIntegral_le_lintegral_rearr hg.measurable_mk hμs) ?_
  rw [← rearr_congr_ae hg.ae_eq_mk]
  exact lintegral_rearr_lt_top hρ f.2 (ENNReal.toReal_pos h0 hμs.ne)

variable [SFinite μ] (hρ : SymData (μ univ) ρ₀) (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
include hm

/-- The conditional expectation of an element of `E(μ)` exists in `E(μ)`, with smaller norm. -/
theorem ESp.exists_condExp (f : ESp μ hρ) :
    ∃ g : ESp μ hρ, ‖g‖ ≤ ‖f‖ ∧ AEStronglyMeasurable[m] (g : X →ₘ[μ] ℝ) μ ∧
      ∀ s, MeasurableSet[m] s → μ s < ∞ →
        ∫ x in s, (g : X →ₘ[μ] ℝ) x ∂μ = ∫ x in s, (f : X →ₘ[μ] ℝ) x ∂μ := by
  obtain ⟨G, hGm, -, hGeq, hGtsub⟩ := exists_condExp_local μ hm
    (f : X →ₘ[μ] ℝ).aestronglyMeasurable fun s hs hμs => ESp.integrableOn f hs hμs
  set g0 : X →ₘ[μ] ℝ := AEEqFun.mk G (hGm.mono hm).aestronglyMeasurable
  have hg0 : ⇑g0 =ᵐ[μ] G := AEEqFun.coeFn_mk _ _
  have hle : fnorm (symNorm μ ρ₀) g0 ≤ fnorm (symNorm μ ρ₀) (f : X →ₘ[μ] ℝ) := by
    unfold fnorm symNorm
    refine hρ.sym _ _ fun t ht => ?_
    rw [rearr_μγ_rearr, rearr_μγ_rearr]
    refine lintegral_rearr_le_of_tsub g0.aestronglyMeasurable.eNorm
      (f : X →ₘ[μ] ℝ).aestronglyMeasurable.eNorm (fun c => ?_) ht.le
    calc ∫⁻ x, (‖g0 x‖ₑ - c) ∂μ = ∫⁻ x, (‖G x‖ₑ - c) ∂μ :=
          lintegral_congr_ae (hg0.mono fun x hx => by simp only [hx])
      _ ≤ _ := hGtsub c
  refine ⟨⟨g0, lt_of_le_of_lt hle f.2⟩, ?_, ?_, fun s hs hμs => ?_⟩
  · rw [FSp.norm_def, FSp.norm_def]
    exact ENNReal.toReal_mono f.2.ne hle
  · exact ⟨G, hGm, hg0⟩
  · show ∫ x in s, g0 x ∂μ = _
    rw [setIntegral_congr_ae (hm _ hs) (hg0.mono fun x hx _ => hx), hGeq s hs hμs]

/-- **Thesis, Lemma 6.6.** For a σ-finite sub-σ-algebra `Λ`, the conditional expectation
`E(· | Λ)`, characterized by `∫_A E(f | Λ) = ∫_A f` for `Λ`-measurable `A` of finite measure, is a
well-defined linear contraction on `E(μ)` with `Λ`-measurable values. -/
theorem thesis_lemma_6_6 :
    ∃ P : ESp μ hρ →L[ℝ] ESp μ hρ, (∀ f, ‖P f‖ ≤ ‖f‖) ∧
      (∀ f, AEStronglyMeasurable[m] ((P f : ESp μ hρ) : X →ₘ[μ] ℝ) μ) ∧
      ∀ f s, MeasurableSet[m] s → μ s < ∞ →
        ∫ x in s, ((P f : ESp μ hρ) : X →ₘ[μ] ℝ) x ∂μ = ∫ x in s, (f : X →ₘ[μ] ℝ) x ∂μ := by
  choose P0 hP0n hP0m hP0i using ESp.exists_condExp hρ hm
  -- uniqueness
  have huniq : ∀ a b : ESp μ hρ, AEStronglyMeasurable[m] (a : X →ₘ[μ] ℝ) μ →
      AEStronglyMeasurable[m] (b : X →ₘ[μ] ℝ) μ →
      (∀ s, MeasurableSet[m] s → μ s < ∞ →
        ∫ x in s, (a : X →ₘ[μ] ℝ) x ∂μ = ∫ x in s, (b : X →ₘ[μ] ℝ) x ∂μ) → a = b := by
    intro a b ha hb hab
    apply Subtype.ext
    exact AEEqFun.ext (ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hm
      (fun s hs hμs => ESp.integrableOn a (hm _ hs) hμs)
      (fun s hs hμs => ESp.integrableOn b (hm _ hs) hμs) hab ha hb)
  have hcoe_add : ∀ a b : ESp μ hρ, ((a + b : ESp μ hρ) : X →ₘ[μ] ℝ) =ᵐ[μ]
      (a : X →ₘ[μ] ℝ) + (b : X →ₘ[μ] ℝ) := fun a b => AEEqFun.coeFn_add _ _
  have hcoe_smul : ∀ (c : ℝ) (a : ESp μ hρ), ((c • a : ESp μ hρ) : X →ₘ[μ] ℝ) =ᵐ[μ]
      c • (a : X →ₘ[μ] ℝ) := fun c a => AEEqFun.coeFn_smul _ _
  have hadd : ∀ a b, P0 (a + b) = P0 a + P0 b := by
    intro a b
    refine huniq _ _ (hP0m _) ?_ fun s hs hμs => ?_
    · exact ((hP0m a).add (hP0m b)).congr (hcoe_add _ _).symm
    · have hi := fun (u : ESp μ hρ) => ESp.integrableOn u (hm _ hs) hμs
      rw [hP0i _ s hs hμs, setIntegral_congr_ae (hm _ hs) ((hcoe_add a b).mono fun x hx _ => hx),
        setIntegral_congr_ae (hm _ hs) ((hcoe_add (P0 a) (P0 b)).mono fun x hx _ => hx)]
      simp only [Pi.add_apply]
      rw [integral_add (hi a) (hi b), integral_add (hi _) (hi _), hP0i a s hs hμs,
        hP0i b s hs hμs]
  have hsmul : ∀ (c : ℝ) a, P0 (c • a) = c • P0 a := by
    intro c a
    refine huniq _ _ (hP0m _) ?_ fun s hs hμs => ?_
    · exact ((hP0m a).const_smul c).congr (hcoe_smul _ _).symm
    · rw [hP0i _ s hs hμs, setIntegral_congr_ae (hm _ hs) ((hcoe_smul c a).mono fun x hx _ => hx),
        setIntegral_congr_ae (hm _ hs) ((hcoe_smul c (P0 a)).mono fun x hx _ => hx)]
      simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hP0i a s hs hμs]
  set L : ESp μ hρ →ₗ[ℝ] ESp μ hρ := { toFun := P0, map_add' := hadd, map_smul' := hsmul }
  exact ⟨L.mkContinuous 1 fun f => by rw [one_mul]; exact hP0n f, hP0n, hP0m, hP0i⟩

end ESp

end GM
