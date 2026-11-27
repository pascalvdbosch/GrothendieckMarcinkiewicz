import GrothendieckMarcinkiewicz.Space.CompMP
import GrothendieckMarcinkiewicz.Space.Necessity

/-!
# Removing atoms: `M_ψ(μ)` is a retract of `M_ψ(μ ⊗ λ)`

Thesis, Proposition 6.7, step 2 (with Lemma 6.6). For a σ-finite measure `μ` on `X`, let
`ρ = μ ⊗ λ|(0,1]` on `X × ℝ`. The map `J f = f ∘ pr₁` is an isometry `M_ψ(μ) → M_ψ(ρ)`, and the
averaging operator `(P g)(x) = ∫₀¹ g(x, s) ds` is a contraction `M_ψ(ρ) → M_ψ(μ)` with
`P J = id`. Contractivity of `P` follows from the truncation formula: by Jensen,
`∫ (|Pg| - c)⁺ dμ ≤ ∫ (|g| - c)⁺ dρ` for every level `c`. The thesis obtains Lemma 6.6 from the
`K`-functional formula of Bennett–Sharpley; the truncation formula is exactly that formula for
the couple `(L¹, L^∞)`.

Consequently the Grothendieck property passes from `M_ψ(ρ)` to `M_ψ(μ)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GM

/-- Lebesgue measure on `(0, 1]`. -/
noncomputable abbrev lebI : Measure ℝ := volume.restrict (Ioc 0 1)

theorem lebI_univ : lebI univ = 1 := by
  rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]

instance : IsProbabilityMeasure lebI := ⟨lebI_univ⟩

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] {ψ : ℝ → ℝ}

/-- The product measure `μ ⊗ λ|(0,1]`. -/
noncomputable abbrev prodI (μ : Measure X) : Measure (X × ℝ) := μ.prod lebI

omit [SigmaFinite μ] in
theorem measurePreserving_fst : MeasurePreserving Prod.fst (prodI μ) μ :=
  ⟨measurable_fst, by rw [Measure.map_fst_prod, lebI_univ, one_smul]⟩

/-- Comparison of `∫₀ᵗ` of rearrangements from comparison of truncated integrals. -/
theorem lintegral_rearr_le_of_tsub {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {μY : Measure Y} {μZ : Measure Z} [SFinite μY] [SFinite μZ] {u : Y → ℝ≥0∞}
    {v : Z → ℝ≥0∞} (hu : AEMeasurable u μY) (hv : AEMeasurable v μZ)
    (h : ∀ c, ∫⁻ y, (u y - c) ∂μY ≤ ∫⁻ z, (v z - c) ∂μZ) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ r in Ioc 0 t, rearr μY u r ≤ ∫⁻ r in Ioc 0 t, rearr μZ v r := by
  rw [rearr_congr_ae hu.ae_eq_mk, rearr_congr_ae hv.ae_eq_mk,
    lintegral_Ioc_rearr_eq_iInf hu.measurable_mk ht, lintegral_Ioc_rearr_eq_iInf hv.measurable_mk ht]
  refine iInf_mono fun c => add_le_add_left ?_ _
  calc ∫⁻ y, (hu.mk u y - c) ∂μY = ∫⁻ y, (u y - c) ∂μY :=
        lintegral_congr_ae (hu.ae_eq_mk.mono fun y hy => by simp only [hy])
    _ ≤ ∫⁻ z, (v z - c) ∂μZ := h c
    _ = ∫⁻ z, (hv.mk v z - c) ∂μZ :=
        lintegral_congr_ae (hv.ae_eq_mk.mono fun y hy => by simp only [hy])

/-- Jensen for the probability measure `λ|(0,1]`: `(∫ a) - c ≤ ∫ (a - c)`. -/
theorem lintegral_sub_le (a : ℝ → ℝ≥0∞) (c : ℝ≥0∞) :
    (∫⁻ s, a s ∂lebI) - c ≤ ∫⁻ s, (a s - c) ∂lebI := by
  rw [tsub_le_iff_right]
  calc ∫⁻ s, a s ∂lebI ≤ ∫⁻ s, ((a s - c) + c) ∂lebI := lintegral_mono fun s => le_tsub_add
    _ = (∫⁻ s, (a s - c) ∂lebI) + c := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, lebI_univ, mul_one]

namespace AEEqFun'

/-- The averaging operator `(P g)(x) = ∫₀¹ g(x, s) ds` on a.e. classes. -/
noncomputable def avg (g : X × ℝ →ₘ[prodI μ] ℝ) : X →ₘ[μ] ℝ :=
  AEEqFun.mk (fun x => ∫ s, g (x, s) ∂lebI) g.aestronglyMeasurable.integral_prod_right'

omit [SigmaFinite μ] in
theorem coeFn_avg (g : X × ℝ →ₘ[prodI μ] ℝ) :
    ⇑(avg g) =ᵐ[μ] fun x => ∫ s, g (x, s) ∂lebI :=
  AEEqFun.coeFn_mk _ _

omit [SigmaFinite μ] in
/-- The truncated integrals decrease under averaging. -/
theorem lintegral_tsub_avg_le (g : X × ℝ →ₘ[prodI μ] ℝ) (c : ℝ≥0∞) :
    ∫⁻ x, (‖avg g x‖ₑ - c) ∂μ ≤ ∫⁻ p, (‖g p‖ₑ - c) ∂(prodI μ) := by
  rw [lintegral_prod _ (g.aestronglyMeasurable.eNorm.sub_const c)]
  refine lintegral_mono_ae ((coeFn_avg g).mono fun x hx => ?_)
  rw [hx]
  calc ‖∫ s, g (x, s) ∂lebI‖ₑ - c ≤ (∫⁻ s, ‖g (x, s)‖ₑ ∂lebI) - c :=
        tsub_le_tsub_right (enorm_integral_le_lintegral_enorm _) c
    _ ≤ ∫⁻ s, (‖g (x, s)‖ₑ - c) ∂lebI := lintegral_sub_le _ c

theorem mnorm_avg_le (g : X × ℝ →ₘ[prodI μ] ℝ) : mnorm μ ψ (avg g) ≤ mnorm (prodI μ) ψ g := by
  refine iSup₂_le fun t ht => le_trans ?_ (le_marcNorm _ ht)
  gcongr (ENNReal.ofReal (ψ t))⁻¹ * ?_
  exact lintegral_rearr_le_of_tsub (avg g).aestronglyMeasurable.eNorm
    g.aestronglyMeasurable.eNorm (lintegral_tsub_avg_le g) ht.le

/-- Sections of an element of `M_ψ(μ ⊗ λ)` are integrable almost everywhere. -/
theorem ae_integrable_section (hψ : IsGauge ψ) (g : MSp (prodI μ) ψ) :
    ∀ᵐ x ∂μ, Integrable (fun s => (g : X × ℝ →ₘ[prodI μ] ℝ) (x, s)) lebI := by
  set G : X × ℝ → ℝ≥0∞ := fun p => ‖(g : X × ℝ →ₘ[prodI μ] ℝ) p‖ₑ
  have hG : AEMeasurable G (prodI μ) := (g : X × ℝ →ₘ[prodI μ] ℝ).aestronglyMeasurable.eNorm
  -- the level `c₀ = G*(1)` has `∫ (G - c₀) ≤ ∫₀¹ G* < ∞`
  set c₀ := rearr (prodI μ) G 1
  have hfin1 : ∫⁻ r in Ioc 0 1, rearr (prodI μ) G r < ∞ := by
    have h := le_marcNorm (μ := prodI μ) (ψ := ψ) G one_pos
    have hψ1 := hψ.pos one_pos
    rw [ENNReal.inv_mul_le_iff (by simpa using hψ1) ENNReal.ofReal_ne_top] at h
    exact lt_of_le_of_lt h (ENNReal.mul_lt_top ENNReal.ofReal_lt_top g.2)
  have hc₀ : c₀ < ∞ := by
    have h := mul_rearr_le_lintegral (μ := prodI μ) G 1
    rw [ENNReal.ofReal_one, one_mul] at h
    exact lt_of_le_of_lt h hfin1
  have htsub : ∫⁻ p, (G p - c₀) ∂(prodI μ) < ∞ := by
    rw [lintegral_congr_ae (hG.ae_eq_mk.mono fun p hp => by rw [hp]),
      ← lintegral_tsub_rearr hG.measurable_mk c₀, ← rearr_congr_ae hG.ae_eq_mk]
    have hzero : ∀ r ∈ Ioi (1 : ℝ), rearr (prodI μ) G r - c₀ = 0 := fun r hr =>
      tsub_eq_zero_of_le (rearr_anti G (le_of_lt hr))
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, lintegral_union measurableSet_Ioi
      (Ioc_disjoint_Ioi le_rfl), setLIntegral_congr_fun measurableSet_Ioi hzero, lintegral_zero,
      add_zero]
    exact lt_of_le_of_lt (lintegral_mono fun r => tsub_le_self) hfin1
  rw [lintegral_prod _ (hG.sub_const c₀)] at htsub
  have hae := ae_lt_top' (hG.sub_const c₀).lintegral_prod_right' htsub.ne
  filter_upwards [hae, (g : X × ℝ →ₘ[prodI μ] ℝ).aestronglyMeasurable.prodMk_left] with x hx hxm
  refine ⟨hxm, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have : ∫⁻ s, G (x, s) ∂lebI ≤ (∫⁻ s, (G (x, s) - c₀) ∂lebI) + c₀ := by
    calc ∫⁻ s, G (x, s) ∂lebI ≤ ∫⁻ s, ((G (x, s) - c₀) + c₀) ∂lebI :=
          lintegral_mono fun s => le_tsub_add
      _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, lebI_univ, mul_one]
  exact lt_of_le_of_lt this (ENNReal.add_lt_top.2 ⟨hx, hc₀⟩)

theorem avg_add (hψ : IsGauge ψ) (g h : MSp (prodI μ) ψ) :
    avg ((g : X × ℝ →ₘ[prodI μ] ℝ) + (h : X × ℝ →ₘ[prodI μ] ℝ)) =
      avg (g : X × ℝ →ₘ[prodI μ] ℝ) + avg (h : X × ℝ →ₘ[prodI μ] ℝ) := by
  rw [AEEqFun.ext_iff]
  filter_upwards [coeFn_avg ((g : X × ℝ →ₘ[prodI μ] ℝ) + (h : X × ℝ →ₘ[prodI μ] ℝ)),
    coeFn_avg (g : X × ℝ →ₘ[prodI μ] ℝ), coeFn_avg (h : X × ℝ →ₘ[prodI μ] ℝ),
    AEEqFun.coeFn_add (avg (g : X × ℝ →ₘ[prodI μ] ℝ)) (avg (h : X × ℝ →ₘ[prodI μ] ℝ)),
    ae_integrable_section hψ g, ae_integrable_section hψ h,
    Measure.ae_ae_of_ae_prod (AEEqFun.coeFn_add (g : X × ℝ →ₘ[prodI μ] ℝ)
      (h : X × ℝ →ₘ[prodI μ] ℝ))]
    with x h1 h2 h3 h4 hig hih hadd
  rw [h1, h4, Pi.add_apply, h2, h3, ← integral_add hig hih]
  exact integral_congr_ae (hadd.mono fun s hs => by simpa using hs)

omit [SigmaFinite μ] in
theorem avg_smul (c : ℝ) (g : X × ℝ →ₘ[prodI μ] ℝ) : avg (c • g) = c • avg g := by
  rw [AEEqFun.ext_iff]
  filter_upwards [coeFn_avg (c • g), coeFn_avg g, AEEqFun.coeFn_smul c (avg g),
    Measure.ae_ae_of_ae_prod (AEEqFun.coeFn_smul c g)] with x h1 h2 h3 hsm
  rw [h1, h3, Pi.smul_apply, h2, smul_eq_mul, ← integral_const_mul]
  exact integral_congr_ae (hsm.mono fun s hs => by simpa using hs)

end AEEqFun'

namespace MSp

/-- The averaging map as a linear map. -/
noncomputable def avgLin (hψ : IsGauge ψ) : MSp (prodI μ) ψ →ₗ[ℝ] MSp μ ψ where
  toFun g := ⟨AEEqFun'.avg (g : X × ℝ →ₘ[prodI μ] ℝ), by
    show mnorm μ ψ (AEEqFun'.avg (g : X × ℝ →ₘ[prodI μ] ℝ)) < ⊤
    exact lt_of_le_of_lt (AEEqFun'.mnorm_avg_le _) (show mnorm (prodI μ) ψ _ < ⊤ from g.2)⟩
  map_add' g h := by
    apply Subtype.ext
    simp only [Submodule.coe_add]
    exact AEEqFun'.avg_add hψ g h
  map_smul' c g := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, RingHom.id_apply]
    exact AEEqFun'.avg_smul c (g : X × ℝ →ₘ[prodI μ] ℝ)

theorem coe_avgLin (hψ : IsGauge ψ) (g : MSp (prodI μ) ψ) :
    ((avgLin hψ g : MSp μ ψ) : X →ₘ[μ] ℝ) = AEEqFun'.avg (g : X × ℝ →ₘ[prodI μ] ℝ) := rfl

theorem norm_avgLin_le (hψ : IsGauge ψ) (g : MSp (prodI μ) ψ) : ‖avgLin hψ g‖ ≤ ‖g‖ := by
  rw [norm_def, norm_def, coe_avgLin]
  exact ENNReal.toReal_mono (show mnorm (prodI μ) ψ (g : X × ℝ →ₘ[prodI μ] ℝ) < ⊤ from g.2).ne
    (AEEqFun'.mnorm_avg_le _)

/-- The averaging projection `P : M_ψ(μ ⊗ λ) → M_ψ(μ)`. -/
noncomputable def avgL (hψ : IsGauge ψ) : MSp (prodI μ) ψ →L[ℝ] MSp μ ψ :=
  (avgLin hψ).mkContinuous 1 fun g => by rw [one_mul]; exact norm_avgLin_le hψ g

theorem coe_avgL (hψ : IsGauge ψ) (g : MSp (prodI μ) ψ) :
    ((avgL hψ g : MSp μ ψ) : X →ₘ[μ] ℝ) = AEEqFun'.avg (g : X × ℝ →ₘ[prodI μ] ℝ) := rfl

theorem avgL_compMPL (hψ : IsGauge ψ) (f : MSp μ ψ) :
    avgL hψ (compMPL (ψ := ψ) measurePreserving_fst f) = f := by
  apply Subtype.ext
  rw [coe_avgL, coe_compMPL, AEEqFun.ext_iff]
  filter_upwards [AEEqFun'.coeFn_avg (AEEqFun'.compMP measurePreserving_fst (f : X →ₘ[μ] ℝ)),
    Measure.ae_ae_of_ae_prod (AEEqFun'.coeFn_compMP measurePreserving_fst (f : X →ₘ[μ] ℝ))]
    with x h1 h2
  rw [h1, integral_congr_ae (h2.mono fun s hs => by simpa using hs)]
  simp [lebI_univ]

/-- **Thesis, Proposition 6.7, step 2.** If `M_ψ(μ ⊗ λ)` is Grothendieck, so is `M_ψ(μ)`. -/
theorem isGrothendieck_of_prodI (hψ : IsGauge ψ) (h : IsGrothendieck (MSp (prodI μ) ψ)) :
    IsGrothendieck (MSp μ ψ) :=
  h.of_retract (avgL hψ) (compMPL measurePreserving_fst) (avgL_compMPL hψ)

end MSp

end GM
