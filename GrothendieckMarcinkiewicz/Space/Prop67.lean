import GrothendieckMarcinkiewicz.Space.Symmetric
import GrothendieckMarcinkiewicz.Space.Theorem68General

/-!
# Proposition 6.7 for fully symmetric spaces

**Thesis, Proposition 6.7.** If a fully symmetric Banach function space `E(0, γ)` with the Fatou
property is Grothendieck, then so is `E(μ)` for every σ-finite `μ` with `μ(X) = γ`.

The proof follows the route already used for `M_ψ` (`Space/Product`, `Space/Theorem68`,
`Space/Theorem68General`), now for an arbitrary fully symmetric `ρ₀`:

1. composition with measure-preserving maps is an isometry between the spaces `E(·)`
   (rearrangements are preserved);
2. **Lemma 6.6** for the product `μ ⊗ λ|(0,1]`: averaging over the second factor is a contraction
   `E(μ ⊗ λ) → E(μ)` (it decreases every `∫₀ᵗ (·)*`, and `ρ₀` is fully symmetric); so `E(μ)` is a
   retract of `E(μ ⊗ λ)`;
3. on a standard Borel space, `μ ⊗ λ` is isomorphic mod null sets to Lebesgue measure on
   `(0, γ)` (`isoTheoremStd`, Theorem 6.4);
4. a general σ-finite space is reduced to standard Borel pushforwards with Lemma 1.30.

Finally `E(0, γ)` in the sense of `ρ₀` itself (`FSp hρ.fn`) and in the sense of Equation (30)
(`ESp (μγ γ)`) coincide isometrically, and Theorem 6.8 is recovered as Proposition 6.7 for the
Marcinkiewicz norm.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GM

variable {ρ₀ : (ℝ → ℝ≥0∞) → ℝ≥0∞}

theorem μγ_univ (γ : ℝ≥0∞) : μγ γ univ = γ := by
  rw [Measure.restrict_apply_univ, volume_Iγ]

theorem rearr_μγ_rearr_of {X : Type*} [MeasurableSpace X] {μ : Measure X} {γ : ℝ≥0∞}
    (hγ : μ univ = γ) (f : X → ℝ≥0∞) : rearr (μγ γ) (rearr μ f) = rearr μ f := by
  subst hγ; exact rearr_μγ_rearr f

/-! ### Composition -/

section Comp

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {f : Y → X} (hf : MeasurePreserving f ν μ)

theorem fnorm_symNorm_compMP (g : X →ₘ[μ] ℝ) :
    fnorm (symNorm ν ρ₀) (AEEqFun'.compMP hf g) = fnorm (symNorm μ ρ₀) g := by
  have h1 : (fun x => ‖AEEqFun'.compMP hf g x‖ₑ) =ᵐ[ν] (fun y => ‖g y‖ₑ) ∘ f :=
    (AEEqFun'.coeFn_compMP hf g).mono fun x hx => by simp only [hx, Function.comp_apply]
  unfold fnorm symNorm
  rw [rearr_congr_ae h1, AEEqFun'.rearr_comp hf g.aestronglyMeasurable.eNorm]

include hf in
theorem univ_eq_of_mp : ν univ = μ univ := by
  rw [← hf.measure_preimage MeasurableSet.univ.nullMeasurableSet, preimage_univ]

variable [SFinite μ] [SFinite ν]

/-- The isometry `g ↦ g ∘ f : E(μ) → E(ν)`. -/
noncomputable def ESp.compMPL (hμ : SymData (μ univ) ρ₀) (hν : SymData (ν univ) ρ₀) :
    ESp μ hμ →L[ℝ] ESp ν hν :=
  LinearMap.mkContinuous
    { toFun := fun g => ⟨AEEqFun'.compMP hf g, by
        show fnorm (symNorm ν ρ₀) _ < ⊤
        rw [fnorm_symNorm_compMP]; exact g.2⟩
      map_add' := fun g h => Subtype.ext (AEEqFun'.compMP_add hf g h)
      map_smul' := fun c g => Subtype.ext (AEEqFun'.compMP_smul hf c g) }
    1 (fun g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [FSp.norm_def, FSp.norm_def]
      show (fnorm (symNorm ν ρ₀) (AEEqFun'.compMP hf (g : X →ₘ[μ] ℝ))).toReal ≤ _
      rw [fnorm_symNorm_compMP])

theorem ESp.coe_compMPL (hμ : SymData (μ univ) ρ₀) (hν : SymData (ν univ) ρ₀) (g : ESp μ hμ) :
    ((ESp.compMPL hf hμ hν g : ESp ν hν) : Y →ₘ[ν] ℝ) = AEEqFun'.compMP hf g := rfl

theorem ESp.norm_compMPL (hμ : SymData (μ univ) ρ₀) (hν : SymData (ν univ) ρ₀) (g : ESp μ hμ) :
    ‖ESp.compMPL hf hμ hν g‖ = ‖g‖ := by
  rw [FSp.norm_def, FSp.norm_def, ESp.coe_compMPL, fnorm_symNorm_compMP]

end Comp

/-- Transfer of the Grothendieck property along an isomorphism of measure spaces. -/
theorem ESp.isGrothendieck_of_iso {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {μY : Measure Y} {μZ : Measure Z} [SFinite μY] [SFinite μZ] {φ : Z → Y} {χ : Y → Z}
    (hφ : MeasurePreserving φ μZ μY) (hχ : MeasurePreserving χ μY μZ)
    (hinv : ∀ᵐ z ∂μZ, χ (φ z) = z) (hY : SymData (μY univ) ρ₀) (hZ : SymData (μZ univ) ρ₀)
    (h : IsGrothendieck (ESp μY hY)) : IsGrothendieck (ESp μZ hZ) := by
  refine h.of_retract (ESp.compMPL hφ hY hZ) (ESp.compMPL hχ hZ hY) fun f => ?_
  apply Subtype.ext
  rw [ESp.coe_compMPL, ESp.coe_compMPL, AEEqFun.ext_iff]
  filter_upwards [AEEqFun'.coeFn_compMP hφ (AEEqFun'.compMP hχ (f : Z →ₘ[μZ] ℝ)),
    AEEqFun'.ae_compMP hφ (AEEqFun'.coeFn_compMP hχ (f : Z →ₘ[μZ] ℝ)), hinv] with z h1 h2 h3
  rw [h1, Function.comp_apply, h2, Function.comp_apply, h3]

/-! ### Lemma 6.6 for the product with `(0, 1]` -/

section Avg

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

omit [SigmaFinite μ] in
theorem prodI_univ' : (prodI μ) univ = μ univ := by
  rw [← univ_prod_univ, Measure.prod_prod, lebI_univ, mul_one]

/-- **Lemma 6.6** (product case): averaging decreases the norm of `E`. -/
theorem fnorm_symNorm_avg_le (hρ : SymData (μ univ) ρ₀) (g : X × ℝ →ₘ[prodI μ] ℝ) :
    fnorm (symNorm μ ρ₀) (AEEqFun'.avg g) ≤ fnorm (symNorm (prodI μ) ρ₀) g := by
  unfold fnorm symNorm
  refine hρ.sym _ _ fun t ht => ?_
  rw [rearr_μγ_rearr, rearr_μγ_rearr_of (prodI_univ' (μ := μ))]
  exact lintegral_rearr_le_of_tsub (AEEqFun'.avg g).aestronglyMeasurable.eNorm
    g.aestronglyMeasurable.eNorm (AEEqFun'.lintegral_tsub_avg_le g) ht.le

/-- Sections of an element of `E(μ ⊗ λ)` are integrable almost everywhere. -/
theorem ae_integrable_section_E (hρ : SymData ((prodI μ) univ) ρ₀) (g : ESp (prodI μ) hρ) :
    ∀ᵐ x ∂μ, Integrable (fun s => (g : X × ℝ →ₘ[prodI μ] ℝ) (x, s)) lebI := by
  set G : X × ℝ → ℝ≥0∞ := fun p => ‖(g : X × ℝ →ₘ[prodI μ] ℝ) p‖ₑ
  have hG : AEMeasurable G (prodI μ) := (g : X × ℝ →ₘ[prodI μ] ℝ).aestronglyMeasurable.eNorm
  set c₀ := rearr (prodI μ) G 1
  have hfin1 : ∫⁻ r in Ioc 0 1, rearr (prodI μ) G r < ∞ :=
    lintegral_rearr_lt_top hρ g.2 one_pos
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
  rw [hasFiniteIntegral_iff_eNorm]
  have : ∫⁻ s, G (x, s) ∂lebI ≤ (∫⁻ s, (G (x, s) - c₀) ∂lebI) + c₀ := by
    calc ∫⁻ s, G (x, s) ∂lebI ≤ ∫⁻ s, ((G (x, s) - c₀) + c₀) ∂lebI :=
          lintegral_mono fun s => le_tsub_add
      _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, lebI_univ, mul_one]
  exact lt_of_le_of_lt this (ENNReal.add_lt_top.2 ⟨hx, hc₀⟩)

variable (hρ : SymData (μ univ) ρ₀) (hρ' : SymData ((prodI μ) univ) ρ₀)

theorem avg_add_E (g h : ESp (prodI μ) hρ') :
    AEEqFun'.avg ((g : X × ℝ →ₘ[prodI μ] ℝ) + (h : X × ℝ →ₘ[prodI μ] ℝ)) =
      AEEqFun'.avg (g : X × ℝ →ₘ[prodI μ] ℝ) + AEEqFun'.avg (h : X × ℝ →ₘ[prodI μ] ℝ) := by
  rw [AEEqFun.ext_iff]
  filter_upwards [AEEqFun'.coeFn_avg ((g : X × ℝ →ₘ[prodI μ] ℝ) + (h : X × ℝ →ₘ[prodI μ] ℝ)),
    AEEqFun'.coeFn_avg (g : X × ℝ →ₘ[prodI μ] ℝ), AEEqFun'.coeFn_avg (h : X × ℝ →ₘ[prodI μ] ℝ),
    AEEqFun.coeFn_add (AEEqFun'.avg (g : X × ℝ →ₘ[prodI μ] ℝ))
      (AEEqFun'.avg (h : X × ℝ →ₘ[prodI μ] ℝ)),
    ae_integrable_section_E hρ' g, ae_integrable_section_E hρ' h,
    Measure.ae_ae_of_ae_prod (AEEqFun.coeFn_add (g : X × ℝ →ₘ[prodI μ] ℝ)
      (h : X × ℝ →ₘ[prodI μ] ℝ))]
    with x h1 h2 h3 h4 hig hih hadd
  rw [h1, h4, Pi.add_apply, h2, h3, ← integral_add hig hih]
  exact integral_congr_ae (hadd.mono fun s hs => by simpa using hs)

/-- The averaging projection `P : E(μ ⊗ λ) → E(μ)`. -/
noncomputable def ESp.avgLin : ESp (prodI μ) hρ' →ₗ[ℝ] ESp μ hρ where
  toFun g := ⟨AEEqFun'.avg (g : X × ℝ →ₘ[prodI μ] ℝ),
    lt_of_le_of_lt (fnorm_symNorm_avg_le hρ _) g.2⟩
  map_add' g h := Subtype.ext (avg_add_E hρ' g h)
  map_smul' c g := Subtype.ext (AEEqFun'.avg_smul c (g : X × ℝ →ₘ[prodI μ] ℝ))

theorem ESp.norm_avgLin_le (g : ESp (prodI μ) hρ') : ‖ESp.avgLin hρ hρ' g‖ ≤ ‖g‖ := by
  rw [FSp.norm_def, FSp.norm_def]
  exact ENNReal.toReal_mono g.2.ne (fnorm_symNorm_avg_le hρ _)

/-- **Thesis, Proposition 6.7, step 2.** -/
theorem ESp.isGrothendieck_of_prodI (h : IsGrothendieck (ESp (prodI μ) hρ')) :
    IsGrothendieck (ESp μ hρ) := by
  set P := (ESp.avgLin hρ hρ').mkContinuous 1 fun g => by
    rw [one_mul]; exact ESp.norm_avgLin_le hρ hρ' g
  refine h.of_retract P (ESp.compMPL measurePreserving_fst hρ hρ') fun f => ?_
  apply Subtype.ext
  show AEEqFun'.avg (AEEqFun'.compMP measurePreserving_fst (f : X →ₘ[μ] ℝ)) = f
  rw [AEEqFun.ext_iff]
  filter_upwards [AEEqFun'.coeFn_avg (AEEqFun'.compMP measurePreserving_fst (f : X →ₘ[μ] ℝ)),
    Measure.ae_ae_of_ae_prod (AEEqFun'.coeFn_compMP measurePreserving_fst (f : X →ₘ[μ] ℝ))]
    with x h1 h2
  rw [h1, integral_congr_ae (h2.mono fun s hs => by simpa using hs)]
  simp [lebI_univ]

end Avg

/-! ### Standard Borel spaces and the general case -/

/-- **Thesis, Proposition 6.7, steps 1–2**, for a σ-finite measure on a standard Borel space. -/
theorem ESp.isGrothendieck_of_interval {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [SigmaFinite μ] (hρ : SymData (μ univ) ρ₀)
    (h : IsGrothendieck (ESp (μγ (μ univ)) ((μγ_univ (μ univ)).symm ▸ hρ))) :
    IsGrothendieck (ESp μ hρ) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have : Subsingleton (ESp μ hρ) := ⟨fun a b =>
      Subtype.ext (AEEqFun.ext (Eventually.of_forall fun x => isEmptyElim x))⟩
    exact isGrothendieck_of_subsingleton
  have hρ' : SymData ((prodI μ) univ) ρ₀ := (prodI_univ' (μ := μ)).symm ▸ hρ
  obtain ⟨φ, χ, hφ, hχ, hinv, -⟩ := isoTheoremStd (Z := X × ℝ) (prodI μ)
  refine ESp.isGrothendieck_of_prodI hρ hρ' ?_
  have h2 : (μγ ((prodI μ) univ)) = μγ (μ univ) := by rw [prodI_univ' (μ := μ)]
  rw [h2] at hφ hχ
  exact ESp.isGrothendieck_of_iso hφ hχ hinv _ hρ' h

/-- Equal measures give the same space. -/
theorem ESp.isGrothendieck_of_eq {Y : Type*} [MeasurableSpace Y] {μ₁ μ₂ : Measure Y}
    [SFinite μ₁] [SFinite μ₂] (heq : μ₁ = μ₂) (h₁ : SymData (μ₁ univ) ρ₀)
    (h₂ : SymData (μ₂ univ) ρ₀) (h : IsGrothendieck (ESp μ₁ h₁)) : IsGrothendieck (ESp μ₂ h₂) := by
  have hφ : MeasurePreserving (id : Y → Y) μ₂ μ₁ := by rw [heq]; exact MeasurePreserving.id _
  have hχ : MeasurePreserving (id : Y → Y) μ₁ μ₂ := by rw [heq]; exact MeasurePreserving.id _
  exact ESp.isGrothendieck_of_iso hφ hχ (Eventually.of_forall fun _ => rfl) h₁ h₂ h

/-- **Thesis, Proposition 6.7, step 3**: reduction to standard Borel pushforwards (Lemma 1.30). -/
theorem ESp.isGrothendieck_of_standard {X : Type} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] (hρ : SymData (μ univ) ρ₀)
    (hall : ∀ (ν : Measure ((ℕ ⊕ Unit) → ℝ)) [SigmaFinite ν] (hν : SymData (ν univ) ρ₀),
      ν univ = μ univ → IsGrothendieck (ESp ν hν)) : IsGrothendieck (ESp μ hρ) := by
  refine thesis_lemma_1_30_via_gantmacher fun f => ?_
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
  have hν : SymData (ν univ) ρ₀ := hνuniv.symm ▸ hρ
  have hG := hall ν hν hνuniv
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
  have hgmem : ∀ n, g n ∈ FSubmodule (isFunctionNorm_symNorm hν) := fun n => by
    show fnorm (symNorm ν ρ₀) (g n) < ⊤
    rw [← fnorm_symNorm_compMP hHmp, hgf]; exact (f n).2
  set T := ESp.compMPL hHmp hν hρ
  have hisom : Isometry T := AddMonoidHomClass.isometry_of_norm T (ESp.norm_compMPL hHmp hν hρ)
  set F : Submodule ℝ (ESp μ hρ) := LinearMap.range T.toLinearMap
  have hFc : IsClosed (F : Set (ESp μ hρ)) := by
    have : (F : Set (ESp μ hρ)) = range T := by ext; simp [F]
    rw [this]; exact hisom.isClosedEmbedding.isClosed_range
  have : CompleteSpace F := hFc.completeSpace_coe
  have hinj : Function.Injective T.toLinearMap := hisom.injective
  set e := LinearEquiv.ofInjective T.toLinearMap hinj
  have he : ∀ x, ‖e x‖ = ‖x‖ := fun x => by
    rw [show ‖e x‖ = ‖T x‖ from rfl, ESp.norm_compMPL]
  refine ⟨F, hFc, hG.of_equiv (e.toContinuousLinearEquivOfBounds 1 1
    (fun x => by rw [he, one_mul]) (fun y => by
      have := he (e.symm y)
      rw [LinearEquiv.apply_symm_apply] at this
      rw [one_mul, ← this])), fun n => ⟨⟨g n, hgmem n⟩, Subtype.ext (hgf n)⟩⟩

/-- `E(0, γ)` in the sense of Equation (30) is `E(0, γ)` itself: `ρ₀(f*) = ρ₀(f)`. -/
theorem symNorm_μγ (γ : ℝ≥0∞) (hρ : SymData γ ρ₀) (f : ℝ → ℝ≥0∞) :
    symNorm (μγ γ) ρ₀ f = ρ₀ f := by
  refine hρ.sym.isRearrInvariant _ _ fun s => ?_
  have := distrib_μγ_rearr (μ := μγ γ) f s
  rwa [μγ_univ] at this

/-- The isometric identification `E(0, γ) ≅ FSp ρ₀`. -/
theorem ESp.isGrothendieck_μγ (γ : ℝ≥0∞) (hρ : SymData γ ρ₀)
    (h : IsGrothendieck (FSp hρ.fn)) :
    IsGrothendieck (ESp (μγ γ) ((μγ_univ γ).symm ▸ hρ)) := by
  haveI : CompleteSpace (FSp hρ.fn) := FSp.completeSpace _ hρ.fatou
  have hsub : FSubmodule hρ.fn = FSubmodule (isFunctionNorm_symNorm ((μγ_univ γ).symm ▸ hρ)) := by
    ext f
    show fnorm ρ₀ f < ⊤ ↔ fnorm (symNorm (μγ γ) ρ₀) f < ⊤
    unfold fnorm; rw [symNorm_μγ γ hρ]
  set e := LinearEquiv.ofEq _ _ hsub
  have he : ∀ x, ‖e x‖ = ‖x‖ := fun x => by
    rw [FSp.norm_def, FSp.norm_def]
    show (fnorm (symNorm (μγ γ) ρ₀) (x : ℝ →ₘ[μγ γ] ℝ)).toReal = _
    unfold fnorm; rw [symNorm_μγ γ hρ]
  exact h.of_equiv (e.toContinuousLinearEquivOfBounds 1 1 (fun x => by rw [he, one_mul])
    (fun y => by
      have := he (e.symm y)
      rw [LinearEquiv.apply_symm_apply] at this
      rw [one_mul, ← this]))

/-- **Thesis, Proposition 6.7.** If the fully symmetric Banach function space `E(0, γ)` with the
Fatou property is Grothendieck, then so is `E(μ)` for every σ-finite measure space with
`μ(X) = γ`. -/
theorem thesis_prop_6_7 {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (hρ : SymData (μ univ) ρ₀) (h : IsGrothendieck (FSp hρ.fn)) : IsGrothendieck (ESp μ hρ) := by
  have h0 := ESp.isGrothendieck_μγ (μ univ) hρ h
  refine ESp.isGrothendieck_of_standard hρ fun ν _ hν hνμ => ?_
  refine ESp.isGrothendieck_of_interval hν ?_
  exact ESp.isGrothendieck_of_eq (by rw [hνμ]) _ _ h0

end GM
