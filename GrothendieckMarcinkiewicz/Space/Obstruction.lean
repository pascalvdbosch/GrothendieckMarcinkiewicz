import GrothendieckMarcinkiewicz.Space.Necessity
import GrothendieckMarcinkiewicz.Banach.L1

/-!
# The orthogonal projection obstruction (commutative case)

`research/atomic-classification.md`, §"Two estimates", in a σ-finite measure space.

* `sum_le_of_sep`: values in `(0, M]` that are pairwise more than a factor `2` apart sum to at
  most `2M`.
* `marcNorm_sep_le` (**bounded multiplicity**, multiplicity one): for disjoint sets `Aᵢ` of
  finite measure `aᵢ` whose gauge values `ψ(aᵢ)` are pairwise more than a factor `2` apart,
  `‖∑ᵢ ψ(aᵢ)/aᵢ · 1_{Aᵢ}‖_{M_ψ} ≤ 3`. By the truncation formula at level `ψ(t)/t`: only sets with
  `aᵢ < t` exceed the level, and they contribute at most `∑ ψ(aᵢ) ≤ 2ψ(t)`.
* `not_isGrothendieck_of_array` (**the obstruction**): an array `(e_{k,j})_{j ≤ k}` of disjoint
  sets of positive finite measure with `c b_k ≤ ψ(μ e_{k,j}) ≤ b_k`, `b_k = ψ(μ E_k)`,
  `E_k = ⋃_j e_{k,j}`, and `b_k` decreasing or increasing geometrically with ratio `c/4`
  resp. `4/c`, makes `M_ψ(μ)` fail the Grothendieck property. The note complements `ℓ¹`; here
  the same ingredients give directly weak* null functionals that are not weakly null:
  with `L` the ultralimit of `x ↦ b_k⁻¹ ∫_{E_k} x`, `S_j` the support of the column
  `u_j = ∑_{k ≥ j} ψ(μ e_{k,j})/μ(e_{k,j}) 1_{e_{k,j}}`, the functionals
  `f_n(x) = ∑_{j ≥ n} L(1_{S_j} x)/L(u_j)` are weak* null, while the ultralimit `Φ` of the
  bounded sequence `(u_m)` has `Φ(f_n) = 1`.
-/

open MeasureTheory Set Filter Topology Finset
open scoped ENNReal

namespace GM

/-- Values in `(0, M]` that are pairwise more than a factor `2` apart sum to at most `2M`. -/
theorem sum_le_of_sep {ι : Type*} (v : ι → ℝ) :
    ∀ (n : ℕ) (F : Finset ι) (M : ℝ), F.card = n → 0 ≤ M → (∀ i ∈ F, 0 < v i ∧ v i ≤ M) →
      (∀ i ∈ F, ∀ j ∈ F, i ≠ j → 2 * v i < v j ∨ 2 * v j < v i) → ∑ i ∈ F, v i ≤ 2 * M := by
  intro n
  induction n with
  | zero =>
    intro F M hF hM _ _
    rw [Finset.card_eq_zero.1 hF, sum_empty]; linarith
  | succ n ih =>
    intro F M hF hM hv hsep
    classical
    have hne : F.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨i₀, hi₀, hmax⟩ := F.exists_max_image v hne
    have hrest : ∀ j ∈ F.erase i₀, 0 < v j ∧ v j ≤ v i₀ / 2 := by
      intro j hj
      obtain ⟨hji, hjF⟩ := Finset.mem_erase.1 hj
      refine ⟨(hv j hjF).1, ?_⟩
      rcases hsep j hjF i₀ hi₀ hji with h | h
      · linarith
      · have := hmax j hjF; linarith
    have hih := ih (F.erase i₀) (v i₀ / 2) (by rw [Finset.card_erase_of_mem hi₀]; omega)
      (by linarith [(hv i₀ hi₀).1]) hrest
      (fun i hi j hj hij => hsep i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij)
    rw [← Finset.add_sum_erase F v hi₀]
    linarith [(hv i₀ hi₀).2]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {ψ : ℝ → ℝ}

/-- The weighted sum `∑ᵢ ψ(aᵢ)/aᵢ · 1_{Aᵢ}`, `aᵢ = μ(Aᵢ)`. -/
noncomputable def sepSum (μ : Measure X) (ψ : ℝ → ℝ) (A : ℕ → Set X) (x : X) : ℝ≥0∞ :=
  ∑' i, (A i).indicator (fun _ => ENNReal.ofReal (ψ (μ (A i)).toReal / (μ (A i)).toReal)) x

theorem measurable_sepSum {A : ℕ → Set X} (hA : ∀ i, MeasurableSet (A i)) :
    Measurable (sepSum μ ψ A) :=
  Measurable.tsum fun i => measurable_const.indicator (hA i)

/-- On a disjoint family, a function given by a sum of indicators is the single term. -/
theorem tsum_indicator_eq {A : ℕ → Set X} (hdis : Pairwise (Function.onFun Disjoint A)) (w : ℕ → ℝ≥0∞)
    {x : X} {i : ℕ} (hx : x ∈ A i) : ∑' k, (A k).indicator (fun _ => w k) x = w i := by
  rw [tsum_eq_single i fun k hk => indicator_of_notMem (fun hxk =>
    (hdis hk).ne_of_mem hxk hx rfl) _, indicator_of_mem hx]

theorem tsum_indicator_eq_zero {A : ℕ → Set X} (w : ℕ → ℝ≥0∞) {x : X}
    (hx : ∀ i, x ∉ A i) : ∑' k, (A k).indicator (fun _ => w k) x = 0 := by
  simp [indicator_of_notMem (hx _)]

/-- **Bounded multiplicity, multiplicity one.** -/
theorem marcNorm_sepSum_le (hψ : IsGauge ψ) {A : ℕ → Set X} (hA : ∀ i, MeasurableSet (A i))
    (hdis : Pairwise (Function.onFun Disjoint A)) (hfin : ∀ i, μ (A i) ≠ ∞)
    (hsep : ∀ i j, i ≠ j → 0 < (μ (A i)).toReal → 0 < (μ (A j)).toReal →
      2 * ψ (μ (A i)).toReal < ψ (μ (A j)).toReal ∨ 2 * ψ (μ (A j)).toReal < ψ (μ (A i)).toReal) :
    marcNorm μ ψ (sepSum μ ψ A) ≤ 3 := by
  set a : ℕ → ℝ := fun i => (μ (A i)).toReal
  set w : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal (ψ (a i) / a i)
  refine iSup₂_le fun t ht => ?_
  have hψt := hψ.pos ht
  set c : ℝ≥0∞ := ENNReal.ofReal (ψ t / t)
  -- the truncation formula at level `c`
  have hint : ∫⁻ s in Ioc 0 t, rearr μ (sepSum μ ψ A) s ≤ ENNReal.ofReal (3 * ψ t) := by
    rw [lintegral_Ioc_rearr_eq_iInf (measurable_sepSum hA) ht.le]
    refine (iInf_le _ c).trans ?_
    have htc : ENNReal.ofReal t * c = ENNReal.ofReal (ψ t) := by
      rw [← ENNReal.ofReal_mul ht.le, mul_div_cancel₀ _ ht.ne']
    rw [htc]
    -- `∫ (f - c)⁺ = ∑ (wᵢ - c) μ(Aᵢ)`
    have hpt : ∀ x, sepSum μ ψ A x - c = ∑' i, (A i).indicator (fun _ => w i - c) x := by
      intro x
      by_cases hx : ∃ i, x ∈ A i
      · obtain ⟨i, hi⟩ := hx
        rw [sepSum, tsum_indicator_eq hdis w hi, tsum_indicator_eq hdis (fun i => w i - c) hi]
      · push Not at hx
        rw [sepSum, tsum_indicator_eq_zero w hx, tsum_indicator_eq_zero _ hx, zero_tsub]
    have hlint : ∫⁻ x, (sepSum μ ψ A x - c) ∂μ = ∑' i, (w i - c) * μ (A i) := by
      simp_rw [hpt]
      rw [lintegral_tsum fun i => (measurable_const.indicator (hA i)).aemeasurable]
      exact tsum_congr fun i => lintegral_indicator_const (hA i) _
    rw [hlint]
    -- each term is `0` or at most `ψ(aᵢ)` with `aᵢ < t`
    have hterm : ∀ i, (w i - c) * μ (A i) ≤
        if 0 < a i ∧ a i < t then ENNReal.ofReal (ψ (a i)) else 0 := by
      intro i
      by_cases hwc : w i ≤ c
      · rw [tsub_eq_zero_of_le hwc, zero_mul]; exact bot_le
      push Not at hwc
      have hlt : ψ t / t < ψ (a i) / a i := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (div_nonneg hψt.le ht.le)).1 hwc
      have hai : 0 < a i := by
        by_contra h; push Not at h
        have : ψ (a i) / a i ≤ 0 := by
          rcases h.eq_or_lt with h | h
          · rw [h, div_zero]
          · exact absurd ENNReal.toReal_nonneg (not_le.2 h)
        linarith [div_nonneg hψt.le ht.le]
      have hat : a i < t := by
        by_contra h; push Not at h
        exact absurd (hψ.div_anti ht h) (not_le.2 hlt)
      rw [if_pos ⟨hai, hat⟩]
      calc (w i - c) * μ (A i) ≤ w i * μ (A i) := by gcongr; exact tsub_le_self
        _ = ENNReal.ofReal (ψ (a i) / a i) * ENNReal.ofReal (a i) := by
            rw [ENNReal.ofReal_toReal (hfin i)]
        _ = ENNReal.ofReal (ψ (a i)) := by
            rw [← ENNReal.ofReal_mul (div_nonneg (hψ.pos hai).le hai.le), div_mul_cancel₀ _ hai.ne']
    have hsum : ∑' i, (w i - c) * μ (A i) ≤ ENNReal.ofReal (2 * ψ t) := by
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun F => ?_
      classical
      calc ∑ i ∈ F, (w i - c) * μ (A i)
          ≤ ∑ i ∈ F, (if 0 < a i ∧ a i < t then ENNReal.ofReal (ψ (a i)) else 0) :=
            sum_le_sum fun i _ => hterm i
        _ = ∑ i ∈ F.filter (fun i => 0 < a i ∧ a i < t), ENNReal.ofReal (ψ (a i)) :=
            (sum_filter _ _).symm
        _ = ENNReal.ofReal (∑ i ∈ F.filter (fun i => 0 < a i ∧ a i < t), ψ (a i)) :=
            (ENNReal.ofReal_sum_of_nonneg fun i hi => (hψ.pos (Finset.mem_filter.1 hi).2.1).le).symm
        _ ≤ ENNReal.ofReal (2 * ψ t) := by
            refine ENNReal.ofReal_le_ofReal (sum_le_of_sep (fun i => ψ (a i)) _ _ _ rfl hψt.le
              (fun i hi => ?_) (fun i hi j hj hij => ?_))
            · have h := (Finset.mem_filter.1 hi).2
              exact ⟨hψ.pos h.1, hψ.mono h.1 h.2.le⟩
            · exact hsep i j hij (Finset.mem_filter.1 hi).2.1 (Finset.mem_filter.1 hj).2.1
    calc ∑' i, (w i - c) * μ (A i) + ENNReal.ofReal (ψ t)
        ≤ ENNReal.ofReal (2 * ψ t) + ENNReal.ofReal (ψ t) := add_le_add hsum le_rfl
      _ = ENNReal.ofReal (3 * ψ t) := by
          rw [← ENNReal.ofReal_add (by linarith) hψt.le]; ring_nf
  calc (ENNReal.ofReal (ψ t))⁻¹ * ∫⁻ s in Ioc 0 t, rearr μ (sepSum μ ψ A) s
      ≤ (ENNReal.ofReal (ψ t))⁻¹ * ENNReal.ofReal (3 * ψ t) := by gcongr
    _ = 3 := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_comm (3 : ℝ≥0∞),
          ← mul_assoc, ENNReal.inv_mul_cancel (by simpa using hψt) ENNReal.ofReal_ne_top, one_mul]

/-! ### Tools on `M_ψ(μ)` -/

theorem sepSum_ne_top {A : ℕ → Set X} (hdis : Pairwise (Function.onFun Disjoint A)) (x : X) :
    sepSum μ ψ A x ≠ ∞ := by
  by_cases hx : ∃ i, x ∈ A i
  · obtain ⟨i, hi⟩ := hx; rw [sepSum, tsum_indicator_eq hdis _ hi]; exact ENNReal.ofReal_ne_top
  · push Not at hx; rw [sepSum, tsum_indicator_eq_zero _ hx]; exact ENNReal.zero_ne_top

/-- An element of `M_ψ(μ)` from a finite measurable `ℝ≥0∞`-valued function of finite norm. -/
noncomputable def MSp.ofENNReal (g : X → ℝ≥0∞) (hg : Measurable g) (hfin : ∀ x, g x ≠ ∞)
    (hn : marcNorm μ ψ g < ∞) : MSp μ ψ :=
  ⟨AEEqFun.mk (fun x => (g x).toReal) (hg.ennreal_toReal.aestronglyMeasurable), by
    show mnorm μ ψ _ < ⊤
    unfold mnorm
    rw [marcNorm_congr_ae (g := g)]
    · exact hn
    · filter_upwards [AEEqFun.coeFn_mk (fun x => (g x).toReal)
        hg.ennreal_toReal.aestronglyMeasurable] with x hx
      rw [hx, Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin x)]⟩

theorem MSp.coeFn_ofENNReal (g : X → ℝ≥0∞) (hg : Measurable g) (hfin) (hn) :
    ((MSp.ofENNReal (μ := μ) (ψ := ψ) g hg hfin hn : MSp μ ψ) : X →ₘ[μ] ℝ) =ᵐ[μ]
      fun x => (g x).toReal :=
  AEEqFun.coeFn_mk _ _

theorem MSp.norm_ofENNReal_le (g : X → ℝ≥0∞) (hg : Measurable g) (hfin) (hn) :
    ‖(MSp.ofENNReal (μ := μ) (ψ := ψ) g hg hfin hn : MSp μ ψ)‖ ≤ (marcNorm μ ψ g).toReal := by
  rw [MSp.norm_def]
  refine ENNReal.toReal_mono hn.ne (le_of_eq ?_)
  unfold mnorm
  refine marcNorm_congr_ae ?_
  filter_upwards [MSp.coeFn_ofENNReal (μ := μ) (ψ := ψ) g hg hfin hn] with x hx
  rw [hx, Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin x)]

theorem mem_of_ae_abs_le {f : X →ₘ[μ] ℝ} (g : MSp μ ψ)
    (h : ∀ᵐ x ∂μ, |f x| ≤ |(g : X →ₘ[μ] ℝ) x|) : f ∈ MSubmodule μ ψ :=
  lt_of_le_of_lt (mnorm_le_of_ae h) g.2

/-- Multiplication by the indicator of a measurable set. -/
noncomputable def MSp.indL (S : Set X) (hS : MeasurableSet S) : MSp μ ψ →L[ℝ] MSp μ ψ :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨AEEqFun.mk (S.indicator (f : X →ₘ[μ] ℝ))
          ((f : X →ₘ[μ] ℝ).aestronglyMeasurable.indicator hS),
        mem_of_ae_abs_le f ((AEEqFun.coeFn_mk _ _).mono fun x hx => by
          rw [hx]; by_cases h : x ∈ S <;> simp [h])⟩
      map_add' := fun f g => by
        apply Subtype.ext
        simp only [Submodule.coe_add]
        refine AEEqFun.ext ?_
        filter_upwards [AEEqFun.coeFn_mk (S.indicator ((f + g : MSp μ ψ) : X →ₘ[μ] ℝ))
          (((f + g : MSp μ ψ) : X →ₘ[μ] ℝ).aestronglyMeasurable.indicator hS),
          AEEqFun.coeFn_add (AEEqFun.mk (S.indicator (f : X →ₘ[μ] ℝ))
            ((f : X →ₘ[μ] ℝ).aestronglyMeasurable.indicator hS))
            (AEEqFun.mk (S.indicator (g : X →ₘ[μ] ℝ))
            ((g : X →ₘ[μ] ℝ).aestronglyMeasurable.indicator hS)),
          AEEqFun.coeFn_mk (S.indicator (f : X →ₘ[μ] ℝ))
            ((f : X →ₘ[μ] ℝ).aestronglyMeasurable.indicator hS),
          AEEqFun.coeFn_mk (S.indicator (g : X →ₘ[μ] ℝ))
            ((g : X →ₘ[μ] ℝ).aestronglyMeasurable.indicator hS),
          AEEqFun.coeFn_add (f : X →ₘ[μ] ℝ) (g : X →ₘ[μ] ℝ)] with x h1 h2 h3 h4 h5
        simp only [Submodule.coe_add] at h1
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hx : x ∈ S <;> simp [hx, h5]
      map_smul' := fun r f => by
        apply Subtype.ext
        simp only [Submodule.coe_smul, RingHom.id_apply]
        refine AEEqFun.ext ?_
        filter_upwards [AEEqFun.coeFn_mk (S.indicator ((r • f : MSp μ ψ) : X →ₘ[μ] ℝ))
          (((r • f : MSp μ ψ) : X →ₘ[μ] ℝ).aestronglyMeasurable.indicator hS),
          AEEqFun.coeFn_smul r (AEEqFun.mk (S.indicator (f : X →ₘ[μ] ℝ))
            ((f : X →ₘ[μ] ℝ).aestronglyMeasurable.indicator hS)),
          AEEqFun.coeFn_mk (S.indicator (f : X →ₘ[μ] ℝ))
            ((f : X →ₘ[μ] ℝ).aestronglyMeasurable.indicator hS),
          AEEqFun.coeFn_smul r (f : X →ₘ[μ] ℝ)] with x h1 h2 h3 h4
        simp only [Submodule.coe_smul] at h1
        rw [h1, h2, Pi.smul_apply, h3]
        by_cases hx : x ∈ S <;> simp [hx, h4] } 1 fun f => by
    rw [one_mul, MSp.norm_def, MSp.norm_def]
    refine ENNReal.toReal_mono f.2.ne (mnorm_le_of_ae ?_)
    filter_upwards [AEEqFun.coeFn_mk (S.indicator (f : X →ₘ[μ] ℝ))
      ((f : X →ₘ[μ] ℝ).aestronglyMeasurable.indicator hS)] with x hx
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [hx]; by_cases h : x ∈ S <;> simp [h]

theorem MSp.coeFn_indL (S : Set X) (hS : MeasurableSet S) (f : MSp μ ψ) :
    ((MSp.indL S hS f : MSp μ ψ) : X →ₘ[μ] ℝ) =ᵐ[μ] S.indicator (f : X →ₘ[μ] ℝ) :=
  AEEqFun.coeFn_mk _ _

omit [SFinite μ] in
theorem enorm_aemeasurable (f : X →ₘ[μ] ℝ) : AEMeasurable (fun x => ‖f x‖ₑ) μ :=
  f.aestronglyMeasurable.enorm

/-- `∫_S |f| ≤ ψ(μ S) ‖f‖`. -/
theorem setLIntegral_enorm_le (hψ : IsGauge ψ) {S : Set X} (hS : μ S ≠ ∞)
    (hS0 : 0 < (μ S).toReal) (f : X →ₘ[μ] ℝ) :
    ∫⁻ x in S, ‖f x‖ₑ ∂μ ≤ ENNReal.ofReal (ψ (μ S).toReal) * mnorm μ ψ f := by
  set g := fun x => ‖f x‖ₑ
  have hg : AEMeasurable g μ := enorm_aemeasurable f
  calc ∫⁻ x in S, g x ∂μ = ∫⁻ x in S, hg.mk g x ∂μ :=
        lintegral_congr_ae (ae_restrict_of_ae hg.ae_eq_mk)
    _ ≤ ∫⁻ r in Ioc 0 (μ S).toReal, rearr μ (hg.mk g) r :=
        setLIntegral_le_lintegral_rearr hg.measurable_mk hS.lt_top
    _ = ∫⁻ r in Ioc 0 (μ S).toReal, rearr μ g r := by rw [rearr_congr_ae hg.ae_eq_mk]
    _ ≤ _ := by
        have h := le_marcNorm (μ := μ) (ψ := ψ) g hS0
        rwa [ENNReal.inv_mul_le_iff (by simpa using hψ.pos hS0) ENNReal.ofReal_ne_top] at h

/-- The weak* limit along a free ultrafilter of a pointwise bounded sequence of functionals. -/
theorem exists_weakStar_ultralimit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ℓ : ℕ → StrongDual ℝ F) {C : ℝ} (hb : ∀ k x, |ℓ k x| ≤ C * ‖x‖) :
    ∃ L : StrongDual ℝ F, ∀ x, Tendsto (fun k => ℓ k x) (hyperfilter ℕ : Filter ℕ) (𝓝 (L x)) := by
  set U := hyperfilter ℕ
  have hlim : ∀ x : F, ∃ l, Tendsto (fun k => ℓ k x) (U : Filter ℕ) (𝓝 l) := by
    intro x
    obtain ⟨l, -, hl⟩ := (isCompact_Icc (a := -(C * ‖x‖)) (b := C * ‖x‖)).ultrafilter_le_nhds
      (U.map fun k => ℓ k x) (by
        rw [Ultrafilter.coe_map, le_principal_iff]
        exact Filter.mem_map.2 (Filter.univ_mem' fun k => abs_le.1 (hb k x)))
    exact ⟨l, by rwa [Ultrafilter.coe_map] at hl⟩
  choose Λ hΛ using hlim
  have hadd : ∀ x y, Λ (x + y) = Λ x + Λ y := fun x y =>
    tendsto_nhds_unique (hΛ (x + y)) (by simpa using (hΛ x).add (hΛ y))
  have hsmul : ∀ (r : ℝ) x, Λ (r • x) = r • Λ x := fun r x =>
    tendsto_nhds_unique (hΛ (r • x)) (by simpa using (hΛ x).const_mul r)
  have hbd : ∀ x, |Λ x| ≤ C * ‖x‖ := fun x => le_of_tendsto' (hΛ x).abs fun k => hb k x
  exact ⟨LinearMap.mkContinuous { toFun := Λ, map_add' := hadd, map_smul' := hsmul } C
    fun x => by rw [Real.norm_eq_abs]; exact hbd x, hΛ⟩

theorem MSp.abs_setIntegralL_le (S : Set X) (C : ℝ) (hC : 0 ≤ C) (hbound) (f : MSp μ ψ) :
    |MSp.setIntegralL (μ := μ) (ψ := ψ) S C hC hbound f| ≤ C * ‖f‖ := by
  have h : ‖MSp.setIntegralL (μ := μ) (ψ := ψ) S C hC hbound‖ ≤ C := by
    unfold MSp.setIntegralL; apply LinearMap.mkContinuous_norm_le _ hC
  rw [← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ f).trans (mul_le_mul_of_nonneg_right h (norm_nonneg f))

theorem MSp.indL_union {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) (f : MSp μ ψ) :
    MSp.indL (A ∪ B) (hA.union hB) f = MSp.indL A hA f + MSp.indL B hB f := by
  apply Subtype.ext
  simp only [Submodule.coe_add]
  refine AEEqFun.ext ?_
  filter_upwards [MSp.coeFn_indL (A ∪ B) (hA.union hB) f,
    AEEqFun.coeFn_add ((MSp.indL A hA f : MSp μ ψ) : X →ₘ[μ] ℝ)
      ((MSp.indL B hB f : MSp μ ψ) : X →ₘ[μ] ℝ),
    MSp.coeFn_indL A hA f, MSp.coeFn_indL B hB f] with x h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4, indicator_union_of_disjoint hAB]

/-! ### The array -/

/-- The union `E_k` of row `k`. -/
def rowSet (e : ℕ → ℕ → Set X) (k : ℕ) : Set X := ⋃ j ∈ Finset.range (k + 1), e k j

/-- `b_k = ψ(μ E_k)`. -/
noncomputable def rowB (μ : Measure X) (ψ : ℝ → ℝ) (e : ℕ → ℕ → Set X) (k : ℕ) : ℝ :=
  ψ (μ (rowSet e k)).toReal

/-- Column `j`, as a family indexed by the row. -/
def colFam (e : ℕ → ℕ → Set X) (j k : ℕ) : Set X := if j ≤ k then e k j else ∅

/-- The support `S_j` of column `j`. -/
def colSet (e : ℕ → ℕ → Set X) (j : ℕ) : Set X := ⋃ k, colFam e j k

section Array

variable (hψ : IsGauge ψ) {e : ℕ → ℕ → Set X} (hem : ∀ k j, MeasurableSet (e k j))
  (hpos : ∀ k j, j ≤ k → 0 < μ (e k j)) (hfin : ∀ k j, j ≤ k → μ (e k j) ≠ ∞)
  (hdis : ∀ k j k' j', j ≤ k → j' ≤ k' → (k, j) ≠ (k', j') → Disjoint (e k j) (e k' j'))
  {c : ℝ} (hc : 0 < c) (hcb : ∀ k j, j ≤ k → c * rowB μ ψ e k ≤ ψ (μ (e k j)).toReal)
  (hgeo : (∀ k, rowB μ ψ e (k + 1) ≤ c / 4 * rowB μ ψ e k) ∨
    (∀ k, 4 / c * rowB μ ψ e k ≤ rowB μ ψ e (k + 1)))

include hem in
omit [SFinite μ] in
theorem measurableSet_rowSet (k : ℕ) : MeasurableSet (rowSet e k) :=
  Finset.measurableSet_biUnion _ fun j _ => hem k j

include hfin in
omit [SFinite μ] in
theorem rowSet_ne_top (k : ℕ) : μ (rowSet e k) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (measure_biUnion_finset_le _ _)
  exact ENNReal.sum_ne_top.2 fun j hj => hfin k j (by have := Finset.mem_range.1 hj; omega)

omit [SFinite μ] in
theorem subset_rowSet {k j : ℕ} (hj : j ≤ k) : e k j ⊆ rowSet e k :=
  subset_biUnion_of_mem (u := fun j => e k j) (Finset.mem_range.2 (by omega))

include hfin in
omit [SFinite μ] in
theorem toReal_le_rowSet {k j : ℕ} (hj : j ≤ k) : (μ (e k j)).toReal ≤ (μ (rowSet e k)).toReal :=
  ENNReal.toReal_mono (rowSet_ne_top hfin k) (measure_mono (subset_rowSet hj))

include hpos hfin in
omit [SFinite μ] in
theorem toReal_pos {k j : ℕ} (hj : j ≤ k) : 0 < (μ (e k j)).toReal :=
  ENNReal.toReal_pos (hpos k j hj).ne' (hfin k j hj)

include hψ hpos hfin in
omit [SFinite μ] in
theorem rowB_pos (k : ℕ) : 0 < rowB μ ψ e k :=
  hψ.pos ((toReal_pos hpos hfin (Nat.zero_le k)).trans_le (toReal_le_rowSet hfin (Nat.zero_le k)))

include hψ hpos hfin in
omit [SFinite μ] in
theorem psi_le_rowB {k j : ℕ} (hj : j ≤ k) : ψ (μ (e k j)).toReal ≤ rowB μ ψ e k :=
  hψ.mono (toReal_pos hpos hfin hj) (toReal_le_rowSet hfin hj)

include hψ hpos hfin hcb in
omit [SFinite μ] in
theorem c_le_one : c ≤ 1 := by
  have h1 := hcb 0 0 le_rfl
  have h2 := psi_le_rowB hψ hpos hfin (le_refl 0)
  have hb := rowB_pos hψ hpos hfin 0
  by_contra h; push Not at h
  nlinarith

include hem in
omit [SFinite μ] in
theorem measurableSet_colFam (j k : ℕ) : MeasurableSet (colFam e j k) := by
  unfold colFam; split_ifs
  · exact hem k j
  · exact MeasurableSet.empty

include hdis in
omit [SFinite μ] in
theorem colFam_disjoint (j : ℕ) : Pairwise (Function.onFun Disjoint (colFam e j)) := by
  intro k k' hkk'
  unfold Function.onFun colFam
  split_ifs with h1 h2 h2
  · exact hdis k j k' j h1 h2 (by simp [hkk'])
  · exact disjoint_empty _
  · exact empty_disjoint _
  · exact disjoint_empty _

include hfin in
omit [SFinite μ] in
theorem colFam_ne_top (j k : ℕ) : μ (colFam e j k) ≠ ∞ := by
  unfold colFam; split_ifs with h
  · exact hfin k j h
  · simp

include hem in
omit [SFinite μ] in
theorem measurableSet_colSet (j : ℕ) : MeasurableSet (colSet e j) :=
  MeasurableSet.iUnion fun k => measurableSet_colFam hem j k

include hdis in
omit [SFinite μ] in
theorem colSet_disjoint {j m : ℕ} (hjm : j ≠ m) : Disjoint (colSet e j) (colSet e m) := by
  unfold colSet
  refine disjoint_iUnion_left.2 fun k => disjoint_iUnion_right.2 fun k' => ?_
  unfold colFam
  split_ifs with h1 h2 h2
  · exact hdis k j k' m h1 h2 (by simp [hjm])
  · exact disjoint_empty _
  · exact empty_disjoint _
  · exact disjoint_empty _

include hψ hpos hfin hc hcb hgeo in
omit [SFinite μ] in
/-- The gauge values along a column are separated by more than a factor `2`. -/
theorem colFam_sep (j : ℕ) : ∀ k k', k ≠ k' → 0 < (μ (colFam e j k)).toReal →
    0 < (μ (colFam e j k')).toReal →
      2 * ψ (μ (colFam e j k)).toReal < ψ (μ (colFam e j k')).toReal ∨
      2 * ψ (μ (colFam e j k')).toReal < ψ (μ (colFam e j k)).toReal := by
  have hc1 := c_le_one hψ hpos hfin hcb
  have hb := rowB_pos hψ hpos hfin (e := e)
  have key : ∀ k k', j ≤ k → k < k' →
      2 * ψ (μ (e k' j)).toReal < ψ (μ (e k j)).toReal ∨
      2 * ψ (μ (e k j)).toReal < ψ (μ (e k' j)).toReal := by
    intro k k' hjk hkk'
    have hv := hcb k j hjk
    have hv' := hcb k' j (hjk.trans hkk'.le)
    have hu := psi_le_rowB hψ hpos hfin hjk
    have hu' := psi_le_rowB hψ hpos hfin (hjk.trans hkk'.le)
    rcases hgeo with hdec | hinc
    · left
      have hanti : Antitone (rowB μ ψ e) := antitone_nat_of_succ_le fun n => by
        have := hdec n; have := hb n
        nlinarith
      obtain ⟨k₁, rfl⟩ : ∃ k₁, k' = k₁ + 1 := ⟨k' - 1, by omega⟩
      have h1 : rowB μ ψ e (k₁ + 1) ≤ c / 4 * rowB μ ψ e k :=
        (hdec k₁).trans (mul_le_mul_of_nonneg_left (hanti (by omega)) (by positivity))
      nlinarith [hb k]
    · right
      have hmono : Monotone (rowB μ ψ e) := monotone_nat_of_le_succ fun n => by
        have := hinc n; have := hb n
        have : 1 ≤ 4 / c := by rw [le_div_iff₀ hc]; linarith
        nlinarith
      obtain ⟨k₁, rfl⟩ : ∃ k₁, k' = k₁ + 1 := ⟨k' - 1, by omega⟩
      have h1 : 4 / c * rowB μ ψ e k ≤ rowB μ ψ e (k₁ + 1) :=
        (mul_le_mul_of_nonneg_left (hmono (by omega)) (by positivity)).trans (hinc k₁)
      have h2 : c * (4 / c * rowB μ ψ e k) = 4 * rowB μ ψ e k := by field_simp
      nlinarith [hb k]
  intro k k' hkk' h1 h2
  have hjk : j ≤ k := by
    by_contra h; unfold colFam at h1; rw [if_neg h] at h1; simp at h1
  have hjk' : j ≤ k' := by
    by_contra h; unfold colFam at h2; rw [if_neg h] at h2; simp at h2
  unfold colFam; rw [if_pos hjk, if_pos hjk']
  rcases Nat.lt_or_gt_of_ne hkk' with h | h
  · rcases key k k' hjk h with h' | h'
    · exact Or.inr h'
    · exact Or.inl h'
  · exact key k' k hjk' h

omit [SFinite μ] in
theorem colFam_of_mem {j k : ℕ} (hjk : j ≤ k) : colFam e j k = e k j := by
  unfold colFam; rw [if_pos hjk]

include hψ hpos hfin hdis in
omit [SFinite μ] in
theorem sepSum_val {j k : ℕ} {x : X} (hjk : j ≤ k) (hx : x ∈ e k j) :
    (sepSum μ ψ (colFam e j) x).toReal = ψ (μ (e k j)).toReal / (μ (e k j)).toReal := by
  rw [sepSum, tsum_indicator_eq (colFam_disjoint hdis j) _ (i := k) (by rwa [colFam_of_mem hjk]),
    colFam_of_mem hjk, ENNReal.toReal_ofReal]
  exact div_nonneg (hψ.pos (toReal_pos hpos hfin hjk)).le ENNReal.toReal_nonneg

omit [SFinite μ] in
theorem sepSum_out {j : ℕ} {x : X} (hx : x ∉ colSet e j) : sepSum μ ψ (colFam e j) x = 0 :=
  tsum_indicator_eq_zero _ fun k hk => hx (mem_iUnion.2 ⟨k, hk⟩)

theorem MSp.coeFn_sum {ι : Type*} (s : Finset ι) (g : ι → MSp μ ψ) :
    ((∑ i ∈ s, g i : MSp μ ψ) : X →ₘ[μ] ℝ) =ᵐ[μ] fun x => ∑ i ∈ s, (g i : X →ₘ[μ] ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, ZeroMemClass.coe_zero]
    exact AEEqFun.coeFn_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Submodule.coe_add]
    filter_upwards [AEEqFun.coeFn_add ((g a : MSp μ ψ) : X →ₘ[μ] ℝ)
      ((∑ i ∈ s, g i : MSp μ ψ) : X →ₘ[μ] ℝ), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2]

include hψ hem hpos hfin hdis hc hcb hgeo in
/-- **The orthogonal projection obstruction** (`atomic-classification.md`, commutative case):
such an array makes `M_ψ(μ)` fail the Grothendieck property. -/
theorem not_isGrothendieck_of_array : ¬ IsGrothendieck (MSp μ ψ) := by
  intro hG
  have hb := rowB_pos hψ hpos hfin (e := e)
  -- the columns `u j`
  have hnorm : ∀ j, marcNorm μ ψ (sepSum μ ψ (colFam e j)) ≤ 3 := fun j =>
    marcNorm_sepSum_le hψ (measurableSet_colFam hem j) (colFam_disjoint hdis j)
      (colFam_ne_top hfin j) (colFam_sep hψ hpos hfin hc hcb hgeo j)
  let u : ℕ → MSp μ ψ := fun j => MSp.ofENNReal (sepSum μ ψ (colFam e j))
    (measurable_sepSum (measurableSet_colFam hem j)) (sepSum_ne_top (colFam_disjoint hdis j))
    ((hnorm j).trans_lt (by norm_num))
  have hu_norm : ∀ j, ‖u j‖ ≤ 3 := fun j =>
    (MSp.norm_ofENNReal_le _ _ _ _).trans (ENNReal.toReal_le_of_le_ofReal (by norm_num)
      (by simpa using hnorm j))
  have hu_ae : ∀ j, (u j : X →ₘ[μ] ℝ) =ᵐ[μ] fun x => (sepSum μ ψ (colFam e j) x).toReal :=
    fun j => MSp.coeFn_ofENNReal _ _ _ _
  -- the functionals `ℓ k`
  have hrow0 : ∀ k, 0 < (μ (rowSet e k)).toReal := fun k =>
    (toReal_pos hpos hfin (Nat.zero_le k)).trans_le (toReal_le_rowSet hfin (Nat.zero_le k))
  have hbound : ∀ k (f : MSp μ ψ), ∫⁻ x in rowSet e k, ‖(f : X →ₘ[μ] ℝ) x‖ₑ ∂μ ≤
      ENNReal.ofReal (rowB μ ψ e k) * mnorm μ ψ (f : X →ₘ[μ] ℝ) := fun k f =>
    setLIntegral_enorm_le hψ (rowSet_ne_top hfin k) (hrow0 k) f
  let ℓ : ℕ → StrongDual ℝ (MSp μ ψ) := fun k =>
    (rowB μ ψ e k)⁻¹ • MSp.setIntegralL (rowSet e k) (rowB μ ψ e k) (hb k).le (hbound k)
  have hℓ : ∀ k f, ℓ k f = (rowB μ ψ e k)⁻¹ * ∫ x in rowSet e k, (f : X →ₘ[μ] ℝ) x ∂μ :=
    fun _ _ => rfl
  have hℓb : ∀ k x, |ℓ k x| ≤ 1 * ‖x‖ := by
    intro k x
    have h := MSp.abs_setIntegralL_le (μ := μ) (ψ := ψ) (rowSet e k) (rowB μ ψ e k) (hb k).le
      (hbound k) x
    rw [MSp.setIntegralL_apply] at h
    rw [hℓ, abs_mul, abs_inv, abs_of_pos (hb k), inv_mul_le_iff₀ (hb k)]
    linarith
  obtain ⟨L, hL⟩ := exists_weakStar_ultralimit ℓ hℓb
  have hLb : ∀ x, |L x| ≤ ‖x‖ := fun x =>
    le_of_tendsto' (hL x).abs fun k => by simpa using hℓb k x
  have hLpos : ∀ y : MSp μ ψ, (∀ᵐ x ∂μ, 0 ≤ (y : X →ₘ[μ] ℝ) x) → 0 ≤ L y := by
    intro y hy
    refine ge_of_tendsto (hL y) (Eventually.of_forall fun k => ?_)
    rw [hℓ]
    exact mul_nonneg (inv_nonneg.2 (hb k).le) (integral_nonneg_of_ae (ae_restrict_of_ae hy))
  -- `L(u j) ≥ c`
  have hℓu : ∀ j k, j ≤ k → ℓ k (u j) = ψ (μ (e k j)).toReal / rowB μ ψ e k := by
    intro j k hjk
    have hpt : ∀ x ∈ rowSet e k, (sepSum μ ψ (colFam e j) x).toReal =
        (e k j).indicator (fun _ => ψ (μ (e k j)).toReal / (μ (e k j)).toReal) x := by
      intro x hx
      by_cases hxe : x ∈ e k j
      · rw [indicator_of_mem hxe, sepSum_val hψ hpos hfin hdis hjk hxe]
      · rw [indicator_of_notMem hxe, sepSum_out, ENNReal.toReal_zero]
        intro hxS
        obtain ⟨j', hj', hxj'⟩ := mem_iUnion₂.1 hx
        obtain ⟨k', hxk'⟩ := mem_iUnion.1 hxS
        unfold colFam at hxk'
        split_ifs at hxk' with hjk'
        · by_cases heq : (k', j) = (k, j')
          · simp only [Prod.mk.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            exact hxe hxk'
          · exact (hdis k' j k j' hjk' (by have := Finset.mem_range.1 hj'; omega) heq).ne_of_mem
              hxk' hxj' rfl
        · exact hxk'
    have hint : ∫ x in rowSet e k, (u j : X →ₘ[μ] ℝ) x ∂μ = ψ (μ (e k j)).toReal := by
      rw [integral_congr_ae (ae_restrict_of_ae (hu_ae j)),
        setIntegral_congr_fun (measurableSet_rowSet hem k) hpt,
        integral_indicator_const _ (hem k j), Measure.real,
        Measure.restrict_apply (hem k j), Set.inter_eq_left.2 (subset_rowSet hjk), smul_eq_mul]
      field_simp [(toReal_pos hpos hfin hjk).ne']
    rw [hℓ, hint, inv_mul_eq_div]
  have hLu : ∀ j, c ≤ L (u j) := fun j => by
    refine ge_of_tendsto (hL (u j)) ?_
    filter_upwards [hyperfilter_le_cofinite (Nat.cofinite_eq_atTop ▸ eventually_ge_atTop j)]
      with k hk
    rw [hℓu j k hk, le_div_iff₀ (hb k)]
    exact hcb k j hk
  have hLu0 : ∀ j, 0 < L (u j) := fun j => hc.trans_le (hLu j)
  -- the projections `P j`
  let P : ℕ → MSp μ ψ →L[ℝ] MSp μ ψ := fun j => MSp.indL (colSet e j) (measurableSet_colSet hem j)
  have hPu : ∀ j m, P j (u m) = if m = j then u m else 0 := by
    intro j m
    apply Subtype.ext
    refine AEEqFun.ext ?_
    split_ifs with hmj
    · subst hmj
      filter_upwards [MSp.coeFn_indL (colSet e m) (measurableSet_colSet hem m) (u m), hu_ae m]
        with x h1 h2
      rw [h1]
      by_cases hx : x ∈ colSet e m
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, h2, sepSum_out hx, ENNReal.toReal_zero]
    · filter_upwards [MSp.coeFn_indL (colSet e j) (measurableSet_colSet hem j) (u m), hu_ae m,
        AEEqFun.coeFn_zero (μ := μ) (β := ℝ)] with x h1 h2 h3
      simp only [ZeroMemClass.coe_zero]
      rw [h1, h3]
      by_cases hx : x ∈ colSet e j
      · rw [indicator_of_mem hx, h2, sepSum_out (fun hxm =>
          (colSet_disjoint hdis (Ne.symm hmj)).ne_of_mem hx hxm rfl), ENNReal.toReal_zero]; rfl
      · rw [indicator_of_notMem hx]; rfl
  -- `∑ⱼ |L(Pⱼ x)| ≤ L|x|`
  have hcoe_abs : ∀ x : MSp μ ψ, ((|x| : MSp μ ψ) : X →ₘ[μ] ℝ) =ᵐ[μ]
      fun y => |(x : X →ₘ[μ] ℝ) y| := fun x => by
    rw [MSp.coe_abs]; exact AEEqFun.coeFn_abs _
  have habs1 : ∀ j (x : MSp μ ψ), |L (P j x)| ≤ L (P j |x|) := by
    intro j x
    have h1 : 0 ≤ L (P j |x| - P j x) := hLpos _ (by
      filter_upwards [AEEqFun.coeFn_sub ((P j |x| : MSp μ ψ) : X →ₘ[μ] ℝ)
          ((P j x : MSp μ ψ) : X →ₘ[μ] ℝ),
        MSp.coeFn_indL (colSet e j) (measurableSet_colSet hem j) |x|,
        MSp.coeFn_indL (colSet e j) (measurableSet_colSet hem j) x, hcoe_abs x] with y h1 h2 h3 h4
      rw [Submodule.coe_sub, h1, Pi.sub_apply, h2, h3]
      by_cases hy : y ∈ colSet e j
      · rw [indicator_of_mem hy, indicator_of_mem hy, h4]; linarith [le_abs_self ((x : X →ₘ[μ] ℝ) y)]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, sub_zero])
    have h2 : 0 ≤ L (P j |x| + P j x) := hLpos _ (by
      filter_upwards [AEEqFun.coeFn_add ((P j |x| : MSp μ ψ) : X →ₘ[μ] ℝ)
          ((P j x : MSp μ ψ) : X →ₘ[μ] ℝ),
        MSp.coeFn_indL (colSet e j) (measurableSet_colSet hem j) |x|,
        MSp.coeFn_indL (colSet e j) (measurableSet_colSet hem j) x, hcoe_abs x] with y h1 h2 h3 h4
      rw [Submodule.coe_add, h1, Pi.add_apply, h2, h3]
      by_cases hy : y ∈ colSet e j
      · rw [indicator_of_mem hy, indicator_of_mem hy, h4]; linarith [neg_abs_le ((x : X →ₘ[μ] ℝ) y)]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, add_zero])
    rw [map_sub] at h1; rw [map_add] at h2
    rw [abs_le]; constructor <;> linarith
  have hsumabs : ∀ (x : MSp μ ψ) N, ∑ j ∈ Finset.range N, |L (P j x)| ≤ L |x| := by
    intro x N
    refine (Finset.sum_le_sum fun j _ => habs1 j x).trans ?_
    rw [← map_sum, ← sub_nonneg, ← map_sub]
    refine hLpos _ ?_
    filter_upwards [AEEqFun.coeFn_sub ((|x| : MSp μ ψ) : X →ₘ[μ] ℝ)
        ((∑ j ∈ Finset.range N, P j |x| : MSp μ ψ) : X →ₘ[μ] ℝ),
      MSp.coeFn_sum (Finset.range N) (fun j => P j |x|), hcoe_abs x,
      ae_all_iff.2 fun j => MSp.coeFn_indL (colSet e j) (measurableSet_colSet hem j) |x|]
      with y h1 h2 h3 h4
    rw [Submodule.coe_sub, h1, Pi.sub_apply, h2, sub_nonneg,
      Finset.sum_congr rfl fun j _ => h4 j]
    by_cases hy : ∃ j ∈ Finset.range N, y ∈ colSet e j
    · obtain ⟨j₀, hj₀, hyj₀⟩ := hy
      rw [Finset.sum_eq_single_of_mem j₀ hj₀ fun j _ hj => indicator_of_notMem
        (fun hyj => (colSet_disjoint hdis hj).ne_of_mem hyj hyj₀ rfl) _, indicator_of_mem hyj₀]
    · push Not at hy
      rw [Finset.sum_eq_zero fun j hj => indicator_of_notMem (hy j hj) _, h3]
      exact abs_nonneg _
  -- the coefficients
  set a : MSp μ ψ → ℕ → ℝ := fun x j => L (P j x) / L (u j)
  have ha_le : ∀ x j, |a x j| ≤ |L (P j x)| / c := fun x j => by
    simp only [a, abs_div, abs_of_pos (hLu0 j)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hc (hLu j)
  have ha_sum_abs : ∀ x N, ∑ j ∈ Finset.range N, |a x j| ≤ L |x| / c := fun x N => by
    calc ∑ j ∈ Finset.range N, |a x j| ≤ ∑ j ∈ Finset.range N, |L (P j x)| / c :=
          Finset.sum_le_sum fun j _ => ha_le x j
      _ = (∑ j ∈ Finset.range N, |L (P j x)|) / c := (Finset.sum_div _ _ _).symm
      _ ≤ L |x| / c := div_le_div_of_nonneg_right (hsumabs x N) hc.le
  have ha_summ : ∀ x, Summable (a x) := fun x =>
    (summable_of_sum_range_le (fun j => abs_nonneg _) (ha_sum_abs x)).of_abs
  have ha_add : ∀ x y j, a (x + y) j = a x j + a y j := fun x y j => by
    simp only [a, map_add, add_div]
  have ha_smul : ∀ (r : ℝ) x j, a (r • x) j = r * a x j := fun r x j => by
    simp only [a, map_smul, smul_eq_mul, mul_div_assoc]
  -- the functionals `f n`
  have hshift : ∀ x n, Summable fun k => a x (k + n) := fun x n =>
    (ha_summ x).comp_injective (add_left_injective n)
  let f : ℕ → StrongDual ℝ (MSp μ ψ) := fun n => LinearMap.mkContinuous
    { toFun := fun x => ∑' k, a x (k + n)
      map_add' := fun x y => by
        simp only [ha_add]; exact (hshift x n).tsum_add (hshift y n)
      map_smul' := fun r x => by
        simp only [ha_smul, RingHom.id_apply, smul_eq_mul]; exact tsum_mul_left }
    (1 / c) fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      have hs : Summable fun k => |a x (k + n)| :=
        (ha_summ x).abs.comp_injective (add_left_injective n)
      have hs' : Summable fun k => ‖a x (k + n)‖ := by simpa only [Real.norm_eq_abs] using hs
      calc |∑' k, a x (k + n)| ≤ ∑' k, |a x (k + n)| := by
            have := norm_tsum_le_tsum_norm hs'
            simpa only [Real.norm_eq_abs] using this
        _ ≤ ∑' k, |a x k| := hs.tsum_le_tsum_of_inj (fun k => k + n) (add_left_injective n)
            (fun _ _ => abs_nonneg _) (fun _ => le_rfl) (ha_summ x).abs
        _ ≤ L |x| / c := Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) (ha_sum_abs x)
        _ ≤ ‖|x|‖ / c := div_le_div_of_nonneg_right ((le_abs_self _).trans (hLb _)) hc.le
        _ = 1 / c * ‖x‖ := by rw [norm_abs_eq_norm]; ring
  have hf : ∀ n x, f n x = ∑' k, a x (k + n) := fun _ _ => rfl
  have hfw : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 0) := fun x => by
    simp only [hf]; exact tendsto_sum_nat_add (a x)
  -- `f n (u m) = [n ≤ m]`
  have hau : ∀ m j, a (u m) j = if j = m then 1 else 0 := by
    intro m j
    simp only [a, hPu]
    by_cases hmj : m = j
    · subst hmj; rw [if_pos rfl, if_pos rfl, div_self (hLu0 m).ne']
    · rw [if_neg hmj, if_neg (Ne.symm hmj), map_zero, zero_div]
  have hfu : ∀ n m, f n (u m) = if n ≤ m then 1 else 0 := by
    intro n m
    rw [hf]
    simp only [hau]
    split_ifs with h
    · obtain ⟨d, rfl⟩ : ∃ d, m = d + n := ⟨m - n, by omega⟩
      have : ∀ k, (if k + n = d + n then (1 : ℝ) else 0) = if k = d then 1 else 0 := fun k => by
        simp only [add_left_inj]
      simp only [this]
      exact tsum_ite_eq d (fun _ => (1 : ℝ))
    · have : ∀ k, (if k + n = m then (1 : ℝ) else 0) = 0 := fun k => by rw [if_neg (by omega)]
      simp [this]
  obtain ⟨Φ, hΦ⟩ := exists_ultralimit u hu_norm
  have hΦ1 : ∀ n, Φ (f n) = 1 := by
    intro n
    refine tendsto_nhds_unique (hΦ (f n)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hyperfilter_le_cofinite (Nat.cofinite_eq_atTop ▸ eventually_ge_atTop n)]
      with m hm
    rw [hfu, if_pos hm]
  have := hG f hfw Φ
  simp only [hΦ1] at this
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

end Array

end GM
