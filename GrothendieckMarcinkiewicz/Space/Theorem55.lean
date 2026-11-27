import GrothendieckMarcinkiewicz.Space.Composition
import GrothendieckMarcinkiewicz.Measure.Lemma42
import GrothendieckMarcinkiewicz.Lattice.Lotz

/-!
# Sufficiency in Theorem 5.5 (and Theorem 4.3)

**Thesis, Theorem 5.5, sufficiency, for every `γ ∈ (0, ∞]`.** If `ψ` satisfies condition
(20), the Marcinkiewicz space `M_ψ(0, γ)` is a Grothendieck space.

The proof applies Lotz's Theorem 2.34 with `G` the composition operators of measure-preserving
isomorphisms and `u₀(t) = 8 ψ(t)/t`, as in the thesis (which uses `2ψ(t)/t`). The first
condition of Theorem 2.34 is obtained from the repaired Lemma 4.2 applied to the strictly
positive function `|u| + ψ(t)/t`, which removes both the positivity assumption of Lemma 4.2 and
the problem with bands of infinite measure for `γ = ∞` (see `FINDINGS.md`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GM

variable {ψ : ℝ → ℝ}

/-- `ψ(t)/t` is nonincreasing for a gauge. -/
theorem IsGauge.div_anti (hψ : IsGauge ψ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ψ t / t ≤ ψ s / s := by
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  have ht : 0 < t := hs.trans hst
  rw [div_le_div_iff₀ ht hs]
  -- `ψ(s)(t - ε) ≥ (s - ε) ψ(t)` for `ε ∈ (0, s)`, by concavity between `ε` and `t`
  have key : ∀ ε, 0 < ε → ε < s → (s - ε) * ψ t ≤ ψ s * (t - ε) := by
    intro ε hε hεs
    have hte : 0 < t - ε := by linarith
    have h := hψ.concave.2 (show (0:ℝ) < ε from hε) (show (0:ℝ) < t from ht)
      (show (0:ℝ) ≤ (t - s) / (t - ε) from div_nonneg (by linarith) hte.le)
      (show (0:ℝ) ≤ (s - ε) / (t - ε) from div_nonneg (by linarith) hte.le)
      (show (t - s) / (t - ε) + (s - ε) / (t - ε) = 1 by field_simp; ring)
    have hpt : (t - s) / (t - ε) * ε + (s - ε) / (t - ε) * t = s := by field_simp; ring
    simp only [smul_eq_mul] at h
    rw [hpt] at h
    have h1 : 0 ≤ (t - s) / (t - ε) * ψ ε :=
      mul_nonneg (div_nonneg (by linarith) hte.le) (hψ.pos hε).le
    have h2 : (s - ε) / (t - ε) * ψ t ≤ ψ s := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hte] at h2
    linarith
  by_contra hcon
  push Not at hcon
  set D := s * ψ t - ψ s * t with hD
  have hDpos : 0 < D := by rw [hD]; linarith
  have hψt := hψ.pos ht
  set ε := min (s / 2) (D / (2 * ψ t))
  have hε : 0 < ε := lt_min (by linarith) (by positivity)
  have hεs : ε < s := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h := key ε hε hεs
  have hεD : ε * ψ t ≤ D / 2 := by
    have := min_le_right (s / 2) (D / (2 * ψ t))
    calc ε * ψ t ≤ D / (2 * ψ t) * ψ t := mul_le_mul_of_nonneg_right this hψt.le
      _ = D / 2 := by field_simp
  nlinarith [hψ.pos hs]

variable (γ : ℝ≥0∞)

/-- `U₀(t) = ψ(t)/t`, as an `ℝ≥0∞`-valued function. -/
noncomputable def U0 (ψ : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (ψ t / t)

/-- The rearrangement of the decreasing function `U₀` is at most `U₀`. -/
theorem rearr_U0_le (hψ : IsGauge ψ) {t : ℝ} (ht : 0 < t) :
    rearr (μγ γ) (U0 ψ) t ≤ U0 ψ t := by
  rw [rearr_le_iff]
  unfold distrib
  rw [Measure.restrict_apply' (measurableSet_Iγ γ)]
  calc volume ({s | U0 ψ t < U0 ψ s} ∩ Iγ γ) ≤ volume (Ioo 0 t) := by
        refine measure_mono fun s ⟨hs, hsI⟩ => ⟨hsI.2, ?_⟩
        by_contra hst
        push Not at hst
        exact absurd hs (not_lt.2 (ENNReal.ofReal_le_ofReal (hψ.div_anti ht hst)))
    _ = ENNReal.ofReal t := by rw [Real.volume_Ioo, sub_zero]

theorem continuousOn_div (hψ : IsGauge ψ) : ContinuousOn (fun t => ψ t / t) (Ioi 0) :=
  (hψ.concave.continuousOn isOpen_Ioi).div continuousOn_id fun _ ht => (ne_of_gt ht)

theorem aestronglyMeasurable_div (hψ : IsGauge ψ) :
    AEStronglyMeasurable (fun t => ψ t / t) (μγ γ) :=
  ((continuousOn_div hψ).mono inter_subset_right).aestronglyMeasurable (measurableSet_Iγ γ)

theorem aemeasurable_U0 (hψ : IsGauge ψ) : AEMeasurable (U0 ψ) (μγ γ) :=
  ENNReal.measurable_ofReal.comp_aemeasurable (aestronglyMeasurable_div γ hψ).aemeasurable

/-- `∫₀ᵗ U₀* ≤ C ψ(t)` under condition (20) (Lemma 3.30). -/
theorem marcNorm_U0_lt_top (hψ : IsGauge ψ) (hgap : ∃ s > 1, LowerGap ψ s) :
    marcNorm (μγ γ) ψ (U0 ψ) < ∞ := by
  obtain ⟨s, hs, α, hα, hg⟩ := hgap
  refine lt_of_le_of_lt (iSup₂_le fun t ht => ?_)
    (ENNReal.ofReal_lt_top (r := (s - 1) * α / (α - 1)))
  have hψt := hψ.pos ht
  calc (ENNReal.ofReal (ψ t))⁻¹ * ∫⁻ r in Ioc 0 t, rearr (μγ γ) (U0 ψ) r
      ≤ (ENNReal.ofReal (ψ t))⁻¹ * ∫⁻ r in Ioc 0 t, ENNReal.ofReal (ψ r / r) := by
        gcongr (ENNReal.ofReal (ψ t))⁻¹ * ?_
        exact setLIntegral_mono' measurableSet_Ioc fun r hr => rearr_U0_le γ hψ hr.1
    _ ≤ (ENNReal.ofReal (ψ t))⁻¹ * ENNReal.ofReal ((s - 1) * α / (α - 1) * ψ t) := by
        gcongr; exact hψ.thesis_lemma_3_30 hs hα hg ht
    _ = ENNReal.ofReal ((s - 1) * α / (α - 1)) := by
        rw [ENNReal.ofReal_mul (by
          have : 0 < α - 1 := by linarith
          have : 0 ≤ s - 1 := by linarith
          positivity), mul_comm, mul_assoc, ENNReal.mul_inv_cancel (by simpa using hψt)
          ENNReal.ofReal_ne_top, mul_one]

/-- `u₀(t) = ψ(t)/t` as an element of `M_ψ(0, γ)`. -/
noncomputable def u0 (hψ : IsGauge ψ) (hgap : ∃ s > 1, LowerGap ψ s) : MSp (μγ γ) ψ :=
  ⟨AEEqFun.mk (fun t => ψ t / t) (aestronglyMeasurable_div γ hψ), by
    show mnorm _ _ _ < ⊤
    refine lt_of_le_of_lt (le_of_eq ?_) (marcNorm_U0_lt_top γ hψ hgap)
    unfold mnorm
    refine marcNorm_congr_ae ?_
    filter_upwards [AEEqFun.coeFn_mk (fun t => ψ t / t) (aestronglyMeasurable_div γ hψ),
      ae_restrict_mem (measurableSet_Iγ γ)] with t ht htI
    simp only [ht, U0, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (div_nonneg (hψ.pos htI.2).le htI.2.le)]⟩

theorem coeFn_u0 (hψ : IsGauge ψ) (hgap : ∃ s > 1, LowerGap ψ s) :
    ⇑((u0 γ hψ hgap : MSp (μγ γ) ψ) : ℝ →ₘ[μγ γ] ℝ) =ᵐ[μγ γ] fun t => ψ t / t :=
  AEEqFun.coeFn_mk _ _

theorem u0_nonneg (hψ : IsGauge ψ) (hgap : ∃ s > 1, LowerGap ψ s) : 0 ≤ u0 γ hψ hgap := by
  rw [← MSp.coe_le_coe, Submodule.coe_zero, ← AEEqFun.coeFn_le]
  filter_upwards [coeFn_u0 γ hψ hgap, AEEqFun.coeFn_zero (μ := μγ γ) (β := ℝ),
    ae_restrict_mem (measurableSet_Iγ γ)] with t h1 h2 ht
  rw [h1, h2]
  exact div_nonneg (hψ.pos ht.2).le ht.2.le

/-- On the unit ball of `M_ψ`, `|u|* ≤ U₀`. -/
theorem rearr_le_U0_of_norm_le_one (hψ : IsGauge ψ) (u : MSp (μγ γ) ψ) (hu : ‖u‖ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    rearr (μγ γ) (fun x => ‖(u : ℝ →ₘ[μγ γ] ℝ) x‖ₑ) t ≤ U0 ψ t := by
  have hW : weakNorm (μγ γ) ψ (fun x => ‖(u : ℝ →ₘ[μγ γ] ℝ) x‖ₑ) ≤ 1 := by
    refine (weakNorm_le_marcNorm hψ _).trans ?_
    rw [show marcNorm (μγ γ) ψ (fun x => ‖(u : ℝ →ₘ[μγ γ] ℝ) x‖ₑ) = ENNReal.ofReal ‖u‖ from
      (MSp.ofReal_norm u).symm]
    exact ENNReal.ofReal_le_one.2 hu
  have h1 : ENNReal.ofReal (t / ψ t) * rearr (μγ γ) (fun x => ‖(u : ℝ →ₘ[μγ γ] ℝ) x‖ₑ) t ≤ 1 :=
    (le_iSup₂ (f := fun t (_ : 0 < t) => ENNReal.ofReal (t / ψ t) *
      rearr (μγ γ) (fun x => ‖(u : ℝ →ₘ[μγ γ] ℝ) x‖ₑ) t) t ht).trans hW
  have hψt := hψ.pos ht
  have hprod : ENNReal.ofReal (ψ t / t) * ENNReal.ofReal (t / ψ t) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_div_comm, mul_comm (ψ t),
      div_self (by positivity), ENNReal.ofReal_one]
  calc rearr (μγ γ) (fun x => ‖(u : ℝ →ₘ[μγ γ] ℝ) x‖ₑ) t
      = ENNReal.ofReal (ψ t / t) * (ENNReal.ofReal (t / ψ t) *
          rearr (μγ γ) (fun x => ‖(u : ℝ →ₘ[μγ γ] ℝ) x‖ₑ) t) := by
        rw [← mul_assoc, hprod, one_mul]
    _ ≤ ENNReal.ofReal (ψ t / t) * 1 := by gcongr
    _ = U0 ψ t := mul_one _

/-- An isomorphism of `(0, γ)` maps into `(0, γ)` almost everywhere. -/
theorem ae_comp_mem_Iγ (e : AEIso (μγ γ) (μγ γ)) : ∀ᵐ x ∂(μγ γ), e.toFun x ∈ Iγ γ :=
  AEEqFun'.ae_comp e (ae_restrict_mem (measurableSet_Iγ γ))

/-- **First condition of Theorem 2.34** for `M_ψ(0, γ)`, with `u₀ = 8ψ(t)/t`. -/
theorem cond1 (hiso : Imported.IsoTheorem) (hψ : IsGauge ψ) (hgap : ∃ s > 1, LowerGap ψ s)
    (u : MSp (μγ γ) ψ) (hu : ‖u‖ ≤ 1) :
    ∃ e : AEIso (μγ γ) (μγ γ), |u| ≤ MSp.compL e ((8 : ℝ) • u0 γ hψ hgap) := by
  set a : ℝ → ℝ≥0∞ := fun x => ‖(u : ℝ →ₘ[μγ γ] ℝ) x‖ₑ
  set g : ℝ → ℝ≥0∞ := a + U0 ψ
  have hg : AEMeasurable g (μγ γ) :=
    (u : ℝ →ₘ[μγ γ] ℝ).aestronglyMeasurable.eNorm.add (aemeasurable_U0 γ hψ)
  set F := hg.mk g
  have hFg : g =ᵐ[μγ γ] F := hg.ae_eq_mk
  have hpos : ∀ᵐ x ∂(μγ γ), 0 < F x := by
    filter_upwards [hFg, ae_restrict_mem (measurableSet_Iγ γ)] with x hx hxI
    rw [← hx]
    show 0 < a x + U0 ψ x
    refine lt_of_lt_of_le ?_ le_add_self
    exact ENNReal.ofReal_pos.2 (div_pos (hψ.pos hxI.2) hxI.2)
  have hfin : ∀ᵐ x ∂(μγ γ), F x < ∞ := by
    filter_upwards [hFg] with x hx
    rw [← hx]
    exact ENNReal.add_lt_top.2 ⟨enorm_lt_top, ENNReal.ofReal_lt_top⟩
  have hbound : ∀ t > 0, rearr (μγ γ) F t ≤ 4 * U0 ψ t := by
    intro t ht
    rw [← rearr_congr_ae hFg]
    have h := thesis_lemma_3_13 (μ := μγ γ) a (U0 ψ) (half_pos ht).le (half_pos ht).le
    rw [add_halves] at h
    refine h.trans ?_
    have h1 := rearr_le_U0_of_norm_le_one γ hψ u hu (half_pos ht)
    have h2 := rearr_U0_le γ hψ (half_pos ht)
    have h3 : U0 ψ (t / 2) ≤ 2 * U0 ψ t := by
      unfold U0
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      rw [div_div_eq_mul_div, mul_div_assoc]
      have := hψ.mono (half_pos ht) (half_le_self ht.le)
      have e1 : ψ (t / 2) * (2 / t) = 2 * (ψ (t / 2) / t) := by ring
      rw [e1]
      gcongr
    calc rearr (μγ γ) a (t / 2) + rearr (μγ γ) (U0 ψ) (t / 2) ≤ U0 ψ (t / 2) + U0 ψ (t / 2) :=
          add_le_add h1 h2
      _ ≤ 2 * U0 ψ t + 2 * U0 ψ t := add_le_add h3 h3
      _ = 4 * U0 ψ t := by ring
  have hr : ∃ t > 0, rearr (μγ γ) F t < ∞ :=
    ⟨1, one_pos, lt_of_le_of_lt (hbound 1 one_pos)
      (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)⟩
  obtain ⟨e, he⟩ := thesis_lemma_4_2 hiso hg.measurable_mk hpos hfin hr
  refine ⟨e, ?_⟩
  rw [← MSp.coe_le_coe, MSp.coe_abs, MSp.coe_compL, Submodule.coe_smul, ← AEEqFun.coeFn_le]
  filter_upwards [AEEqFun.coeFn_abs (u : ℝ →ₘ[μγ γ] ℝ),
    AEEqFun'.coeFn_comp e ((8 : ℝ) • ((u0 γ hψ hgap : MSp (μγ γ) ψ) : ℝ →ₘ[μγ γ] ℝ)),
    AEEqFun'.ae_comp e (AEEqFun.coeFn_smul (8 : ℝ)
      ((u0 γ hψ hgap : MSp (μγ γ) ψ) : ℝ →ₘ[μγ γ] ℝ)),
    AEEqFun'.ae_comp e (coeFn_u0 γ hψ hgap), he, hFg, ae_comp_mem_Iγ γ e]
    with x h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, Function.comp_apply, h3, Pi.smul_apply, h4, smul_eq_mul]
  have hΦ : 0 < e.toFun x := h7.2
  have hle : ENNReal.ofReal |(u : ℝ →ₘ[μγ γ] ℝ) x| ≤
      ENNReal.ofReal (8 * (ψ (e.toFun x) / e.toFun x)) := by
    calc ENNReal.ofReal |(u : ℝ →ₘ[μγ γ] ℝ) x| = a x := (Real.eNorm_eq_ofReal_abs _).symm
      _ ≤ g x := show a x ≤ a x + U0 ψ x from le_self_add
      _ = F x := h6
      _ ≤ 2 * rearr (μγ γ) F (e.toFun x) := h5
      _ ≤ 2 * (4 * U0 ψ (e.toFun x)) := by gcongr; exact hbound _ hΦ
      _ = ENNReal.ofReal (8 * (ψ (e.toFun x) / e.toFun x)) := by
          unfold U0
          rw [ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
          norm_num
  exact (ENNReal.ofReal_le_ofReal_iff (by
    have := hψ.pos hΦ; positivity)).1 hle

end GM

namespace GM

/-- **Second condition of Theorem 2.34** for `M_ψ(μ)`: suprema of disjoint pieces of an order
interval moved by measure-preserving isomorphisms stay in the space (Lemma 3.23 and
equimeasurability). -/
theorem cond2 {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {ψ : ℝ → ℝ}
    (w₀ : MSp μ ψ) (u : ℕ → MSp μ ψ) (hu : ∀ n, 0 ≤ u n ∧ u n ≤ w₀)
    (hdis : Pairwise fun i j => LDisjoint (u i) (u j)) (e : ℕ → AEIso μ μ) :
    ∃ v : MSp μ ψ, 0 ≤ v ∧ ∀ n, MSp.compL (e n) (u n) ≤ v := by
  set a : ℕ → X → ℝ≥0∞ := fun n x => ENNReal.ofReal ((u n : X →ₘ[μ] ℝ) x)
  have ha : ∀ n, AEMeasurable (a n) μ := fun n =>
    ENNReal.measurable_ofReal.comp_aemeasurable (u n : X →ₘ[μ] ℝ).aestronglyMeasurable.aemeasurable
  set W : X → ℝ≥0∞ := fun x => ENNReal.ofReal ((w₀ : X →ₘ[μ] ℝ) x)
  set V : X → ℝ≥0∞ := fun x => ⨆ n, a n ((e n).toFun x)
  have hV : AEMeasurable V μ := AEMeasurable.iSup fun n =>
    (ha n).comp_quasiMeasurePreserving (e n).measurePreserving.quasiMeasurePreserving
  -- pointwise facts about the `uₙ`
  have hle : ∀ n, ∀ᵐ x ∂μ, a n x ≤ W x := fun n => by
    have := (hu n).2
    rw [← MSp.coe_le_coe, ← AEEqFun.coeFn_le] at this
    filter_upwards [this] with x hx using ENNReal.ofReal_le_ofReal hx
  have hdisae : ∀ n m, n ≠ m → ∀ᵐ x ∂μ, a n x = 0 ∨ a m x = 0 := fun n m hnm => by
    filter_upwards [MSp.ae_disjoint_of_lDisjoint (hdis hnm)] with x hx
    rcases hx with h | h
    · left; simp [a, h]
    · right; simp [a, h]
  -- distribution of `V` is dominated by that of `W`
  have hd : ∀ s, distrib μ V s ≤ distrib μ W s := by
    intro s
    unfold distrib
    have hU : {x | s < V x} = ⋃ n, (e n).toFun ⁻¹' {y | s < a n y} := by
      ext x; simp [V, lt_iSup_iff]
    rw [hU]
    calc μ (⋃ n, (e n).toFun ⁻¹' {y | s < a n y}) ≤ ∑' n, μ ((e n).toFun ⁻¹' {y | s < a n y}) :=
          measure_iUnion_le _
      _ = ∑' n, μ {y | s < a n y} := by
          congr 1; ext n
          exact (e n).measurePreserving.measure_preimage
            (nullMeasurableSet_lt aemeasurable_const (ha n))
      _ = μ (⋃ n, {y | s < a n y}) := by
          refine (measure_iUnion₀ (fun n m hnm => ?_) fun n =>
            nullMeasurableSet_lt aemeasurable_const (ha n)).symm
          show μ ({y | s < a n y} ∩ {y | s < a m y}) = 0
          refine measure_mono_null (fun x hx => ?_) (ae_iff.1 (hdisae n m hnm))
          simp only [mem_inter_iff, mem_ofPred_eq] at hx
          simp only [mem_ofPred_eq, not_or]
          exact ⟨(lt_of_le_of_lt bot_le hx.1).ne', (lt_of_le_of_lt bot_le hx.2).ne'⟩
      _ ≤ μ {x | s < W x} := by
          refine measure_mono_ae ?_
          filter_upwards [ae_all_iff.2 hle] with x hx hmem
          obtain ⟨n, hn⟩ := mem_iUnion.1 hmem
          exact lt_of_lt_of_le hn (hx n)
  have hrearr : ∀ t, rearr μ V t ≤ rearr μ W t := fun t => by
    rw [rearr_le_iff]; exact (hd _).trans (distrib_rearr_le W t)
  have hWnorm : marcNorm μ ψ W = mnorm μ ψ (w₀ : X →ₘ[μ] ℝ) := by
    have h0 : (0 : MSp μ ψ) ≤ w₀ := (hu 0).1.trans (hu 0).2
    rw [← MSp.coe_le_coe, Submodule.coe_zero, ← AEEqFun.coeFn_le] at h0
    refine marcNorm_congr_ae ?_
    filter_upwards [h0, AEEqFun.coeFn_zero (μ := μ) (β := ℝ)] with x hx h0x
    rw [h0x] at hx
    simp only [W, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx]
  have hVnorm : marcNorm μ ψ V < ∞ := by
    refine lt_of_le_of_lt (b := marcNorm μ ψ W) ?_ (by rw [hWnorm]; exact w₀.2)
    refine iSup₂_le fun t ht => le_trans ?_ (le_marcNorm W ht)
    gcongr with r
    exact hrearr r
  have hVfin := ae_lt_top_of_marcNorm_lt_top hVnorm
  set v : X →ₘ[μ] ℝ := AEEqFun.mk (fun x => (V x).toReal) hV.ennreal_toReal.aestronglyMeasurable
  have hv : v ∈ MSubmodule μ ψ := by
    refine lt_of_le_of_lt (marcNorm_mono_ae ?_) hVnorm
    filter_upwards [AEEqFun.coeFn_mk (fun x => (V x).toReal)
      hV.ennreal_toReal.aestronglyMeasurable] with x hx
    rw [hx, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  refine ⟨⟨v, hv⟩, ?_, fun n => ?_⟩
  · rw [← MSp.coe_le_coe, Submodule.coe_zero, ← AEEqFun.coeFn_le]
    filter_upwards [AEEqFun.coeFn_mk (fun x => (V x).toReal)
      hV.ennreal_toReal.aestronglyMeasurable, AEEqFun.coeFn_zero (μ := μ) (β := ℝ)] with x hx h0
    rw [hx, h0]; exact ENNReal.toReal_nonneg
  · rw [← MSp.coe_le_coe, MSp.coe_compL, ← AEEqFun.coeFn_le]
    filter_upwards [AEEqFun'.coeFn_comp (e n) (u n : X →ₘ[μ] ℝ), AEEqFun.coeFn_mk
      (fun x => (V x).toReal) hV.ennreal_toReal.aestronglyMeasurable, hVfin] with x h1 h2 h3
    show _ ≤ (v : X → ℝ) x
    rw [h1, h2, Function.comp_apply]
    exact (ENNReal.ofReal_le_iff_le_toReal h3.ne).1
      (le_iSup (fun n => a n ((e n).toFun x)) n)

variable {ψ : ℝ → ℝ} (γ : ℝ≥0∞)

/-- **Thesis, Theorem 5.5, sufficiency**, for every `γ ∈ (0, ∞]`: under condition (20) the
Marcinkiewicz space `M_ψ(0, γ)` is Grothendieck. Imported: the isomorphism theorem for subsets
of `ℝ`, Kühn's theorem, Proposition 2.33, and Theorem 2.7. -/
theorem thesis_theorem_5_5_sufficiency (hiso : Imported.IsoTheorem)
    (hK : Imported.KuehnSufficiency (MSp (μγ γ) ψ)) (h233 : Imported.Prop233 (MSp (μγ γ) ψ))
    (h27 : Imported.Theorem27 (MSp (μγ γ) ψ)) (hψ : IsGauge ψ)
    (hgap : ∃ s > 1, LowerGap ψ s) : IsGrothendieck (MSp (μγ γ) ψ) := by
  set G : Set (MSp (μγ γ) ψ →L[ℝ] MSp (μγ γ) ψ) := {T | ∃ e, T = MSp.compL e}
  set w₀ : MSp (μγ γ) ψ := (8 : ℝ) • u0 γ hψ hgap
  have hw₀ : 0 ≤ w₀ := by
    rw [← MSp.coe_le_coe, Submodule.coe_zero, Submodule.coe_smul, ← AEEqFun.coeFn_le]
    filter_upwards [AEEqFun.coeFn_smul (8 : ℝ) ((u0 γ hψ hgap : MSp (μγ γ) ψ) : ℝ →ₘ[μγ γ] ℝ),
      coeFn_u0 γ hψ hgap, AEEqFun.coeFn_zero (μ := μγ γ) (β := ℝ),
      ae_restrict_mem (measurableSet_Iγ γ)] with t h1 h2 h0 ht
    rw [h1, h0, Pi.smul_apply, h2, smul_eq_mul]
    exact mul_nonneg (by norm_num) (div_nonneg (hψ.pos ht.2).le ht.2.le)
  refine thesis_theorem_2_34 hK h233 MSp.countableInterpolation
    (MSp.dualOrderContinuous h27 hψ hgap) G ?_ ?_ w₀ hw₀ ?_ ?_
  · rintro T ⟨e, rfl⟩ x hx; exact MSp.compL_nonneg e hx
  · rintro T ⟨e, rfl⟩ f g - - hfg
    exact fDisjoint_comp_of_inverse (MSp.compL e) (MSp.compL e.symm)
      (fun x hx => MSp.compL_nonneg e hx) (fun x hx => MSp.compL_nonneg e.symm hx)
      (MSp.compL_symm_compL e) (MSp.compL_compL_symm e) hfg
  · intro u hu
    obtain ⟨e, he⟩ := cond1 γ hiso hψ hgap u hu
    exact ⟨_, ⟨e, rfl⟩, he⟩
  · intro u T hu hdis hT
    choose e he using hT
    obtain ⟨v, hv0, hv⟩ := cond2 w₀ u hu hdis e
    exact ⟨v, hv0, fun n => by rw [he n]; exact hv n⟩

end GM
