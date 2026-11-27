import GrothendieckMarcinkiewicz.Space.Basic

/-!
# Completeness of the Marcinkiewicz space

**Thesis, Lemma 3.4**: the Fatou property implies completeness. The thesis cites Zaanen
(Riesz–Fischer property); here the argument is carried out directly: an absolutely summable
series has a.e. finite pointwise absolute sum by the Fatou property, and its pointwise sum is
the limit in norm.

No property of `ψ` is needed.
-/

open MeasureTheory Set Filter Topology Finset
open scoped ENNReal NNReal

namespace GM

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {ψ : ℝ → ℝ}

theorem marcNorm_sum_le [SFinite μ] (g : ℕ → X → ℝ≥0∞) (hg : ∀ n, AEMeasurable (g n) μ)
    (N : ℕ) : marcNorm μ ψ (fun x => ∑ n ∈ range N, g n x) ≤ ∑ n ∈ range N, marcNorm μ ψ (g n) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact (marcNorm_zero (μ := μ) (ψ := ψ)).le
  | succ N ih =>
    simp only [sum_range_succ]
    calc marcNorm μ ψ (fun x => ∑ n ∈ range N, g n x + g N x)
        = marcNorm μ ψ ((fun x => ∑ n ∈ range N, g n x) + g N) := rfl
      _ ≤ marcNorm μ ψ (fun x => ∑ n ∈ range N, g n x) + marcNorm μ ψ (g N) :=
          marcNorm_add_le_ae (Finset.aemeasurable_fun_sum (range N) fun n _ => hg n) (hg N)
      _ ≤ _ := by gcongr

/-- Countable subadditivity, from the Fatou property. -/
theorem marcNorm_tsum_le [SFinite μ] (g : ℕ → X → ℝ≥0∞) (hg : ∀ n, AEMeasurable (g n) μ) :
    marcNorm μ ψ (fun x => ∑' n, g n x) ≤ ∑' n, marcNorm μ ψ (g n) := by
  have hmono : Monotone fun N (x : X) => ∑ n ∈ range N, g n x := fun M N hMN x =>
    sum_le_sum_of_subset (range_mono hMN)
  simp_rw [ENNReal.tsum_eq_iSup_nat]
  rw [marcNorm_iSup hmono]
  exact iSup_mono fun N => marcNorm_sum_le g hg N

/-- A function of finite Marcinkiewicz norm is finite a.e. -/
theorem ae_lt_top_of_marcNorm_lt_top {h : X → ℝ≥0∞} (hh : marcNorm μ ψ h < ∞) :
    ∀ᵐ x ∂μ, h x < ∞ := by
  set A := {x | ¬ h x < ∞}
  by_contra hA
  have hA' : μ A ≠ 0 := by
    intro h0; exact hA (measure_eq_zero_iff_ae_notMem.1 h0 |>.mono fun x hx => by
      simpa [A, lt_top_iff_ne_top] using hx)
  set m := marcNorm μ ψ (A.indicator (1 : X → ℝ≥0∞))
  have hm : m ≠ 0 := by
    intro h0
    rw [marcNorm_eq_zero_iff] at h0
    apply hA'
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h0] with x hx
    intro hxA
    simp [indicator_of_mem hxA] at hx
  have hle : ∀ c : ℝ≥0∞, c ≠ ∞ → c * m ≤ marcNorm μ ψ h := by
    intro c hc
    rw [← marcNorm_const_mul hc]
    refine marcNorm_mono_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ A
    · simp only [A, mem_ofPred_eq, not_lt, top_le_iff] at hx
      rw [hx]; exact le_top
    · simp [indicator_of_notMem hx]
  apply hh.ne
  rcases eq_or_ne m ∞ with hmt | hmt
  · simpa [hmt] using hle 1 ENNReal.one_ne_top
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  calc (r : ℝ≥0∞) = (r / m) * m := (ENNReal.div_mul_cancel hm hmt).symm
    _ ≤ marcNorm μ ψ h := hle _ (ENNReal.div_ne_top ENNReal.coe_ne_top hm)

theorem AEEqFun.coeFn_sum_range (u : ℕ → X →ₘ[μ] ℝ) (N : ℕ) :
    ⇑(∑ n ∈ range N, u n) =ᵐ[μ] fun x => ∑ n ∈ range N, u n x := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact AEEqFun.coeFn_zero
  | succ N ih =>
    simp only [sum_range_succ]
    filter_upwards [AEEqFun.coeFn_add (∑ n ∈ range N, u n) (u N), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2]

/-- **Thesis, Lemma 3.4** for the Marcinkiewicz space: `M_ψ(μ)` is a Banach space. -/
instance MSp.instCompleteSpace [SFinite μ] : CompleteSpace (MSp μ ψ) := by
  apply NormedAddCommGroup.completeSpace_of_summable_imp_tendsto
  intro u hu
  set v : ℕ → X →ₘ[μ] ℝ := fun n => (u n : X →ₘ[μ] ℝ)
  set g : ℕ → X → ℝ≥0∞ := fun n x => ‖v n x‖ₑ
  have hg : ∀ n, AEMeasurable (g n) μ := fun n => (v n).aestronglyMeasurable.eNorm
  have hgn : ∀ n, marcNorm μ ψ (g n) = ENNReal.ofReal ‖u n‖ := fun n => (MSp.ofReal_norm _).symm
  -- tails of the norm series
  have htail : ∀ N, ∑' n, marcNorm μ ψ (g (n + N)) = ENNReal.ofReal (∑' n, ‖u (n + N)‖) := by
    intro N
    simp_rw [hgn]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun n => norm_nonneg _)
      ((summable_nat_add_iff N).2 hu)).symm
  have hfin : ∀ N, marcNorm μ ψ (fun x => ∑' n, g (n + N) x) < ∞ := fun N =>
    lt_of_le_of_lt (marcNorm_tsum_le _ fun n => hg _) (by rw [htail]; exact ENNReal.ofReal_lt_top)
  -- a.e. absolute convergence
  have hsum : ∀ᵐ x ∂μ, Summable fun n => v n x := by
    filter_upwards [ae_lt_top_of_marcNorm_lt_top (hfin 0)] with x hx
    simp only [add_zero, g] at hx
    refine Summable.of_norm ?_
    have : (∑' n, (‖v n x‖₊ : ℝ≥0∞)) ≠ ∞ := by simpa [eNorm_eq_nnNorm] using hx.ne
    exact NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 this)
  set F : X → ℝ := fun x => ∑' n, v n x
  have hF : AEStronglyMeasurable F μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun N x => ∑ n ∈ range N, v n x)
      (fun N => Finset.aestronglyMeasurable_fun_sum _ fun n _ => (v n).aestronglyMeasurable) ?_
    filter_upwards [hsum] with x hx
    exact hx.hasSum.tendsto_sum_nat
  set Fae : X →ₘ[μ] ℝ := AEEqFun.mk F hF
  -- the pointwise tail estimate
  have hpt : ∀ N, ∀ᵐ x ∂μ, ‖(Fae - ∑ n ∈ range N, v n) x‖ₑ ≤ ∑' n, g (n + N) x := by
    intro N
    filter_upwards [hsum, AEEqFun.coeFn_sub Fae (∑ n ∈ range N, v n),
      AEEqFun.coeFn_mk F hF, AEEqFun.coeFn_sum_range v N] with x hx h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    simp only [F]
    rw [← hx.sum_add_tsum_nat_add N, add_sub_cancel_left]
    exact eNorm_tsum_le_tsum_eNorm
  have hmem : Fae ∈ MSubmodule μ ψ := by
    have h0 := hpt 0
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at h0
    exact lt_of_le_of_lt (marcNorm_mono_ae h0) (by simpa using hfin 0)
  refine ⟨⟨Fae, hmem⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_)
    ((tendsto_sum_nat_add fun n => ‖u n‖))
  rw [norm_sub_rev, MSp.norm_def]
  have hcoe : (((⟨Fae, hmem⟩ : MSp μ ψ) - ∑ i ∈ range N, u i : MSp μ ψ) : X →ₘ[μ] ℝ) =
      Fae - ∑ n ∈ range N, v n := by
    simp [v]
  rw [hcoe]
  have hle : mnorm μ ψ (Fae - ∑ n ∈ range N, v n) ≤ ENNReal.ofReal (∑' n, ‖u (n + N)‖) :=
    (marcNorm_mono_ae (hpt N)).trans ((marcNorm_tsum_le _ fun n => hg _).trans (htail N).le)
  calc (mnorm μ ψ (Fae - ∑ n ∈ range N, v n)).toReal
      ≤ (ENNReal.ofReal (∑' n, ‖u (n + N)‖)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = ∑' n, ‖u (n + N)‖ := ENNReal.toReal_ofReal (tsum_nonneg fun n => norm_nonneg _)

end GM
