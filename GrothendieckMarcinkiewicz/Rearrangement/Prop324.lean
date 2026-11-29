import GrothendieckMarcinkiewicz.Rearrangement.WeakLp
import GrothendieckMarcinkiewicz.Measure.Sierpinski

/-!
# Proposition 3.24

**Thesis, Proposition 3.24.** For a σ-finite non-atomic measure, `0 ≤ t ≤ μ(X)` and measurable
`f ≥ 0`: `∫₀ᵗ f* = sup {∫_A f : μ(A) = t}` (`thesis_prop_3_24`).

`≥` is the Hardy–Littlewood inequality. For `≤`, the truncation formula at `λ = f*(t)` gives
`∫₀ᵗ f* ≤ ∫_{f > λ} f + λ (t - μ{f > λ})`; for `s < λ` a set between `{f > λ}` and `{f > s}` of
measure exactly `t` (Sierpiński) has integral at least `∫_{f>λ} f + s (t - μ{f > λ})`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GM

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A set of measure exactly `t` between `B` and a superset `D` of measure `≥ t`. -/
theorem exists_between_measure_eq [SigmaFinite μ] (hna : IsNonAtomic μ) {B D : Set X}
    (hB : MeasurableSet B) (hD : MeasurableSet D) (hBD : B ⊆ D) {t : ℝ≥0∞} (htfin : t ≠ ∞)
    (hBt : μ B ≤ t) (hDt : t ≤ μ D) : ∃ A, MeasurableSet A ∧ B ⊆ A ∧ A ⊆ D ∧ μ A = t := by
  have hBfin : μ B < ∞ := hBt.trans_lt htfin.lt_top
  -- a finite measure set `C` with `B ⊆ C ⊆ D` and `t ≤ μ C`
  obtain ⟨C, hCm, hBC, hCD, htC, hCfin⟩ : ∃ C, MeasurableSet C ∧ B ⊆ C ∧ C ⊆ D ∧ t ≤ μ C ∧
      μ C < ∞ := by
    rcases hDt.lt_or_eq with hlt | heq
    · obtain ⟨C, h1, h2, h3, h4, h5⟩ := exists_between_measure hB hD hBD hBfin hlt
      exact ⟨C, h1, h2, h3, h4.le, h5⟩
    · exact ⟨D, hD, hBD, le_rfl, heq.le, heq ▸ htfin.lt_top⟩
  obtain ⟨A', hA'C, hA'm, hA'⟩ := exists_subset_measure_eq hna (hCm.diff hB)
    ((measure_mono sdiff_subset).trans_lt hCfin).ne (t := t - μ B) (by
      rw [measure_sdiff hBC hB.nullMeasurableSet hBfin.ne]; exact tsub_le_tsub_right htC _)
  refine ⟨B ∪ A', hB.union hA'm, subset_union_left,
    union_subset (hBC.trans hCD) (hA'C.trans (sdiff_subset.trans hCD)), ?_⟩
  rw [measure_union (disjoint_sdiff_right.mono_right hA'C) hA'm, hA', add_tsub_cancel_of_le hBt]

/-- **Thesis, Proposition 3.24.** -/
theorem thesis_prop_3_24 [SigmaFinite μ] (hna : IsNonAtomic μ) {f : X → ℝ≥0∞} (hf : Measurable f)
    {t : ℝ} (ht : 0 ≤ t) (htX : ENNReal.ofReal t ≤ μ univ) :
    ∫⁻ s in Ioc 0 t, rearr μ f s =
      ⨆ (A : Set X) (_ : MeasurableSet A) (_ : μ A = ENNReal.ofReal t), ∫⁻ x in A, f x ∂μ := by
  set S := ⨆ (A : Set X) (_ : MeasurableSet A) (_ : μ A = ENNReal.ofReal t), ∫⁻ x in A, f x ∂μ
  apply le_antisymm
  swap
  · exact iSup_le fun A => iSup_le fun _ => iSup_le fun hA =>
      setLIntegral_le_lintegral_rearr_of_le hf ht hA.le
  have hS : ∀ A, MeasurableSet A → μ A = ENNReal.ofReal t → ∫⁻ x in A, f x ∂μ ≤ S :=
    fun A hAm hA => le_iSup_of_le A (le_iSup_of_le hAm (le_iSup_of_le hA le_rfl))
  set lam := rearr μ f t
  set B := {x | lam < f x}
  have hBm : MeasurableSet B := measurableSet_lt measurable_const hf
  have hb : μ B ≤ ENNReal.ofReal t := distrib_rearr_le f t
  have hbfin : μ B < ∞ := hb.trans_lt ENNReal.ofReal_lt_top
  -- for `s < λ`: a set of measure `t` between `B` and `{f > s}`
  have hA : ∀ s < lam, ∃ A, MeasurableSet A ∧ B ⊆ A ∧ A ⊆ {x | s < f x} ∧
      μ A = ENNReal.ofReal t := fun s hs =>
    exists_between_measure_eq hna hBm (measurableSet_lt measurable_const hf)
      (fun x (hx : lam < f x) => hs.trans hx) ENNReal.ofReal_ne_top hb
      ((lt_rearr_iff f t s).1 hs).le
  rcases eq_or_ne lam ∞ with hlam | hlam
  · -- `λ = ∞`: `S = ∞` unless `t = 0`
    rcases ht.eq_or_lt with rfl | htpos
    · simp
    have htp : (0 : ℝ≥0∞) < ENNReal.ofReal t := by simpa using htpos
    have hbound : ∀ n : ℕ, (n : ℝ≥0∞) * ENNReal.ofReal t ≤ S := by
      intro n
      obtain ⟨A, hAm, -, hAs, hAt⟩ := hA n (by rw [hlam]; exact ENNReal.natCast_lt_top n)
      refine le_trans ?_ (hS A hAm hAt)
      rw [← hAt, ← setLIntegral_const]
      exact setLIntegral_mono' hAm fun x hx => (hAs hx).le
    have hlim : Tendsto (fun n : ℕ => (n : ℝ≥0∞) * ENNReal.ofReal t) atTop
        (𝓝 (∞ * ENNReal.ofReal t)) :=
      ENNReal.Tendsto.mul_const ENNReal.tendsto_nat_nhds_top (Or.inl ENNReal.top_ne_zero)
    have := le_of_tendsto' hlim hbound
    rw [ENNReal.top_mul htp.ne', top_le_iff] at this
    rw [this]; exact le_top
  -- `λ < ∞`: the truncation formula at `λ`
  set K := ∫⁻ x in B, f x ∂μ
  set δ := ENNReal.ofReal t - μ B
  have hval : ∫⁻ x, (f x - lam) ∂μ + ENNReal.ofReal t * lam = K + lam * δ := by
    have hsupp : ∫⁻ x, (f x - lam) ∂μ = ∫⁻ x in B, (f x - lam) ∂μ := by
      rw [← lintegral_indicator hBm]
      congr 1; funext x
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, tsub_eq_zero_of_le (not_lt.1 hx)]
    have hK : ∫⁻ x in B, (f x - lam) ∂μ + lam * μ B = K := by
      rw [← setLIntegral_const, ← lintegral_add_right' _ aemeasurable_const]
      refine setLIntegral_congr_fun hBm fun x hx => tsub_add_cancel_of_le (le_of_lt hx)
    have ht' : ENNReal.ofReal t = μ B + δ := (add_tsub_cancel_of_le hb).symm
    rw [hsupp, ht', mul_comm, mul_add, ← add_assoc, hK]
  have hstep : ∀ s < lam, K + s * δ ≤ S := by
    intro s hs
    obtain ⟨A, hAm, hBA, hAs, hAt⟩ := hA s hs
    refine le_trans ?_ (hS A hAm hAt)
    have h := setLIntegral_add_le_of_subset (μ := μ) (f := f) hBm hAm hBA (fun x hx => hAs hx)
    rwa [measure_sdiff hBA hBm.nullMeasurableSet hbfin.ne, hAt] at h
  have hKS : K + lam * δ ≤ S := by
    rcases eq_or_ne lam 0 with hl0 | hl0
    · rw [hl0, zero_mul, add_zero]
      -- a set of measure `t` containing `B`
      obtain ⟨A, hAm, hBA, -, hAt⟩ := exists_between_measure_eq hna hBm MeasurableSet.univ
        (subset_univ B) ENNReal.ofReal_ne_top hb htX
      exact (lintegral_mono_set hBA).trans (hS A hAm hAt)
    rcases eq_or_ne S ∞ with hSt | hSt
    · rw [hSt]; exact le_top
    have hK0 : K ≤ S := by simpa using hstep 0 (pos_iff_ne_zero.2 hl0)
    have hKtop : K ≠ ∞ := (hK0.trans_lt hSt.lt_top).ne
    suffices h : δ * lam ≤ S - K by
      rw [mul_comm]; exact add_le_of_le_tsub_left_of_le hK0 h
    refine ENNReal.mul_le_of_forall_lt fun s hs => ?_
    refine AddLECancellable.le_tsub_of_add_le_left (ENNReal.cancel_of_ne hKtop) ?_
    rw [mul_comm]; exact hstep s hs
  calc ∫⁻ s in Ioc 0 t, rearr μ f s ≤ ∫⁻ x, (f x - lam) ∂μ + ENNReal.ofReal t * lam := by
        rw [lintegral_Ioc_rearr_eq_iInf (μ := μ) hf ht]; exact iInf_le _ lam
    _ = K + lam * δ := hval
    _ ≤ S := hKS

end GM
