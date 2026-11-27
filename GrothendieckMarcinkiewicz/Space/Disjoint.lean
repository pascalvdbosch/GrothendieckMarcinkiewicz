import GrothendieckMarcinkiewicz.Space.Interpolation

/-!
# Disjoint sums in the Marcinkiewicz norm

The estimate behind thesis Theorem 5.1 and Lemma 3.27: if `u`, `v ≥ 0` are disjoint and
`∫₀ˢ u* ≤ ψ(s)`, `∫₀ˢ v* ≤ ψ(s)` for all `s`, then `∫₀ᵗ (u+v)* ≤ 2 ψ(t/2)`.

The thesis proves the submajorization `u + v ≺ D₂ψ'` on `(0, ∞)` with Lebesgue measure through
non-atomic resonance (Proposition 3.24). Here the bound is obtained on an arbitrary s-finite
measure space from the truncation formula at the level `λ` of a supergradient of `ψ` at `t/2`,
together with the Legendre-type bound `∫ (u - λ)⁺ ≤ ψ(a) - λ a` (`lintegral_tsub_le_legendre`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GM

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {ψ : ℝ → ℝ}

/-- A concave gauge has a nonnegative supergradient at every `a > 0`. -/
theorem IsGauge.exists_supergradient (hψ : IsGauge ψ) {a : ℝ} (ha : 0 < a) :
    ∃ l ≥ 0, ∀ s > 0, ψ s ≤ ψ a + l * (s - a) := by
  set S := (fun y => (ψ y - ψ a) / (y - a)) '' Ioi a
  have hbdd : BddAbove S := by
    refine ⟨(ψ a - ψ (a / 2)) / (a - a / 2), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hψ.concave.slope_anti_adjacent (show (0:ℝ) < a / 2 by positivity)
      (show (0:ℝ) < y from lt_trans ha hy) (by linarith) hy
  have hne : S.Nonempty := ⟨_, a + 1, show a < a + 1 by linarith, rfl⟩
  refine ⟨sSup S, ?_, fun s hs => ?_⟩
  · refine le_trans ?_ (le_csSup hbdd ⟨a + 1, show a < a + 1 by linarith, rfl⟩)
    exact div_nonneg (sub_nonneg.2 (hψ.mono ha (by linarith))) (by linarith)
  rcases lt_trichotomy s a with hsa | rfl | hsa
  · -- left of `a`: the supremum of right slopes is at most the slope from `s`
    have hle : sSup S ≤ (ψ a - ψ s) / (a - s) := by
      refine csSup_le hne ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hψ.concave.slope_anti_adjacent (show (0:ℝ) < s from hs)
        (show (0:ℝ) < y from lt_trans ha hy) hsa hy
    rw [le_div_iff₀ (by linarith)] at hle
    nlinarith
  · simp
  · have hle : (ψ s - ψ a) / (s - a) ≤ sSup S := le_csSup hbdd ⟨s, hsa, rfl⟩
    rw [div_le_iff₀ (by linarith)] at hle
    linarith

/-- `∫_{(0,∞)} f = sup_n ∫_{(0,n]} f`. -/
theorem lintegral_Ioi_eq_iSup_Ioc (f : ℝ → ℝ≥0∞) :
    ∫⁻ r in Ioi (0 : ℝ), f r = ⨆ n : ℕ, ∫⁻ r in Ioc 0 (n : ℝ), f r := by
  have hU : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc 0 (n : ℝ) := by
    ext r
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    constructor
    · intro hr
      obtain ⟨n, hn⟩ := exists_nat_ge r
      exact ⟨n, hr, hn⟩
    · rintro ⟨n, hr, -⟩; exact hr
  rw [hU, setLIntegral_iUnion_of_directed _ (Monotone.directed_le fun m n hmn =>
    Ioc_subset_Ioc le_rfl (by exact_mod_cast hmn))]

/-- **Legendre-type bound.** If `∫₀ˢ u* ≤ ψ(s)` for all `s > 0` and `l` is a supergradient of
`ψ` at `a`, then `∫ (u - l)⁺ dμ ≤ ψ(a) - l a`. -/
theorem lintegral_tsub_le_legendre [SFinite μ] {u : X → ℝ≥0∞}
    (hu : Measurable u) (hbound : ∀ s > 0, ∫⁻ r in Ioc 0 s, rearr μ u r ≤ ENNReal.ofReal (ψ s))
    {a l : ℝ} (hl : 0 ≤ l) (hsup : ∀ s > 0, ψ s ≤ ψ a + l * (s - a)) :
    ∫⁻ x, (u x - ENNReal.ofReal l) ∂μ ≤ ENNReal.ofReal (ψ a - l * a) := by
  set c := ENNReal.ofReal l
  rw [← lintegral_tsub_rearr hu, lintegral_Ioi_eq_iSup_Ioc]
  refine iSup_le fun n => ?_
  set d := distrib μ u c
  set m : ℝ := (min (ENNReal.ofReal n) d).toReal
  have hmn : m ≤ n := by
    have : min (ENNReal.ofReal n) d ≤ ENNReal.ofReal n := min_le_left _ _
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top this
    rwa [ENNReal.toReal_ofReal (Nat.cast_nonneg n)] at this
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hmfin : min (ENNReal.ofReal n) d ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (min_le_left _ _)
  -- beyond `m` the integrand vanishes
  have hzero : ∀ r ∈ Ioc m (n : ℝ), rearr μ u r - c = 0 := by
    intro r hr
    apply tsub_eq_zero_of_le
    rw [rearr_le_iff]
    have h1 : ENNReal.ofReal m < ENNReal.ofReal r :=
      (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hm0 hr.1)).2 hr.1
    rw [ENNReal.ofReal_toReal hmfin] at h1
    rcases min_choice (ENNReal.ofReal n) d with h | h
    · rw [h] at h1
      exact absurd (ENNReal.ofReal_le_ofReal hr.2) (not_le.2 h1)
    · rw [h] at h1; exact h1.le
  -- below `m` the rearrangement exceeds `c`
  have hbig : ∀ r ∈ Ioo 0 m, c ≤ rearr μ u r := by
    intro r hr
    refine (lt_rearr_iff u r c).2 ?_ |>.le
    have h1 : ENNReal.ofReal r < ENNReal.ofReal m :=
      (ENNReal.ofReal_lt_ofReal_iff (lt_trans hr.1 hr.2)).2 hr.2
    rw [ENNReal.ofReal_toReal hmfin] at h1
    exact lt_of_lt_of_le h1 (min_le_right _ _)
  have hsplit : ∫⁻ r in Ioc 0 (n : ℝ), (rearr μ u r - c) = ∫⁻ r in Ioc 0 m, (rearr μ u r - c) := by
    rw [← Ioc_union_Ioc_eq_Ioc hm0 hmn, lintegral_union measurableSet_Ioc
      (Ioc_disjoint_Ioc_of_le le_rfl), setLIntegral_congr_fun measurableSet_Ioc hzero]
    simp
  rw [hsplit]
  rcases hm0.eq_or_lt with hm | hm
  · rw [← hm, Ioc_self, Measure.restrict_empty, lintegral_zero_measure]; exact bot_le
  -- `∫₀ᵐ (u* - c) + c m ≤ ∫₀ᵐ u* ≤ ψ(m)`
  have hae : ∀ᵐ r ∂(volume.restrict (Ioc 0 m)), rearr μ u r - c + c ≤ rearr μ u r := by
    have hm1 : ∀ᵐ r ∂(volume : Measure ℝ), r ∉ ({m} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hm1] with r hr hrm
    have hrm' : r < m := lt_of_le_of_ne hr.2 (by simpa using hrm)
    exact (tsub_add_cancel_of_le (hbig r ⟨hr.1, hrm'⟩)).le
  have hsum : (∫⁻ r in Ioc 0 m, (rearr μ u r - c)) + ENNReal.ofReal (l * m) ≤
      ENNReal.ofReal (ψ m) := by
    calc (∫⁻ r in Ioc 0 m, (rearr μ u r - c)) + ENNReal.ofReal (l * m)
        = ∫⁻ r in Ioc 0 m, (rearr μ u r - c + c) := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioc,
            sub_zero, ENNReal.ofReal_mul hl]
      _ ≤ ∫⁻ r in Ioc 0 m, rearr μ u r := lintegral_mono_ae hae
      _ ≤ ENNReal.ofReal (ψ m) := hbound m hm
  have hle : ∫⁻ r in Ioc 0 m, (rearr μ u r - c) ≤ ENNReal.ofReal (ψ m) - ENNReal.ofReal (l * m) :=
    ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hsum
  refine hle.trans ?_
  rw [← ENNReal.ofReal_sub _ (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have := hsup m hm; linarith

/-- The value of the supergradient line at `0` is nonnegative: `ψ(a) - l a ≥ 0`. -/
theorem IsGauge.sub_mul_nonneg_of_supergradient (hψ : IsGauge ψ) {a l : ℝ}
    (hsup : ∀ s > 0, ψ s ≤ ψ a + l * (s - a)) (hl : 0 ≤ l) (ha : 0 < a) : 0 ≤ ψ a - l * a := by
  by_contra hneg
  push Not at hneg
  have hlpos : 0 < l := by
    rcases hl.eq_or_lt with h | h
    · rw [← h] at hneg; have := hψ.pos ha; linarith
    · exact h
  set s := (-(ψ a - l * a)) / (2 * l)
  have hs : 0 < s := div_pos (by linarith) (by linarith)
  have h1 := hsup s hs
  have h2 := hψ.pos hs
  have e : l * s = -(ψ a - l * a) / 2 := by simp only [s]; field_simp
  nlinarith

/-- **Disjoint sums** (thesis Lemma 3.27 and the estimate in Theorem 5.1, on an arbitrary
s-finite measure space): if `u`, `v` are a.e. disjoint and `∫₀ˢ u*`, `∫₀ˢ v* ≤ ψ(s)` for all
`s`, then `∫₀ᵗ (u+v)* ≤ 2 ψ(t/2)`. -/
theorem lintegral_rearr_add_le_of_disjoint [SFinite μ] (hψ : IsGauge ψ) {u v : X → ℝ≥0∞}
    (hu : Measurable u) (hv : Measurable v) (hdis : ∀ᵐ x ∂μ, u x = 0 ∨ v x = 0)
    (hbu : ∀ s > 0, ∫⁻ r in Ioc 0 s, rearr μ u r ≤ ENNReal.ofReal (ψ s))
    (hbv : ∀ s > 0, ∫⁻ r in Ioc 0 s, rearr μ v r ≤ ENNReal.ofReal (ψ s)) {t : ℝ} (ht : 0 < t) :
    ∫⁻ r in Ioc 0 t, rearr μ (u + v) r ≤ ENNReal.ofReal (2 * ψ (t / 2)) := by
  obtain ⟨l, hl, hsup⟩ := hψ.exists_supergradient (half_pos ht)
  have h0 := hψ.sub_mul_nonneg_of_supergradient hsup hl (half_pos ht)
  rw [lintegral_Ioc_rearr_eq_iInf (hu.add hv) ht.le]
  refine iInf_le_of_le (ENNReal.ofReal l) ?_
  have hsplit : ∫⁻ x, ((u + v) x - ENNReal.ofReal l) ∂μ =
      ∫⁻ x, ((u x - ENNReal.ofReal l) + (v x - ENNReal.ofReal l)) ∂μ := by
    refine lintegral_congr_ae (hdis.mono fun x hx => ?_)
    rcases hx with h | h <;> simp [h]
  rw [hsplit, lintegral_add_left (hu.sub_const _)]
  have hU := lintegral_tsub_le_legendre hu hbu hl hsup
  have hV := lintegral_tsub_le_legendre hv hbv hl hsup
  calc (∫⁻ x, (u x - ENNReal.ofReal l) ∂μ) + (∫⁻ x, (v x - ENNReal.ofReal l) ∂μ) +
        ENNReal.ofReal t * ENNReal.ofReal l
      ≤ ENNReal.ofReal (ψ (t / 2) - l * (t / 2)) + ENNReal.ofReal (ψ (t / 2) - l * (t / 2)) +
        ENNReal.ofReal t * ENNReal.ofReal l := by gcongr
    _ = ENNReal.ofReal (2 * ψ (t / 2)) := by
        rw [← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_add h0 h0,
          ← ENNReal.ofReal_add (add_nonneg h0 h0) (mul_nonneg ht.le hl)]
        congr 1; ring

theorem IsGauge.const_mul (hψ : IsGauge ψ) {M : ℝ} (hM : 0 < M) : IsGauge fun t => M * ψ t :=
  ⟨fun _ ht => mul_pos hM (hψ.pos ht), hψ.concave.smul hM.le⟩

namespace MSp

variable [SFinite μ]

theorem lintegral_rearr_le_norm_mul (f : MSp μ ψ) {s : ℝ} (hψs : 0 < ψ s) (hs : 0 < s) :
    ∫⁻ r in Ioc 0 s, rearr μ (fun x => ‖(f : X →ₘ[μ] ℝ) x‖ₑ) r ≤
      ENNReal.ofReal (‖f‖ * ψ s) := by
  have h := le_marcNorm (μ := μ) (ψ := ψ) (fun x => ‖(f : X →ₘ[μ] ℝ) x‖ₑ) hs
  have h' : (ENNReal.ofReal (ψ s))⁻¹ * ∫⁻ r in Ioc 0 s,
      rearr μ (fun x => ‖(f : X →ₘ[μ] ℝ) x‖ₑ) r ≤ ENNReal.ofReal ‖f‖ := by
    rw [ofReal_norm]; exact h
  rw [ENNReal.inv_mul_le_iff (by simpa using hψs) ENNReal.ofReal_ne_top] at h'
  rw [ENNReal.ofReal_mul (norm_nonneg f), mul_comm]
  exact h'

theorem ae_disjoint_of_lDisjoint {u v : MSp μ ψ} (h : LDisjoint u v) :
    ∀ᵐ x ∂μ, (u : X →ₘ[μ] ℝ) x = 0 ∨ (v : X →ₘ[μ] ℝ) x = 0 := by
  have hc : ((|u| ⊓ |v| : MSp μ ψ) : X →ₘ[μ] ℝ) = 0 := by rw [h]; rfl
  rw [coe_inf, coe_abs, coe_abs, AEEqFun.ext_iff] at hc
  filter_upwards [hc, AEEqFun.coeFn_inf |(u : X →ₘ[μ] ℝ)| |(v : X →ₘ[μ] ℝ)|,
    AEEqFun.coeFn_abs (u : X →ₘ[μ] ℝ), AEEqFun.coeFn_abs (v : X →ₘ[μ] ℝ),
    AEEqFun.coeFn_zero (μ := μ) (β := ℝ)] with x h1 h2 h3 h4 h5
  rw [h2, h5, h3, h4] at h1
  simp only [Pi.zero_apply] at h1
  rcases min_choice |(u : X →ₘ[μ] ℝ) x| |(v : X →ₘ[μ] ℝ) x| with h | h
  · left; rw [h] at h1; exact abs_eq_zero.1 h1
  · right; rw [h] at h1; exact abs_eq_zero.1 h1

/-- **Quasi-uniform convexity of `M_ψ` on disjoint elements** (thesis Theorem 5.1, proof):
under `α ψ(t/2) ≤ ψ(t)`, disjoint `u`, `v` satisfy `‖u + v‖ ≤ (2/α) max(‖u‖, ‖v‖)`. -/
theorem norm_add_le_of_disjoint (hψ : IsGauge ψ) {α : ℝ} (hα : 0 < α)
    (hgap : ∀ t > 0, α * ψ (t / 2) ≤ ψ t) {u v : MSp μ ψ} (hdis : LDisjoint u v) :
    ‖u + v‖ ≤ 2 / α * max ‖u‖ ‖v‖ := by
  set M := max ‖u‖ ‖v‖
  rcases (le_max_of_le_left (norm_nonneg u) : 0 ≤ M).eq_or_lt with hM | hM
  · have hu : u = 0 := norm_eq_zero.1 (le_antisymm (hM ▸ le_max_left _ _) (norm_nonneg _))
    have hv : v = 0 := norm_eq_zero.1 (le_antisymm (hM ▸ le_max_right _ _) (norm_nonneg _))
    simp only [hu, hv, add_zero, norm_zero]
    exact mul_nonneg (by positivity) (le_max_of_le_left (norm_nonneg _))
  set U : X → ℝ≥0∞ := fun x => ‖(u : X →ₘ[μ] ℝ) x‖ₑ
  set V : X → ℝ≥0∞ := fun x => ‖(v : X →ₘ[μ] ℝ) x‖ₑ
  have hUm : AEMeasurable U μ := (u : X →ₘ[μ] ℝ).aestronglyMeasurable.eNorm
  have hVm : AEMeasurable V μ := (v : X →ₘ[μ] ℝ).aestronglyMeasurable.eNorm
  have hψM := hψ.const_mul hM
  have hbound : ∀ (f : MSp μ ψ), ‖f‖ ≤ M → ∀ (F : X → ℝ≥0∞),
      F =ᵐ[μ] (fun x => ‖(f : X →ₘ[μ] ℝ) x‖ₑ) →
      ∀ s > 0, ∫⁻ r in Ioc 0 s, rearr μ F r ≤ ENNReal.ofReal (M * ψ s) := by
    intro f hf F hF s hs
    rw [rearr_congr_ae hF]
    refine (lintegral_rearr_le_norm_mul f (hψ.pos hs) hs).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right hf (hψ.pos hs).le
  have hdisae : ∀ᵐ x ∂μ, hUm.mk U x = 0 ∨ hVm.mk V x = 0 := by
    filter_upwards [ae_disjoint_of_lDisjoint hdis, hUm.ae_eq_mk, hVm.ae_eq_mk] with x hx h1 h2
    rcases hx with h | h
    · left; rw [← h1]; simp [U, h]
    · right; rw [← h2]; simp [V, h]
  have hkey : ∀ t > 0, ∫⁻ r in Ioc 0 t, rearr μ (hUm.mk U + hVm.mk V) r ≤
      ENNReal.ofReal (2 * (M * ψ (t / 2))) := fun t ht =>
    lintegral_rearr_add_le_of_disjoint hψM hUm.measurable_mk hVm.measurable_mk hdisae
      (hbound u (le_max_left _ _) _ hUm.ae_eq_mk.symm)
      (hbound v (le_max_right _ _) _ hVm.ae_eq_mk.symm) ht
  have hle : mnorm μ ψ ((u : X →ₘ[μ] ℝ) + v) ≤ ENNReal.ofReal (2 / α * M) := by
    calc mnorm μ ψ ((u : X →ₘ[μ] ℝ) + v) ≤ marcNorm μ ψ (hUm.mk U + hVm.mk V) := by
          refine marcNorm_mono_ae ?_
          filter_upwards [AEEqFun.coeFn_add (u : X →ₘ[μ] ℝ) v, hUm.ae_eq_mk, hVm.ae_eq_mk]
            with x h1 h2 h3
          rw [h1, Pi.add_apply, Pi.add_apply, ← h2, ← h3]
          exact eNorm_add_le _ _
      _ ≤ ENNReal.ofReal (2 / α * M) := by
          refine iSup₂_le fun t ht => ?_
          have hψt := hψ.pos ht
          calc (ENNReal.ofReal (ψ t))⁻¹ * ∫⁻ r in Ioc 0 t, rearr μ (hUm.mk U + hVm.mk V) r
              ≤ (ENNReal.ofReal (ψ t))⁻¹ * ENNReal.ofReal (2 * (M * ψ (t / 2))) := by
                gcongr; exact hkey t ht
            _ = ENNReal.ofReal (2 * (M * ψ (t / 2)) / ψ t) := by
                rw [ENNReal.ofReal_div_of_pos hψt, ENNReal.div_eq_inv_mul]
            _ ≤ ENNReal.ofReal (2 / α * M) := by
                apply ENNReal.ofReal_le_ofReal
                rw [div_le_iff₀ hψt]
                have := hgap t ht
                have h2 : 2 * (M * ψ (t / 2)) = 2 / α * M * (α * ψ (t / 2)) := by
                  field_simp
                rw [h2]
                exact mul_le_mul_of_nonneg_left this (by positivity)
  rw [norm_def, Submodule.coe_add]
  calc (mnorm μ ψ ((u : X →ₘ[μ] ℝ) + v)).toReal ≤ (ENNReal.ofReal (2 / α * M)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = 2 / α * M := ENNReal.toReal_ofReal (by positivity)

end MSp

end GM
