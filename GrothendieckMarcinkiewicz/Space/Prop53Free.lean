import GrothendieckMarcinkiewicz.Space.NecessityZero
import GrothendieckMarcinkiewicz.Space.Prop53

/-!
# Proposition 5.3 without symmetric functionals

**Thesis, Proposition 5.3 and Theorem 5.5 (ii), necessity**, self-contained. If bounded
disjoint sequences in `M_ψ(0, ∞)` are weakly null, then (20) holds.

Proof. By Lemma 5.2, `ψ(0+) = 0`. The profile `P` of `ψ` on all of `(0, ∞)` (the slope of `ψ`
on each dyadic cell `(2^k, 2^{k+1}]`, `k ∈ ℤ`) is a decreasing stand-in for `ψ'` with
`∫₀ᵗ P ≤ 2ψ(t)` and `∫₀^τ P ≥ ψ(τ)/2` for every `t, τ > 0`, so `‖P‖ ≤ 2`. Let `vₙ` be disjoint
copies of `P` with the same rearrangement (isomorphism theorem). If (20) fails, for every `N`
there is `τ > 0` with `ψ(Nτ) ≤ 2ψ(τ)`. For a convex combination `g` of `N` copies, the
superadditivity `∑ ∫₀^τ hₙ* ≤ ∫₀^{Nτ} (∑ hₙ)*` for disjoint `hₙ` (from the truncation formula)
gives `‖g‖ ≥ (ψ(τ)/2)/ψ(Nτ) ≥ 1/4`, and Hahn–Banach separation shows that `(vₙ)` is not weakly
null.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GM

variable {ψ : ℝ → ℝ}

/-! ### The profile on `(0, ∞)` -/

theorem cell_pow_shift (K d m : ℕ) : cell ((2:ℝ) ^ (K + d)) (m + d) = cell ((2:ℝ) ^ K) m := by
  unfold cell
  have h1 : (2:ℝ) ^ (K + d) / 2 ^ (m + d + 1) = 2 ^ K / 2 ^ (m + 1) := by
    rw [pow_add, show m + d + 1 = (m + 1) + d by ring, pow_add]; field_simp
  have h2 : (2:ℝ) ^ (K + d) / 2 ^ (m + d) = 2 ^ K / 2 ^ m := by
    rw [pow_add, pow_add]; field_simp
  rw [h1, h2]

theorem cslope_pow_shift (K d m : ℕ) :
    cslope ψ ((2:ℝ) ^ (K + d)) (m + d) = cslope ψ ((2:ℝ) ^ K) m := by
  unfold cslope
  have h1 : (2:ℝ) ^ (K + d) / 2 ^ (m + d + 1) = 2 ^ K / 2 ^ (m + 1) := by
    rw [pow_add, show m + d + 1 = (m + 1) + d by ring, pow_add]; field_simp
  have h2 : (2:ℝ) ^ (K + d) / 2 ^ (m + d) = 2 ^ K / 2 ^ m := by
    rw [pow_add, pow_add]; field_simp
  rw [h1, h2]

/-- Profiles at scales `2^K ≤ 2^{K'}` agree on `(0, 2^K]`. -/
theorem prof_pow_eq {K K' : ℕ} (hKK' : K ≤ K') {x : ℝ} (hx : x ∈ Ioc 0 ((2:ℝ) ^ K)) :
    prof ψ ((2:ℝ) ^ K') x = prof ψ ((2:ℝ) ^ K) x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hKK'
  obtain ⟨m, hm⟩ := exists_cell (by positivity) hx
  have hm' : x ∈ cell ((2:ℝ) ^ (K + d)) (m + d) := by rw [cell_pow_shift]; exact hm
  rw [prof_of_mem_cell (by positivity) hm', prof_of_mem_cell (by positivity) hm,
    cslope_pow_shift]

/-- The profile of `ψ` on `(0, ∞)`. -/
noncomputable def profZ (ψ : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ := ⨆ K : ℕ, prof ψ ((2:ℝ) ^ K) x

theorem exists_pow_ge (x : ℝ) : ∃ K : ℕ, x ≤ (2:ℝ) ^ K := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt x one_lt_two
  exact ⟨K, hK.le⟩

theorem profZ_eq {K : ℕ} {x : ℝ} (hx : x ∈ Ioc 0 ((2:ℝ) ^ K)) :
    profZ ψ x = prof ψ ((2:ℝ) ^ K) x := by
  apply le_antisymm
  · refine iSup_le fun K' => ?_
    rcases le_total K K' with h | h
    · rw [prof_pow_eq h hx]
    · by_cases hx' : x ≤ (2:ℝ) ^ K'
      · rw [← prof_pow_eq h ⟨hx.1, hx'⟩]
      · rw [prof_of_notMem (by positivity) fun h' => hx' h'.2]; exact bot_le
  · exact le_iSup (fun K' => prof ψ ((2:ℝ) ^ K') x) K

theorem profZ_of_nonpos {x : ℝ} (hx : x ≤ 0) : profZ ψ x = 0 := by
  unfold profZ
  exact ENNReal.iSup_eq_zero.2 fun K => prof_of_notMem (by positivity) fun h => absurd h.1
    (not_lt.2 hx)

theorem measurable_profZ : Measurable (profZ ψ) :=
  Measurable.iSup fun _ => measurable_prof

theorem profZ_lt_top (x : ℝ) : profZ ψ x < ∞ := by
  rcases le_or_gt x 0 with hx | hx
  · rw [profZ_of_nonpos hx]; exact ENNReal.zero_lt_top
  obtain ⟨K, hK⟩ := exists_pow_ge x
  rw [profZ_eq ⟨hx, hK⟩]
  have h2 : (0:ℝ) < 2 ^ K := by positivity
  obtain ⟨m, hm⟩ := exists_cell h2 ⟨hx, hK⟩
  rw [prof_of_mem_cell h2 hm]; exact ENNReal.ofReal_lt_top

theorem profZ_anti (hψ : IsGauge ψ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    profZ ψ y ≤ profZ ψ x := by
  obtain ⟨K, hK⟩ := exists_pow_ge y
  rw [profZ_eq ⟨lt_of_lt_of_le hx hxy, hK⟩, profZ_eq ⟨hx, hxy.trans hK⟩]
  exact prof_anti hψ (by positivity) hx hxy

theorem setLIntegral_profZ {t : ℝ} (ht : 0 < t) : ∃ K : ℕ, t ≤ (2:ℝ) ^ K ∧
    ∫⁻ x in Ioc 0 t, profZ ψ x = ∫⁻ x in Ioc 0 t, prof ψ ((2:ℝ) ^ K) x := by
  obtain ⟨K, hK⟩ := exists_pow_ge t
  exact ⟨K, hK, setLIntegral_congr_fun measurableSet_Ioc fun x hx =>
    profZ_eq ⟨hx.1, hx.2.trans hK⟩⟩

theorem lintegral_profZ_le (hψ : IsGauge ψ) (h0 : Tendsto ψ (𝓝[>] 0) (𝓝 0)) {t : ℝ}
    (ht : 0 < t) : ∫⁻ x in Ioc 0 t, profZ ψ x ≤ ENNReal.ofReal (2 * ψ t) := by
  obtain ⟨K, -, h⟩ := setLIntegral_profZ (ψ := ψ) ht
  rw [h]; exact lintegral_prof_le hψ (by positivity) h0 ht

theorem le_lintegral_profZ (hψ : IsGauge ψ) (h0 : Tendsto ψ (𝓝[>] 0) (𝓝 0)) {τ : ℝ}
    (hτ : 0 < τ) : ENNReal.ofReal (ψ τ / 2) ≤ ∫⁻ x in Ioc 0 τ, profZ ψ x := by
  obtain ⟨K, hK, h⟩ := setLIntegral_profZ (ψ := ψ) hτ
  rw [h]; exact le_lintegral_prof hψ (by positivity) h0 hτ hK

theorem rearr_profZ_le (hψ : IsGauge ψ) {t : ℝ} (ht : 0 < t) :
    rearr (μγ ∞) (profZ ψ) t ≤ profZ ψ t := by
  rw [rearr_le_iff]
  unfold distrib
  rw [Measure.restrict_apply' (measurableSet_Iγ ∞)]
  calc volume ({x | profZ ψ t < profZ ψ x} ∩ Iγ ∞) ≤ volume (Ioo 0 t) := by
        refine measure_mono fun x ⟨hx, hxI⟩ => ⟨hxI.2, ?_⟩
        by_contra h; push Not at h
        exact absurd hx (not_lt.2 (profZ_anti hψ ht h))
    _ = ENNReal.ofReal t := by rw [Real.volume_Ioo, sub_zero]

theorem marcNorm_profZ_le (hψ : IsGauge ψ) (h0 : Tendsto ψ (𝓝[>] 0) (𝓝 0)) :
    marcNorm (μγ ∞) ψ (profZ ψ) ≤ 2 := by
  refine iSup₂_le fun t ht => ?_
  have hψt := hψ.pos ht
  calc (ENNReal.ofReal (ψ t))⁻¹ * ∫⁻ r in Ioc 0 t, rearr (μγ ∞) (profZ ψ) r
      ≤ (ENNReal.ofReal (ψ t))⁻¹ * ∫⁻ r in Ioc 0 t, profZ ψ r := by
        gcongr (ENNReal.ofReal (ψ t))⁻¹ * ?_
        exact setLIntegral_mono' measurableSet_Ioc fun r hr => rearr_profZ_le hψ hr.1
    _ ≤ (ENNReal.ofReal (ψ t))⁻¹ * ENNReal.ofReal (2 * ψ t) := by
        gcongr; exact lintegral_profZ_le hψ h0 ht
    _ = 2 := by
        rw [ENNReal.ofReal_mul (by norm_num), mul_comm (ENNReal.ofReal 2), ← mul_assoc,
          ENNReal.inv_mul_cancel (by simpa using hψt) ENNReal.ofReal_ne_top, one_mul]
        simp

/-! ### Superadditivity on disjoint families -/

/-- For a.e. disjoint `hₙ`, `∑ₙ ∫₀^τ hₙ* ≤ ∫₀^{Nτ} (∑ hₙ)*`. -/
theorem sum_lintegral_rearr_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    (F : Finset ℕ) (h : ℕ → X → ℝ≥0∞) (hm : ∀ n, Measurable (h n))
    (hdis : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ∀ᵐ x ∂μ, h i x = 0 ∨ h j x = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑ n ∈ F, ∫⁻ r in Ioc 0 τ, rearr μ (h n) r ≤
      ∫⁻ r in Ioc 0 (F.card * τ), rearr μ (fun x => ∑ n ∈ F, h n x) r := by
  have hsm : Measurable fun x => ∑ n ∈ F, h n x := Finset.measurable_sum F fun n _ => hm n
  rw [lintegral_Ioc_rearr_eq_iInf hsm (by positivity)]
  refine le_iInf fun c => ?_
  -- pointwise: at most one `hₙ x` is nonzero
  have hall : ∀ᵐ x ∂μ, ∀ i ∈ F, ∀ j ∈ F, i ≠ j → h i x = 0 ∨ h j x = 0 := by
    have : ∀ᵐ x ∂μ, ∀ p : F × F, p.1 ≠ p.2 → h p.1 x = 0 ∨ h p.2 x = 0 := by
      rw [ae_all_iff]; intro p
      by_cases hp : p.1 = p.2
      · exact Eventually.of_forall fun x h' => absurd hp h'
      · filter_upwards [hdis p.1 p.1.2 p.2 p.2.2 (fun h' => hp (Subtype.ext h'))] with x hx
        exact fun _ => hx
    filter_upwards [this] with x hx i hi j hj hij
    exact hx (⟨i, hi⟩, ⟨j, hj⟩) (fun h' => hij (congrArg Subtype.val h'))
  have hsplit : ∀ᵐ x ∂μ, (∑ n ∈ F, h n x) - c = ∑ n ∈ F, (h n x - c) := by
    filter_upwards [hall] with x hx
    by_cases hz : ∃ i ∈ F, h i x ≠ 0
    · obtain ⟨i, hi, hix⟩ := hz
      have hzero : ∀ j ∈ F, j ≠ i → h j x = 0 := fun j hj hji =>
        (hx j hj i hi hji).resolve_right hix
      rw [Finset.sum_eq_single i (fun j hj hji => hzero j hj hji) (fun h' => absurd hi h'),
        Finset.sum_eq_single i (fun j hj hji => by rw [hzero j hj hji, zero_tsub])
          (fun h' => absurd hi h')]
    · push Not at hz
      rw [Finset.sum_eq_zero hz, zero_tsub]
      exact (Finset.sum_eq_zero fun j hj => by rw [hz j hj, zero_tsub]).symm
  rw [lintegral_congr_ae hsplit, lintegral_finsetSum F fun n _ => (hm n).sub_const c,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
  rw [show (F.card : ℝ≥0∞) * (ENNReal.ofReal τ * c) = ∑ _n ∈ F, ENNReal.ofReal τ * c by
    rw [Finset.sum_const, nsmul_eq_mul], ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [lintegral_Ioc_rearr_eq_iInf (hm n) hτ]
  exact iInf_le _ c

/-! ### The argument -/

/-- If (20) fails, every `N` has a scale `τ > 0` with `ψ(Nτ) ≤ 2ψ(τ)`. -/
theorem exists_flat_scale' (hψ : IsGauge ψ) (hgap : ¬ ∃ s > 1, LowerGap ψ s) {N : ℕ}
    (hN : 1 ≤ N) : ∃ τ, 0 < τ ∧ ψ (N * τ) ≤ 2 * ψ τ := by
  rcases le_or_gt N 2 with hN2 | hN2
  · refine ⟨1, one_pos, ?_⟩
    have h1 : (N : ℝ) * 1 ≤ 2 * 1 := by
      have : (N : ℝ) ≤ 2 := by exact_mod_cast hN2
      linarith
    have h0 : (0:ℝ) < N * 1 := by rw [mul_one]; exact_mod_cast hN
    exact (hψ.mono h0 h1).trans (hψ.two_mul_le one_pos)
  have hN' : (2:ℝ) < N := by exact_mod_cast hN2
  have hNpos : (0:ℝ) < N := by linarith
  have hα : (1:ℝ) < 1 + 1 / N := by
    have : (0:ℝ) < 1 / N := by positivity
    linarith
  obtain ⟨τ, hτ, hτd⟩ : ∃ τ > 0, ψ (2 * τ) < (1 + 1 / N) * ψ τ := by
    by_contra h
    push Not at h
    exact hgap ⟨2, one_lt_two, 1 + 1 / N, hα, fun t ht => h t ht⟩
  refine ⟨τ, hτ, ?_⟩
  have hψτ := hψ.pos hτ
  have hsec := hψ.secant one_lt_two hN' hτ
  have : (N - 1) / (2 - 1 : ℝ) = N - 1 := by norm_num
  rw [this] at hsec
  have h1 : ψ (2 * τ) - ψ τ ≤ ψ τ / N := by
    have : (1 + 1 / N) * ψ τ = ψ τ + ψ τ / N := by ring
    linarith
  have h2 : (ψ (2 * τ) - ψ τ) * (N - 1) ≤ ψ τ / N * (N - 1) :=
    mul_le_mul_of_nonneg_right h1 (by linarith)
  have h3 : ψ τ / N * (N - 1) ≤ ψ τ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hNpos]; nlinarith
  linarith

/-- `ψ(0+) = 0` as a limit. -/
theorem tendsto_zero_of_small (hψ : IsGauge ψ) (hsmall : ∀ L > 0, ∃ t > 0, ψ t < L) :
    Tendsto ψ (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨t₀, ht₀, hψt₀⟩ := hsmall ε hε
  refine ⟨t₀, ht₀, fun t ht htd => ?_⟩
  have ht : (0:ℝ) < t := ht
  rw [Real.dist_eq, sub_zero] at htd ⊢
  rw [abs_of_pos (hψ.pos ht)]
  rw [abs_of_pos ht] at htd
  exact lt_of_le_of_lt (hψ.mono ht htd.le) hψt₀

variable (hψ : IsGauge ψ) (h0 : Tendsto ψ (𝓝[>] 0) (𝓝 0))
include hψ h0

/-- The profile as an element of `M_ψ(0, ∞)`. -/
noncomputable def profEl : MSp (μγ ∞) ψ :=
  ⟨AEEqFun.mk (fun x => (profZ ψ x).toReal) measurable_profZ.ennreal_toReal.aestronglyMeasurable,
    by
      show mnorm _ _ _ < ⊤
      refine lt_of_le_of_lt (le_of_eq ?_) (lt_of_le_of_lt (marcNorm_profZ_le hψ h0)
        ENNReal.ofNat_lt_top)
      refine marcNorm_congr_ae ((AEEqFun.coeFn_mk (fun x => (profZ ψ x).toReal)
        measurable_profZ.ennreal_toReal.aestronglyMeasurable).mono fun x hx => ?_)
      simp only [hx, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal (profZ_lt_top x).ne⟩

theorem coeFn_profEl : ⇑((profEl hψ h0 : MSp (μγ ∞) ψ) : ℝ →ₘ[μγ ∞] ℝ) =ᵐ[μγ ∞]
    fun x => (profZ ψ x).toReal := AEEqFun.coeFn_mk _ _

theorem enorm_profEl : (fun x => ‖((profEl hψ h0 : MSp (μγ ∞) ψ) : ℝ →ₘ[μγ ∞] ℝ) x‖ₑ) =ᵐ[μγ ∞]
    profZ ψ := (coeFn_profEl hψ h0).mono fun x hx => by
  simp only [hx, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal (profZ_lt_top x).ne

theorem norm_profEl_le : ‖profEl hψ h0‖ ≤ 2 := by
  rw [MSp.norm_def]
  have h : mnorm (μγ ∞) ψ ((profEl hψ h0 : MSp (μγ ∞) ψ) : ℝ →ₘ[μγ ∞] ℝ) ≤ 2 := by
    unfold mnorm; rw [marcNorm_congr_ae (enorm_profEl hψ h0)]; exact marcNorm_profZ_le hψ h0
  calc _ ≤ (2 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.ofNat_ne_top h
    _ = 2 := by simp

/-- `∫₀^τ |P|* ≥ ψ(τ)/2`. -/
theorem le_lintegral_rearr_profEl {τ : ℝ} (hτ : 0 < τ) :
    ENNReal.ofReal (ψ τ / 2) ≤ ∫⁻ r in Ioc 0 τ,
      rearr (μγ ∞) (fun x => ‖((profEl hψ h0 : MSp (μγ ∞) ψ) : ℝ →ₘ[μγ ∞] ℝ) x‖ₑ) r := by
  rw [rearr_congr_ae (enorm_profEl hψ h0)]
  have hsub : Ioc 0 τ ⊆ Iγ ∞ := fun x (hx : x ∈ Ioc 0 τ) =>
    (⟨ENNReal.ofReal_lt_top, hx.1⟩ : x ∈ Iγ ∞)
  have hS : (μγ ∞) (Ioc 0 τ) = ENNReal.ofReal τ := by
    rw [measure_restrict_Iγ hsub, Real.volume_Ioc, sub_zero]
  calc ENNReal.ofReal (ψ τ / 2) ≤ ∫⁻ x in Ioc 0 τ, profZ ψ x := le_lintegral_profZ hψ h0 hτ
    _ = ∫⁻ x in Ioc 0 τ, profZ ψ x ∂(μγ ∞) := by
        rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 hsub]
    _ ≤ ∫⁻ r in Ioc 0 ((μγ ∞) (Ioc 0 τ)).toReal, rearr (μγ ∞) (profZ ψ) r :=
        setLIntegral_le_lintegral_rearr measurable_profZ (by rw [hS]; exact ENNReal.ofReal_lt_top)
    _ = _ := by rw [hS, ENNReal.toReal_ofReal hτ.le]

omit h0 in
/-- **Proposition 5.3, self-contained.** -/
theorem lowerGap_of_disjointWeaklyNull_infty (hD : DisjointWeaklyNull (MSp (μγ ∞) ψ)) :
    ∃ s > 1, LowerGap ψ s := by
  have h0 := tendsto_zero_of_small hψ (thesis_lemma_5_2_zero ∞ ENNReal.zero_lt_top hψ hD)
  by_contra hgap
  set U := profEl hψ h0
  choose v hv0 hvnorm hvsupp hvrearr using fun n => exists_copy U n
  have hdis : Pairwise fun i j => LDisjoint (v i) (v j) := by
    intro i j hij
    apply Subtype.ext
    rw [MSp.coe_inf, MSp.coe_abs, MSp.coe_abs, Submodule.coe_zero, AEEqFun.ext_iff]
    filter_upwards [AEEqFun.coeFn_inf |((v i : MSp (μγ ∞) ψ) : ℝ →ₘ[μγ ∞] ℝ)|
        |((v j : MSp (μγ ∞) ψ) : ℝ →ₘ[μγ ∞] ℝ)|,
      AEEqFun.coeFn_abs ((v i : MSp (μγ ∞) ψ) : ℝ →ₘ[μγ ∞] ℝ),
      AEEqFun.coeFn_abs ((v j : MSp (μγ ∞) ψ) : ℝ →ₘ[μγ ∞] ℝ), hvsupp i, hvsupp j,
      AEEqFun.coeFn_zero (μ := μγ ∞) (β := ℝ)] with x h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, h6]
    simp only [Pi.zero_apply]
    by_cases hx : x ∈ piece i
    · have hx' : x ∉ piece j := Set.disjoint_left.1 (disjoint_piece hij) hx
      simp [h5 hx']
    · simp [h4 hx]
  -- the key estimate
  have hkey : ∀ (F : Finset ℕ), F.Nonempty → ∀ lam : ℕ → ℝ, (∀ n, 0 ≤ lam n) →
      ∑ n ∈ F, lam n = 1 → 1 / 4 ≤ ‖∑ n ∈ F, lam n • v n‖ := by
    intro F hF lam hl0 hl1
    set μ := μγ ∞
    have hN : 1 ≤ F.card := Finset.card_pos.2 hF
    obtain ⟨τ, hτ, hflat⟩ := exists_flat_scale' hψ hgap hN
    set g := ∑ n ∈ F, lam n • v n
    set G : ℝ → ℝ≥0∞ := fun x => ‖(g : ℝ →ₘ[μ] ℝ) x‖ₑ
    have hVa : ∀ n, AEMeasurable (fun x => ‖((v n : MSp μ ψ) : ℝ →ₘ[μ] ℝ) x‖ₑ) μ := fun n =>
      ((v n : MSp μ ψ) : ℝ →ₘ[μ] ℝ).aestronglyMeasurable.eNorm
    set h : ℕ → ℝ → ℝ≥0∞ := fun n x => ENNReal.ofReal (lam n) * (hVa n).mk _ x
    have hhm : ∀ n, Measurable (h n) := fun n => measurable_const.mul (hVa n).measurable_mk
    have hv0' : ∀ n, ∀ᵐ x ∂μ, 0 ≤ ((v n : MSp μ ψ) : ℝ →ₘ[μ] ℝ) x := fun n => by
      have := hv0 n
      rw [← MSp.coe_le_coe, Submodule.coe_zero, ← AEEqFun.coeFn_le] at this
      filter_upwards [this, AEEqFun.coeFn_zero (μ := μ) (β := ℝ)] with x h1 h2
      rwa [h2] at h1
    -- `G = ∑ hₙ` a.e.
    have hG : G =ᵐ[μ] fun x => ∑ n ∈ F, h n x := by
      have hc : ((g : MSp μ ψ) : ℝ →ₘ[μ] ℝ) =
          ∑ n ∈ F, lam n • ((v n : MSp μ ψ) : ℝ →ₘ[μ] ℝ) := by simp [g]
      have hall : ∀ᵐ x ∂μ, ∀ n, ((lam n • ((v n : MSp μ ψ) : ℝ →ₘ[μ] ℝ)) x =
          lam n * ((v n : MSp μ ψ) : ℝ →ₘ[μ] ℝ) x) ∧
          0 ≤ ((v n : MSp μ ψ) : ℝ →ₘ[μ] ℝ) x ∧
          ‖((v n : MSp μ ψ) : ℝ →ₘ[μ] ℝ) x‖ₑ = (hVa n).mk _ x := by
        rw [ae_all_iff]; intro n
        filter_upwards [AEEqFun.coeFn_smul (lam n) ((v n : MSp μ ψ) : ℝ →ₘ[μ] ℝ), hv0' n,
          (hVa n).ae_eq_mk] with x h1 h2 h3
        exact ⟨by rw [h1, Pi.smul_apply, smul_eq_mul], h2, h3⟩
      filter_upwards [AEEqFun.coeFn_finsetSum F fun n =>
        lam n • ((v n : MSp μ ψ) : ℝ →ₘ[μ] ℝ), hall] with x h1 h2
      simp only [G, hc, h1]
      rw [Finset.sum_congr rfl fun n _ => (h2 n).1, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (Finset.sum_nonneg fun n _ => mul_nonneg (hl0 n) (h2 n).2.1),
        ENNReal.ofReal_sum_of_nonneg fun n _ => mul_nonneg (hl0 n) (h2 n).2.1]
      refine Finset.sum_congr rfl fun n _ => ?_
      show ENNReal.ofReal (lam n * _) = ENNReal.ofReal (lam n) * (hVa n).mk _ x
      rw [ENNReal.ofReal_mul (hl0 n), ← (h2 n).2.2, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (h2 n).2.1]
    -- disjointness of the `hₙ`
    have hhdis : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ∀ᵐ x ∂μ, h i x = 0 ∨ h j x = 0 := by
      intro i _ j _ hij
      filter_upwards [hvsupp i, hvsupp j, (hVa i).ae_eq_mk, (hVa j).ae_eq_mk] with x h1 h2 h3 h4
      by_cases hx : x ∈ piece i
      · right
        have : x ∉ piece j := Set.disjoint_left.1 (disjoint_piece hij) hx
        simp only [h]; rw [← h4, h2 this]; simp
      · left; simp only [h]; rw [← h3, h1 hx]; simp
    -- rearrangements of the `hₙ`
    have hhr : ∀ n, rearr μ (h n) = fun r => ENNReal.ofReal (lam n) *
        rearr μ (fun x => ‖((U : MSp μ ψ) : ℝ →ₘ[μ] ℝ) x‖ₑ) r := by
      intro n; ext r
      rw [show h n = fun x => ENNReal.ofReal (lam n) * (hVa n).mk _ x from rfl,
        rearr_const_mul ENNReal.ofReal_ne_top, ← rearr_congr_ae (hVa n).ae_eq_mk, hvrearr n]
    have hNτ : 0 < (F.card : ℝ) * τ := mul_pos (by exact_mod_cast hN) hτ
    have hsuper := sum_lintegral_rearr_le F h hhm hhdis hτ.le
    have hlow : ENNReal.ofReal (ψ τ / 2) ≤
        ∫⁻ r in Ioc 0 (F.card * τ), rearr μ G r := by
      rw [rearr_congr_ae hG]
      refine le_trans ?_ hsuper
      calc ENNReal.ofReal (ψ τ / 2) = ∑ n ∈ F, ENNReal.ofReal (lam n) * ENNReal.ofReal (ψ τ / 2) := by
            rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun n _ => hl0 n), hl1,
              ENNReal.ofReal_one, one_mul]
        _ ≤ ∑ n ∈ F, ∫⁻ r in Ioc 0 τ, rearr μ (h n) r := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [hhr n, lintegral_const_mul _ (measurable_rearr _)]
            gcongr
            exact le_lintegral_rearr_profEl hψ h0 hτ
    have hψN := hψ.pos hNτ
    have hmn : ENNReal.ofReal (1 / 4) ≤ mnorm μ ψ (g : ℝ →ₘ[μ] ℝ) := by
      refine le_trans ?_ (le_marcNorm (μ := μ) (ψ := ψ) G hNτ)
      calc ENNReal.ofReal (1 / 4) ≤ (ENNReal.ofReal (ψ (F.card * τ)))⁻¹ *
            ENNReal.ofReal (ψ τ / 2) := by
            rw [← ENNReal.ofReal_inv_of_pos hψN, ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            rw [inv_mul_eq_div, le_div_iff₀ hψN]
            linarith
        _ ≤ _ := by gcongr
    rw [MSp.norm_def]
    calc (1 : ℝ) / 4 = (ENNReal.ofReal (1 / 4)).toReal := by
          rw [ENNReal.toReal_ofReal (by norm_num)]
      _ ≤ _ := ENNReal.toReal_mono g.2.ne hmn
  -- separation
  have hlow : ∀ g ∈ convexHull ℝ (range v), 1 / 4 ≤ ‖g‖ := by
    classical
    intro g hg
    obtain ⟨ι, _, w, z, hw0, hw1, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hg
    choose idx hidx using fun i => hz i
    set F := Finset.univ.image idx
    have hne : (Finset.univ : Finset ι).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hw1; exact zero_ne_one hw1
    set lam : ℕ → ℝ := fun n => ∑ i ∈ Finset.univ.filter (fun i => idx i = n), w i
    have hsum : ∑ i, w i • z i = ∑ n ∈ F, lam n • v n := by
      simp_rw [← hidx]
      rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (t := F)
        (fun i _ => Finset.mem_image_of_mem idx (Finset.mem_univ i))]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.1 hi).2]
    rw [hsum]
    refine hkey F (hne.image idx) lam (fun n => Finset.sum_nonneg fun i _ => hw0 i) ?_
    rw [Finset.sum_fiberwise_of_maps_to (g := idx) (t := F)
      (fun i _ => Finset.mem_image_of_mem idx (Finset.mem_univ i)), hw1]
  have hK : closure (convexHull ℝ (range v)) ⊆ {g | 1 / 4 ≤ ‖g‖} :=
    closure_minimal hlow (isClosed_le continuous_const continuous_norm)
  have h0K : (0 : MSp (μγ ∞) ψ) ∉ closure (convexHull ℝ (range v)) := fun h => by
    have := hK h; simp at this; linarith
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (range v)).closure isClosed_closure h0K
  rw [map_zero] at hu
  have hbig : ∀ n, -u < (-f) (v n) := fun n => by
    have := hf _ (subset_closure (subset_convexHull ℝ _ ⟨n, rfl⟩))
    simp only [ContinuousLinearMap.neg_apply]; linarith
  have hlim := hD v 2 (fun n => (hvnorm n).le.trans (norm_profEl_le hψ h0)) hdis (-f)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (show (0:ℝ) < -u by linarith))).exists
  exact absurd (hbig n) (not_lt.2 hn.le)

omit hψ h0 in
/-- **Thesis, Proposition 5.3**, without symmetric functionals. -/
theorem thesis_prop_5_3 (hψ : IsGauge ψ) (hD : DisjointWeaklyNull (MSp (μγ ∞) ψ)) :
    ∃ s > 1, LowerGap ψ s :=
  lowerGap_of_disjointWeaklyNull_infty hψ hD

omit hψ h0 in
/-- **Thesis, Theorem 5.5 (ii), necessity.** -/
theorem thesis_theorem_5_5_ii_necessity (hψ : IsGauge ψ)
    (h27 : Imported.Theorem27 (MSp (μγ ∞) ψ)) (hG : IsGrothendieck (MSp (μγ ∞) ψ)) :
    ∃ s > 1, LowerGap ψ s :=
  thesis_prop_5_3 hψ (h27.1 (thesis_prop_2_22 hG))

omit hψ h0 in
/-- **Thesis, Theorem 5.5 (ii)**: the characterization for `γ = ∞`. -/
theorem thesis_theorem_5_5_ii_iff (hψ : IsGauge ψ)
    (hK : Imported.KuehnSufficiency (MSp (μγ ∞) ψ)) (h233 : Imported.Prop233 (MSp (μγ ∞) ψ))
    (h27 : Imported.Theorem27 (MSp (μγ ∞) ψ)) :
    IsGrothendieck (MSp (μγ ∞) ψ) ↔ ∃ s > 1, LowerGapAtZero ψ s ∧ LowerGapAtTop ψ s := by
  constructor
  · intro hG
    obtain ⟨s, hs, h⟩ := thesis_theorem_5_5_ii_necessity hψ h27 hG
    exact ⟨s, hs, (hψ.thesis_lemma_3_32 hs).1 h⟩
  · rintro ⟨s, hs, h0, htop⟩
    exact thesis_theorem_5_5_ii hK h233 h27 hψ hs h0 htop

end GM
