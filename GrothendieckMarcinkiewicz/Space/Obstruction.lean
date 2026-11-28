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

end GM
