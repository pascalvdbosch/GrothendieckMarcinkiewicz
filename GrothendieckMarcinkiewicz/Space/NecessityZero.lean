import GrothendieckMarcinkiewicz.Space.Necessity
import GrothendieckMarcinkiewicz.Gauge.Profile
import GrothendieckMarcinkiewicz.Space.Theorem55

/-!
# Necessity of the condition at `0`, without symmetric functionals

**Thesis, Theorem 5.5 (i), necessity (and Lemma 5.4), with a self-contained proof.** If bounded
disjoint sequences in `M_ψ(0, γ)` are weakly null, then `liminf_{t↓0} ψ(2t)/ψ(t) > 1`.

Proof. By Lemma 5.2, `ψ(0+) = 0`. Suppose the condition at `0` fails. Let `vₙ` be the dyadic
profile of `ψ` at scale `εₙ = γ/2^{n+2}` (`Gauge/Profile.lean`), translated into the interval
`(γ/2^{n+1}, γ/2^{n+1} + εₙ]`. Then `vₙ ≥ 0` are disjoint and `‖vₙ‖ ≤ 2`. For a convex
combination `g = ∑_{n ∈ F} λₙ vₙ` with `N = |F|` terms, choose `τ` below all `εₙ` with
`ψ(Nτ) ≤ 2ψ(τ)` (possible because the condition at `0` fails); integrating over the top
`τ`-parts of the `N` pieces and using Hardy–Littlewood gives `‖g‖ ≥ (ψ(τ)/2)/ψ(Nτ) ≥ 1/4`. So
`0` is not in the closed convex hull of `{vₙ}`, and a separating functional is `≥ c > 0` on all
`vₙ`: the sequence is not weakly null.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GM

variable {ψ : ℝ → ℝ}

/-- If the condition at `0` fails, every `N` has arbitrarily small `τ` with `ψ(Nτ) ≤ 2ψ(τ)`. -/
theorem exists_flat_scale (hψ : IsGauge ψ) (hgap : ¬ ∃ s > 1, LowerGapAtZero ψ s) {N : ℕ}
    (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 < δ) : ∃ τ, 0 < τ ∧ τ < δ ∧ ψ (N * τ) ≤ 2 * ψ τ := by
  rcases le_or_gt N 2 with hN2 | hN2
  · refine ⟨δ / 2, half_pos hδ, half_lt_self hδ, ?_⟩
    have hτ : (0:ℝ) < δ / 2 := half_pos hδ
    have h1 : (N : ℝ) * (δ / 2) ≤ 2 * (δ / 2) := by
      have : (N : ℝ) ≤ 2 := by exact_mod_cast hN2
      nlinarith
    have h0 : (0:ℝ) < N * (δ / 2) := mul_pos (by exact_mod_cast hN) hτ
    exact (hψ.mono h0 h1).trans (hψ.two_mul_le hτ)
  have hN' : (2:ℝ) < N := by exact_mod_cast hN2
  have hNpos : (0:ℝ) < N := by linarith
  -- frequently `ψ(2t) < (1 + 1/N) ψ(t)` near `0`
  have hfreq : ∃ᶠ t in 𝓝[>] (0:ℝ), dil ψ 2 t < 1 + 1 / N := by
    by_contra h
    rw [not_frequently] at h
    have hα : (1:ℝ) < 1 + 1 / N := by
      have : (0:ℝ) < 1 / N := by positivity
      linarith
    exact hgap ⟨2, one_lt_two, 1 + 1 / N, hα, h.mono fun t ht => not_lt.1 ht⟩
  obtain ⟨τ, hτd, hτI⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT hδ)).exists
  have hτ : (0:ℝ) < τ := hτI.1
  refine ⟨τ, hτ, hτI.2, ?_⟩
  have hψτ := hψ.pos hτ
  unfold dil at hτd
  rw [div_lt_iff₀ hψτ] at hτd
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

variable (γr : ℝ) (hγr : 0 < γr)

/-- The positions and scales of the pieces. -/
noncomputable def posA (n : ℕ) : ℝ := γr / 2 ^ (n + 1)
noncomputable def scaleE (n : ℕ) : ℝ := γr / 2 ^ (n + 2)

include hγr in
theorem scaleE_pos (n : ℕ) : 0 < scaleE γr n := by unfold scaleE; positivity

include hγr in
theorem scaleE_anti {n m : ℕ} (h : n ≤ m) : scaleE γr m ≤ scaleE γr n :=
  div_le_div_of_nonneg_left hγr.le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))

/-- The interval `(aₙ, aₙ + εₙ]` carrying the `n`-th piece. -/
noncomputable def pieceI (n : ℕ) : Set ℝ := Ioc (posA γr n) (posA γr n + scaleE γr n)

include hγr in
theorem pieceI_subset (n : ℕ) : pieceI γr n ⊆ Iγ (ENNReal.ofReal γr) := by
  intro x hx
  have h1 : posA γr n + scaleE γr n < γr := by
    unfold posA scaleE
    have : γr / 2 ^ (n + 2) < γr / 2 ^ (n + 1) := div_lt_div_of_pos_left hγr (by positivity)
      (pow_lt_pow_right₀ one_lt_two (by omega))
    have : γr / 2 ^ (n + 1) ≤ γr / 2 := div_le_div_of_nonneg_left hγr.le (by norm_num)
      (by calc (2:ℝ) = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ one_le_two (by omega))
    linarith
  have ha : (0:ℝ) < posA γr n := by unfold posA; positivity
  exact ⟨(ENNReal.ofReal_lt_ofReal_iff hγr).2 (by linarith [hx.2]),
    show (0:ℝ) < x from lt_trans ha hx.1⟩

include hγr in
theorem pieceI_disjoint {n k : ℕ} (hnk : n ≠ k) : Disjoint (pieceI γr n) (pieceI γr k) := by
  wlog h : n < k generalizing n k
  · exact (this hnk.symm (lt_of_le_of_ne (not_lt.1 h) hnk.symm)).symm
  rw [Set.disjoint_left]
  intro x hxn hxk
  have h1 : posA γr k + scaleE γr k < γr / 2 ^ k := by
    unfold posA scaleE
    have : γr / 2 ^ (k + 2) < γr / 2 ^ (k + 1) := div_lt_div_of_pos_left hγr (by positivity)
      (pow_lt_pow_right₀ one_lt_two (by omega))
    have : γr / 2 ^ (k + 1) + γr / 2 ^ (k + 1) = γr / 2 ^ k := by
      rw [pow_succ]; field_simp; ring
    linarith
  have h2 : γr / 2 ^ k ≤ posA γr n := by
    unfold posA
    exact div_le_div_of_nonneg_left hγr.le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  linarith [hxn.1, hxk.2]

/-- The `n`-th piece as an `ℝ≥0∞`-valued function. -/
noncomputable def pieceW (ψ : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ≥0∞ :=
  prof ψ (scaleE γr n) (x - posA γr n)

theorem measurable_pieceW (n : ℕ) : Measurable (pieceW γr ψ n) :=
  measurable_prof.comp (measurable_id.sub_const _)

include hγr in
theorem pieceW_lt_top (n : ℕ) (x : ℝ) : pieceW γr ψ n x < ∞ := by
  unfold pieceW
  by_cases hx : x - posA γr n ∈ Ioc 0 (scaleE γr n)
  · obtain ⟨k, hk⟩ := exists_cell (scaleE_pos γr hγr n) hx
    rw [prof_of_mem_cell (scaleE_pos γr hγr n) hk]; exact ENNReal.ofReal_lt_top
  · rw [prof_of_notMem (scaleE_pos γr hγr n) hx]; exact ENNReal.zero_lt_top

include hγr in
theorem pieceW_eq_zero {n : ℕ} {x : ℝ} (hx : x ∉ pieceI γr n) : pieceW γr ψ n x = 0 := by
  unfold pieceW
  refine prof_of_notMem (scaleE_pos γr hγr n) fun h => hx ⟨?_, ?_⟩
  · linarith [h.1]
  · linarith [h.2]

include hγr in
/-- The rearrangement of a piece is at most the profile. -/
theorem rearr_pieceW_le (hψ : IsGauge ψ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    rearr (μγ (ENNReal.ofReal γr)) (pieceW γr ψ n) t ≤ prof ψ (scaleE γr n) t := by
  rw [rearr_le_iff]
  unfold distrib
  set a := posA γr n
  calc (μγ (ENNReal.ofReal γr)) {x | prof ψ (scaleE γr n) t < pieceW γr ψ n x}
      ≤ volume (Ioo a (a + t)) := by
        refine (Measure.restrict_le_self _).trans (measure_mono fun x hx => ?_)
        simp only [mem_ofPred_eq, pieceW] at hx
        have hpos : 0 < x - a := by
          by_contra h
          push Not at h
          rw [prof_of_notMem (scaleE_pos γr hγr n) fun h' => absurd h'.1 (not_lt.2 h)] at hx
          exact absurd hx (not_lt.2 bot_le)
        have hlt : x - a < t := by
          by_contra h
          push Not at h
          exact absurd hx (not_lt.2 (prof_anti hψ (scaleE_pos γr hγr n) ht h))
        exact ⟨by linarith, by linarith⟩
    _ = ENNReal.ofReal t := by rw [Real.volume_Ioo]; ring_nf

/-- Translation: `∫_{(a, a+τ]} w = ∫_{(0, τ]} prof`. -/
theorem lintegral_pieceW (n : ℕ) (τ : ℝ) :
    ∫⁻ x in Ioc (posA γr n) (posA γr n + τ), pieceW γr ψ n x =
      ∫⁻ y in Ioc 0 τ, prof ψ (scaleE γr n) y := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
  have : (Ioc (posA γr n) (posA γr n + τ)).indicator (pieceW γr ψ n) =
      fun x => (Ioc 0 τ).indicator (prof ψ (scaleE γr n)) (x - posA γr n) := by
    ext x
    simp only [indicator, mem_Ioc, pieceW]
    congr 1
    apply propext; constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  rw [this, lintegral_sub_right_eq_self]

section Pieces

variable {γr} (hψ : IsGauge ψ) (h0 : Tendsto ψ (𝓝[>] 0) (𝓝 0))

include hγr hψ h0 in
theorem marcNorm_pieceW_le (n : ℕ) :
    marcNorm (μγ (ENNReal.ofReal γr)) ψ (pieceW γr ψ n) ≤ 2 := by
  refine iSup₂_le fun t ht => ?_
  have hψt := hψ.pos ht
  calc (ENNReal.ofReal (ψ t))⁻¹ * ∫⁻ r in Ioc 0 t, rearr (μγ (ENNReal.ofReal γr)) (pieceW γr ψ n) r
      ≤ (ENNReal.ofReal (ψ t))⁻¹ * ∫⁻ r in Ioc 0 t, prof ψ (scaleE γr n) r := by
        gcongr (ENNReal.ofReal (ψ t))⁻¹ * ?_
        exact setLIntegral_mono' measurableSet_Ioc fun r hr => rearr_pieceW_le γr hγr hψ n hr.1
    _ ≤ (ENNReal.ofReal (ψ t))⁻¹ * ENNReal.ofReal (2 * ψ t) := by
        gcongr; exact lintegral_prof_le hψ (scaleE_pos γr hγr n) h0 ht
    _ = 2 := by
        rw [ENNReal.ofReal_mul (by norm_num), mul_comm (ENNReal.ofReal 2), ← mul_assoc,
          ENNReal.inv_mul_cancel (by simpa using hψt) ENNReal.ofReal_ne_top, one_mul]
        simp

/-- The `n`-th piece as an element of `M_ψ(0, γ)`. -/
noncomputable def pieceV (n : ℕ) : MSp (μγ (ENNReal.ofReal γr)) ψ :=
  ⟨AEEqFun.mk (fun x => (pieceW γr ψ n x).toReal)
      (measurable_pieceW (ψ := ψ) γr n).ennreal_toReal.aestronglyMeasurable, by
    show mnorm _ _ _ < ⊤
    refine lt_of_le_of_lt (le_of_eq ?_) (lt_of_le_of_lt (marcNorm_pieceW_le hγr hψ h0 n)
      ENNReal.ofNat_lt_top)
    refine marcNorm_congr_ae ((AEEqFun.coeFn_mk (fun x => (pieceW γr ψ n x).toReal)
      (measurable_pieceW (ψ := ψ) γr n).ennreal_toReal.aestronglyMeasurable).mono
      fun x hx => ?_)
    simp only [hx, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal (pieceW_lt_top γr hγr n x).ne⟩

theorem coeFn_pieceV (n : ℕ) :
    ⇑((pieceV hγr hψ h0 n : MSp (μγ (ENNReal.ofReal γr)) ψ) : ℝ →ₘ[μγ (ENNReal.ofReal γr)] ℝ)
      =ᵐ[μγ (ENNReal.ofReal γr)] fun x => (pieceW γr ψ n x).toReal :=
  AEEqFun.coeFn_mk _ _

theorem norm_pieceV_le (n : ℕ) : ‖pieceV hγr hψ h0 n‖ ≤ 2 := by
  rw [MSp.norm_def]
  have h : mnorm (μγ (ENNReal.ofReal γr)) ψ ((pieceV hγr hψ h0 n : MSp _ ψ) :
      ℝ →ₘ[μγ (ENNReal.ofReal γr)] ℝ) ≤ 2 := by
    refine le_trans (le_of_eq ?_) (marcNorm_pieceW_le hγr hψ h0 n)
    refine marcNorm_congr_ae ((coeFn_pieceV hγr hψ h0 n).mono fun x hx => ?_)
    simp only [hx, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal (pieceW_lt_top γr hγr n x).ne
  calc _ ≤ (2 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.ofNat_ne_top h
    _ = 2 := by simp

theorem lDisjoint_pieceV {i j : ℕ} (hij : i ≠ j) :
    LDisjoint (pieceV hγr hψ h0 i) (pieceV hγr hψ h0 j) := by
  apply Subtype.ext
  rw [MSp.coe_inf, MSp.coe_abs, MSp.coe_abs, Submodule.coe_zero, AEEqFun.ext_iff]
  filter_upwards [AEEqFun.coeFn_inf
      |((pieceV hγr hψ h0 i : MSp _ ψ) : ℝ →ₘ[μγ (ENNReal.ofReal γr)] ℝ)|
      |((pieceV hγr hψ h0 j : MSp _ ψ) : ℝ →ₘ[μγ (ENNReal.ofReal γr)] ℝ)|,
    AEEqFun.coeFn_abs ((pieceV hγr hψ h0 i : MSp _ ψ) : ℝ →ₘ[μγ (ENNReal.ofReal γr)] ℝ),
    AEEqFun.coeFn_abs ((pieceV hγr hψ h0 j : MSp _ ψ) : ℝ →ₘ[μγ (ENNReal.ofReal γr)] ℝ),
    coeFn_pieceV hγr hψ h0 i, coeFn_pieceV hγr hψ h0 j,
    AEEqFun.coeFn_zero (μ := μγ (ENNReal.ofReal γr)) (β := ℝ)] with x h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, h6, h4, h5]
  simp only [Pi.zero_apply]
  by_cases hx : x ∈ pieceI γr i
  · have hx' : x ∉ pieceI γr j := Set.disjoint_left.1 (pieceI_disjoint γr hγr hij) hx
    simp [pieceW_eq_zero γr hγr hx']
  · simp [pieceW_eq_zero γr hγr hx]

end Pieces

omit hγr in
theorem AEEqFun.coeFn_finsetSum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (F : Finset ℕ) (f : ℕ → X →ₘ[μ] ℝ) :
    ⇑(∑ n ∈ F, f n) =ᵐ[μ] fun x => ∑ n ∈ F, f n x := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact AEEqFun.coeFn_zero
  | insert a F ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [AEEqFun.coeFn_add (f a) (∑ n ∈ F, f n), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2]

variable {γr}
include hγr

/-- **The key estimate**: convex combinations of the pieces have norm `≥ 1/4`. -/
theorem norm_convex_pieceV_ge (hψ : IsGauge ψ) (h0 : Tendsto ψ (𝓝[>] 0) (𝓝 0))
    (hgap : ¬ ∃ s > 1, LowerGapAtZero ψ s) (F : Finset ℕ) (hF : F.Nonempty) (lam : ℕ → ℝ)
    (hl0 : ∀ n, 0 ≤ lam n) (hl1 : ∑ n ∈ F, lam n = 1) :
    1 / 4 ≤ ‖∑ n ∈ F, lam n • pieceV hγr hψ h0 n‖ := by
  set μ := μγ (ENNReal.ofReal γr)
  set N := F.card
  have hN : 1 ≤ N := Finset.card_pos.2 hF
  set M := F.max' hF
  obtain ⟨τ, hτ, hτδ, hflat⟩ := exists_flat_scale hψ hgap hN (scaleE_pos γr hγr M)
  have hτn : ∀ n ∈ F, τ ≤ scaleE γr n := fun n hn =>
    hτδ.le.trans (scaleE_anti γr hγr (F.le_max' n hn))
  set g := ∑ n ∈ F, lam n • pieceV hγr hψ h0 n
  set G : ℝ → ℝ≥0∞ := fun x => ‖(g : ℝ →ₘ[μ] ℝ) x‖ₑ
  have hG : AEMeasurable G μ := (g : ℝ →ₘ[μ] ℝ).aestronglyMeasurable.eNorm
  -- pointwise form of `g`
  have hgpt : ∀ᵐ x ∂μ, (g : ℝ →ₘ[μ] ℝ) x = ∑ n ∈ F, lam n * (pieceW γr ψ n x).toReal := by
    have hc : ((g : MSp μ ψ) : ℝ →ₘ[μ] ℝ) =
        ∑ n ∈ F, lam n • ((pieceV hγr hψ h0 n : MSp μ ψ) : ℝ →ₘ[μ] ℝ) := by
      simp [g]
    have hall : ∀ᵐ x ∂μ, ∀ n, ((lam n • ((pieceV hγr hψ h0 n : MSp μ ψ) : ℝ →ₘ[μ] ℝ)) x =
        lam n * (pieceW γr ψ n x).toReal) := by
      rw [ae_all_iff]; intro n
      filter_upwards [AEEqFun.coeFn_smul (lam n) ((pieceV hγr hψ h0 n : MSp μ ψ) :
        ℝ →ₘ[μ] ℝ), coeFn_pieceV hγr hψ h0 n] with x h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    filter_upwards [AEEqFun.coeFn_finsetSum F fun n =>
      lam n • ((pieceV hγr hψ h0 n : MSp μ ψ) : ℝ →ₘ[μ] ℝ), hall] with x h1 h2
    rw [hc, h1]
    exact Finset.sum_congr rfl fun n _ => h2 n
  -- the top parts
  set P : ℕ → Set ℝ := fun n => Ioc (posA γr n) (posA γr n + τ)
  have hPsub : ∀ n ∈ F, P n ⊆ pieceI γr n := fun n hn =>
    Ioc_subset_Ioc le_rfl (by linarith [hτn n hn])
  have hPd : (F : Set ℕ).PairwiseDisjoint P := fun i hi j hj hij =>
    (pieceI_disjoint γr hγr hij).mono (hPsub i hi) (hPsub j hj)
  set S : Set ℝ := ⋃ n ∈ F, P n
  have hSI : S ⊆ Iγ (ENNReal.ofReal γr) := iUnion₂_subset fun n hn =>
    (hPsub n hn).trans (pieceI_subset γr hγr n)
  have hvolS : volume S = ENNReal.ofReal (N * τ) := by
    rw [measure_biUnion_finset hPd fun n _ => measurableSet_Ioc]
    simp only [P, Real.volume_Ioc, add_sub_cancel_left, Finset.sum_const, nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hμS : μ S = ENNReal.ofReal (N * τ) := by rw [measure_restrict_Iγ hSI, hvolS]
  have hNτ : 0 < (N : ℝ) * τ := mul_pos (by exact_mod_cast hN) hτ
  -- lower bound for the integral over `S`
  have hint : ENNReal.ofReal (ψ τ / 2) ≤ ∫⁻ x in S, G x ∂μ := by
    rw [lintegral_biUnion_finset hPd fun n _ => measurableSet_Ioc]
    have hpiece : ∀ n ∈ F, ENNReal.ofReal (lam n) * ENNReal.ofReal (ψ τ / 2) ≤
        ∫⁻ x in P n, G x ∂μ := by
      intro n hn
      have hrestr : μ.restrict (P n) = volume.restrict (P n) := by
        rw [Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.2 ((hPsub n hn).trans (pieceI_subset γr hγr n))]
      have hGP : ∀ᵐ x ∂(μ.restrict (P n)), G x = ENNReal.ofReal (lam n) * pieceW γr ψ n x := by
        filter_upwards [ae_restrict_of_ae hgpt, ae_restrict_mem measurableSet_Ioc] with x h1 hx
        simp only [G, h1]
        have hsum : ∑ m ∈ F, lam m * (pieceW γr ψ m x).toReal =
            lam n * (pieceW γr ψ n x).toReal := by
          refine Finset.sum_eq_single n (fun m hm hmn => ?_) (fun h => absurd hn h)
          rw [pieceW_eq_zero γr hγr (fun h => Set.disjoint_left.1
            (pieceI_disjoint γr hγr hmn.symm) (hPsub n hn hx) h)]
          simp
        rw [hsum, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (hl0 n)
          ENNReal.toReal_nonneg), ENNReal.ofReal_mul (hl0 n),
          ENNReal.ofReal_toReal (pieceW_lt_top γr hγr n x).ne]
      rw [lintegral_congr_ae hGP, lintegral_const_mul _ (measurable_pieceW γr n), hrestr,
        lintegral_pieceW]
      gcongr
      exact le_lintegral_prof hψ (scaleE_pos γr hγr n) h0 hτ (hτn n hn)
    calc ENNReal.ofReal (ψ τ / 2) = ∑ n ∈ F, ENNReal.ofReal (lam n) * ENNReal.ofReal (ψ τ / 2) := by
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun n _ => hl0 n), hl1,
            ENNReal.ofReal_one, one_mul]
      _ ≤ ∑ n ∈ F, ∫⁻ x in P n, G x ∂μ := Finset.sum_le_sum hpiece
  -- Hardy–Littlewood and the flat scale
  have hHL : ∫⁻ x in S, G x ∂μ ≤ ∫⁻ r in Ioc 0 (N * τ), rearr μ G r := by
    have hm : MeasurableSet S := Finset.measurableSet_biUnion F fun n _ => measurableSet_Ioc
    calc ∫⁻ x in S, G x ∂μ = ∫⁻ x in S, hG.mk G x ∂μ :=
          lintegral_congr_ae (ae_restrict_of_ae hG.ae_eq_mk)
      _ ≤ ∫⁻ r in Ioc 0 (μ S).toReal, rearr μ (hG.mk G) r :=
          setLIntegral_le_lintegral_rearr hG.measurable_mk (by rw [hμS]; exact ENNReal.ofReal_lt_top)
      _ = _ := by rw [hμS, ENNReal.toReal_ofReal hNτ.le, rearr_congr_ae hG.ae_eq_mk]
  have hψN := hψ.pos hNτ
  have hmn : ENNReal.ofReal (1 / 4) ≤ mnorm μ ψ (g : ℝ →ₘ[μ] ℝ) := by
    refine le_trans ?_ (le_marcNorm (μ := μ) (ψ := ψ) G hNτ)
    calc ENNReal.ofReal (1 / 4) ≤ (ENNReal.ofReal (ψ (N * τ)))⁻¹ * ENNReal.ofReal (ψ τ / 2) := by
          rw [← ENNReal.ofReal_inv_of_pos hψN, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          rw [inv_mul_eq_div, le_div_iff₀ hψN]
          linarith
      _ ≤ _ := by gcongr; exact hint.trans hHL
  rw [MSp.norm_def]
  calc (1 : ℝ) / 4 = (ENNReal.ofReal (1 / 4)).toReal := by rw [ENNReal.toReal_ofReal (by norm_num)]
    _ ≤ _ := ENNReal.toReal_mono g.2.ne hmn

/-- **Necessity of the condition at `0`** (Lemma 5.4, Theorem 5.5 (i)), without symmetric
functionals: if bounded disjoint sequences in `M_ψ(0, γ)` are weakly null, the condition at `0`
holds. -/
theorem lowerGapAtZero_of_disjointWeaklyNull (hψ : IsGauge ψ)
    (hD : DisjointWeaklyNull (MSp (μγ (ENNReal.ofReal γr)) ψ)) :
    ∃ s > 1, LowerGapAtZero ψ s := by
  have hsmall := thesis_lemma_5_2_zero (ENNReal.ofReal γr) (ENNReal.ofReal_pos.2 hγr) hψ hD
  have h0 : Tendsto ψ (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨t₀, ht₀, hψt₀⟩ := hsmall ε hε
    refine ⟨t₀, ht₀, fun t ht htd => ?_⟩
    have ht : (0:ℝ) < t := ht
    rw [Real.dist_eq, sub_zero] at htd ⊢
    rw [abs_of_pos (hψ.pos ht)]
    exact lt_of_le_of_lt (hψ.mono ht (le_of_lt (by
      rw [abs_of_pos ht] at htd; exact htd))) hψt₀
  by_contra hgap
  set v := pieceV hγr hψ h0
  set K := closure (convexHull ℝ (range v))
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
    refine norm_convex_pieceV_ge hγr hψ h0 hgap F (hne.image idx) lam
      (fun n => Finset.sum_nonneg fun i _ => hw0 i) ?_
    rw [Finset.sum_fiberwise_of_maps_to (g := idx) (t := F)
      (fun i _ => Finset.mem_image_of_mem idx (Finset.mem_univ i)), hw1]
  have hK : K ⊆ {g | 1 / 4 ≤ ‖g‖} :=
    closure_minimal hlow (isClosed_le continuous_const continuous_norm)
  have h0K : (0 : MSp (μγ (ENNReal.ofReal γr)) ψ) ∉ K := fun h => by
    have := hK h; simp at this; linarith
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (range v)).closure isClosed_closure h0K
  rw [map_zero] at hu
  have hbig : ∀ n, -u < (-f) (v n) := fun n => by
    have := hf _ (subset_closure (subset_convexHull ℝ _ ⟨n, rfl⟩))
    simp only [ContinuousLinearMap.neg_apply]; linarith
  have hlim := hD v 2 (fun n => norm_pieceV_le hγr hψ h0 n)
    (fun i j hij => lDisjoint_pieceV hγr hψ h0 hij) (-f)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (show (0:ℝ) < -u by linarith))).exists
  exact absurd (hbig n) (not_lt.2 hn.le)

/-- **Thesis, Theorem 5.5 (i), necessity**, without symmetric functionals. -/
theorem thesis_theorem_5_5_i_necessity (hψ : IsGauge ψ)
    (h27 : Imported.Theorem27 (MSp (μγ (ENNReal.ofReal γr)) ψ))
    (hG : IsGrothendieck (MSp (μγ (ENNReal.ofReal γr)) ψ)) : ∃ s > 1, LowerGapAtZero ψ s :=
  lowerGapAtZero_of_disjointWeaklyNull hγr hψ (h27.1 (thesis_prop_2_22 hG))

/-- **Thesis, Theorem 5.5 (i)**: the characterization for finite `γ`. -/
theorem thesis_theorem_5_5_i_iff (hiso : Imported.IsoTheorem)
    (hK : Imported.KuehnSufficiency (MSp (μγ (ENNReal.ofReal γr)) fun t => ψ t + t))
    (h233 : Imported.Prop233 (MSp (μγ (ENNReal.ofReal γr)) fun t => ψ t + t))
    (h27' : Imported.Theorem27 (MSp (μγ (ENNReal.ofReal γr)) fun t => ψ t + t))
    (h27 : Imported.Theorem27 (MSp (μγ (ENNReal.ofReal γr)) ψ)) (hψ : IsGauge ψ) :
    IsGrothendieck (MSp (μγ (ENNReal.ofReal γr)) ψ) ↔ ∃ s > 1, LowerGapAtZero ψ s := by
  constructor
  · exact thesis_theorem_5_5_i_necessity hγr hψ h27
  · rintro ⟨s, hs, h0⟩
    exact thesis_theorem_5_5_i hγr hiso hK h233 h27' hψ hs h0

end GM
