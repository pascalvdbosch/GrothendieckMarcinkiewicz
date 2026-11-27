import GrothendieckMarcinkiewicz.Space.Prop53

/-!
# Necessity in Theorem 5.5 (i): finite `γ`

**Thesis, Theorem 5.5 (i), necessity, via Lemma 5.4.** If `γ < ∞` and `M_ψ(0, γ)` is
Grothendieck, then `liminf_{t↓0} ψ(st)/ψ(t) > 1` for some `s > 1`.

## Why the thesis argument is incomplete

The thesis reduces to `(0, ∞)`: `M_ψ(0, γ) ≅ M_{ψ_δ}(0, γ) ↪ M_{ψ_δ}(0, ∞)` and then invokes
Proposition 5.3. For the necessity direction this does not work as written:

1. Proposition 5.3 needs order continuity of the dual of the whole space `M_{ψ_δ}(0, ∞)`,
   while the hypothesis gives it only for the band of functions supported in `(0, γ)`; the
   property passes from a lattice to its bands, not from a band to the whole lattice.
2. The proof of Proposition 5.3 uses infinitely many disjoint equimeasurable copies of one
   function, which do not fit into `(0, γ)`.
3. On a finite interval `f ↦ ∫ f` is a nonzero positive symmetric functional for every `ψ`, so
   the relevant theorem is about *singular* symmetric functionals (vanishing on `L^∞`).

## The repair

If (23) fails and `ψ(0+) = 0` (Lemma 5.2), there is a nonzero positive singular symmetric
functional `φ` on `M_ψ(0, γ)` (imported as `Imported.SingularSymmetricFunctional`; Dodds, de
Pagter, Semenov, Sukochev, *Symmetric functionals and singular traces*, Positivity 2 (1998),
as we recall it — the exact formulation has not been checked against the source). Take `u ≥ 0`
with `φ(u) > 0`. Since `φ` vanishes on bounded functions, `φ(u 1_{u > c}) = φ(u)` for every
`c ≥ 0`; choose `cₙ` with `μ{u > cₙ} ≤ γ/2^{n+2}` and move `u 1_{u > cₙ}` into the interval
`(γ/2^{n+1}, γ/2^n]` with the same rearrangement (isomorphism theorem). These copies are
disjoint, bounded by `‖u‖`, and `φ ≡ φ(u) > 0` on them, so they are not weakly null,
contradicting Theorem 2.7 and Proposition 2.22.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GM

variable {ψ : ℝ → ℝ}

namespace Imported

/-- **Singular symmetric functionals on `M_ψ(0, γ)`, `γ < ∞`** (Dodds, de Pagter, Semenov,
Sukochev 1998; as recalled, not checked against the source). If `ψ(0+) = 0` and (23) fails,
there is a nonzero positive functional that takes equal values on positive elements with
equal rearrangements and vanishes on essentially bounded elements. -/
def SingularSymmetricFunctional (γ : ℝ≥0∞) (ψ : ℝ → ℝ) : Prop :=
  (∀ L > 0, ∃ t > 0, ψ t < L) → ¬ (∃ s > 1, LowerGapAtZero ψ s) →
    ∃ φ : StrongDual ℝ (MSp (μγ γ) ψ), IsPosFun φ ∧ φ ≠ 0 ∧
      (∀ f g : MSp (μγ γ) ψ, 0 ≤ f → 0 ≤ g →
        rearr (μγ γ) (fun x => ‖(f : ℝ →ₘ[μγ γ] ℝ) x‖ₑ) =
          rearr (μγ γ) (fun x => ‖(g : ℝ →ₘ[μγ γ] ℝ) x‖ₑ) → φ f = φ g) ∧
      ∀ f : MSp (μγ γ) ψ, (∃ C : ℝ, ∀ᵐ x ∂(μγ γ), |(f : ℝ →ₘ[μγ γ] ℝ) x| ≤ C) → φ f = 0

end Imported

variable (γ : ℝ≥0∞)

/-- A nonzero positive functional is positive at some positive element. -/
theorem exists_pos_of_ne_zero {E : Type*} [NormedAddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [NormedSpace ℝ E] {φ : StrongDual ℝ E} (hφpos : IsPosFun φ)
    (hφ0 : φ ≠ 0) : ∃ u : E, 0 ≤ u ∧ 0 < φ u := by
  by_contra hcon
  push Not at hcon
  apply hφ0
  ext f
  have h1 := hcon f⁺ (posPart_nonneg f)
  have h2 := hcon f⁻ (negPart_nonneg f)
  have h1' := hφpos _ (posPart_nonneg f)
  have h2' := hφpos _ (negPart_nonneg f)
  rw [← posPart_sub_negPart f, map_sub]
  simp only [ContinuousLinearMap.zero_apply]
  linarith

/-- A copy of `z` (vanishing outside `S`) supported in `J`, with the same rearrangement. -/
theorem exists_copy_into (hiso : Imported.IsoTheorem) (z : MSp (μγ γ) ψ) {S J : Set ℝ}
    (hS : MeasurableSet S) (hJ : MeasurableSet J) (hSI : S ⊆ Iγ γ) (hJI : J ⊆ Iγ γ)
    (hvol : volume S = volume J) (hz : ∀ᵐ x ∂(μγ γ), x ∉ S → (z : ℝ →ₘ[μγ γ] ℝ) x = 0) :
    ∃ v : MSp (μγ γ) ψ, 0 ≤ v ∧ ‖v‖ = ‖z‖ ∧
      (∀ᵐ x ∂(μγ γ), x ∉ J → (v : ℝ →ₘ[μγ γ] ℝ) x = 0) ∧
      rearr (μγ γ) (fun x => ‖(v : ℝ →ₘ[μγ γ] ℝ) x‖ₑ) =
        rearr (μγ γ) (fun x => ‖(z : ℝ →ₘ[μγ γ] ℝ) x‖ₑ) := by
  obtain ⟨e⟩ := hiso S J hS hJ hvol
  set U : ℝ → ℝ := fun y => |(z : ℝ →ₘ[μγ γ] ℝ) y|
  have hrS : (μγ γ).restrict S = volume.restrict S := by
    rw [Measure.restrict_restrict hS, inter_eq_left.2 hSI]
  have hrJ : (μγ γ).restrict J = volume.restrict J := by
    rw [Measure.restrict_restrict hJ, inter_eq_left.2 hJI]
  have hU : AEStronglyMeasurable U (volume.restrict S) := by
    rw [← hrS]; exact (z : ℝ →ₘ[μγ γ] ℝ).aestronglyMeasurable.norm.restrict
  set V : ℝ → ℝ := J.indicator fun x => U (e.invFun x)
  have hV : AEStronglyMeasurable V (μγ γ) := by
    rw [aestronglyMeasurable_indicator_iff hJ, hrJ]
    exact hU.comp_measurePreserving e.measurePreserving_inv
  have hdist : ∀ s, distrib (μγ γ) (fun x => ‖V x‖ₑ) s =
      distrib (μγ γ) (fun x => ‖(z : ℝ →ₘ[μγ γ] ℝ) x‖ₑ) s := by
    intro s
    unfold distrib
    have h1 : {x | s < ‖V x‖ₑ} = J ∩ e.invFun ⁻¹' {y | s < ‖U y‖ₑ} := by
      ext x
      simp only [V, mem_ofPred_eq, mem_inter_iff, mem_preimage]
      by_cases hx : x ∈ J <;> simp [hx]
    have h2 : {y | s < ‖U y‖ₑ} = {y | s < ‖(z : ℝ →ₘ[μγ γ] ℝ) y‖ₑ} := by
      ext y; simp [U]
    rw [h1, h2, inter_comm, ← Measure.restrict_apply' hJ, hrJ,
      e.measurePreserving_inv.measure_preimage (by
        rw [← hrS]
        exact (nullMeasurableSet_lt aemeasurable_const
          (z : ℝ →ₘ[μγ γ] ℝ).aestronglyMeasurable.eNorm).mono Measure.restrict_le_self),
      Measure.restrict_apply' hS, ← measure_restrict_Iγ (inter_subset_right.trans hSI)]
    -- `{s < ‖z‖} ⊆ S` almost everywhere
    refine le_antisymm (measure_mono inter_subset_left) ?_
    refine measure_mono_ae (hz.mono fun x hx hxA => ⟨hxA, ?_⟩)
    by_contra hxS
    have := hx hxS
    simp only [mem_ofPred_eq, this, enorm_zero] at hxA
    exact absurd hxA (not_lt.2 bot_le)
  have hrearr : rearr (μγ γ) (fun x => ‖V x‖ₑ) =
      rearr (μγ γ) (fun x => ‖(z : ℝ →ₘ[μγ γ] ℝ) x‖ₑ) := by
    unfold rearr; simp_rw [hdist]
  set Vae : ℝ →ₘ[μγ γ] ℝ := AEEqFun.mk V hV
  have hcoe : ∀ᵐ x ∂(μγ γ), Vae x = V x := AEEqFun.coeFn_mk V hV
  have hrearr' : rearr (μγ γ) (fun x => ‖Vae x‖ₑ) =
      rearr (μγ γ) (fun x => ‖(z : ℝ →ₘ[μγ γ] ℝ) x‖ₑ) := by
    rw [rearr_congr_ae (g := fun x => ‖V x‖ₑ) (hcoe.mono fun x hx => by
      show ‖Vae x‖ₑ = ‖V x‖ₑ; rw [hx]), hrearr]
  have hmn : mnorm (μγ γ) ψ Vae = mnorm (μγ γ) ψ (z : ℝ →ₘ[μγ γ] ℝ) := by
    unfold mnorm marcNorm; rw [hrearr']
  refine ⟨⟨Vae, by show mnorm _ _ _ < ⊤; rw [hmn]; exact z.2⟩, ?_, ?_, ?_, hrearr'⟩
  · rw [← MSp.coe_le_coe, Submodule.coe_zero, ← AEEqFun.coeFn_le]
    filter_upwards [hcoe, AEEqFun.coeFn_zero (μ := μγ γ) (β := ℝ)] with x h1 h0
    show (0 : ℝ →ₘ[μγ γ] ℝ) x ≤ Vae x
    rw [h1, h0]
    simp only [V, Pi.zero_apply]
    exact indicator_nonneg (fun y _ => abs_nonneg _) x
  · show (mnorm (μγ γ) ψ Vae).toReal = (mnorm (μγ γ) ψ (z : ℝ →ₘ[μγ γ] ℝ)).toReal
    rw [hmn]
  · filter_upwards [hcoe] with x hx hxn
    show Vae x = 0
    rw [hx]; simp [V, hxn]

/-- Truncation `u 1_{u > c}` of a nonnegative element. -/
theorem exists_trunc (u : MSp (μγ γ) ψ) (hu : 0 ≤ u) {c : ℝ} (hc : 0 ≤ c) :
    ∃ (z : MSp (μγ γ) ψ) (S : Set ℝ) (C : ℝ), 0 ≤ z ∧ ‖z‖ ≤ ‖u‖ ∧
      MeasurableSet S ∧ S ⊆ Iγ γ ∧ volume S = (μγ γ) {x | c < (u : ℝ →ₘ[μγ γ] ℝ) x} ∧
      (∀ᵐ x ∂(μγ γ), x ∉ S → (z : ℝ →ₘ[μγ γ] ℝ) x = 0) ∧
      ∀ᵐ x ∂(μγ γ), |((u - z : MSp (μγ γ) ψ) : ℝ →ₘ[μγ γ] ℝ) x| ≤ C := by
  have hm := (u : ℝ →ₘ[μγ γ] ℝ).aestronglyMeasurable
  set Um := hm.mk _
  have hUm : StronglyMeasurable Um := hm.stronglyMeasurable_mk
  have hUe : (u : ℝ →ₘ[μγ γ] ℝ) =ᵐ[μγ γ] Um := hm.ae_eq_mk
  have hu0 : ∀ᵐ x ∂(μγ γ), 0 ≤ Um x := by
    have h := hu
    rw [← MSp.coe_le_coe, Submodule.coe_zero, ← AEEqFun.coeFn_le] at h
    filter_upwards [h, hUe, AEEqFun.coeFn_zero (μ := μγ γ) (β := ℝ)] with x h1 h2 h3
    rw [h3, h2] at h1; exact h1
  set S : Set ℝ := Iγ γ ∩ {x | c < Um x}
  have hS : MeasurableSet S :=
    (measurableSet_Iγ γ).inter (measurableSet_lt measurable_const hUm.measurable)
  set T : ℝ → ℝ := S.indicator Um
  have hT : AEStronglyMeasurable T (μγ γ) := (hUm.indicator hS).aestronglyMeasurable
  set Tae : ℝ →ₘ[μγ γ] ℝ := AEEqFun.mk T hT
  have hcoe : ∀ᵐ x ∂(μγ γ), Tae x = T x := AEEqFun.coeFn_mk T hT
  have hle : mnorm (μγ γ) ψ Tae ≤ mnorm (μγ γ) ψ (u : ℝ →ₘ[μγ γ] ℝ) := by
    refine mnorm_le_of_ae ?_
    filter_upwards [hcoe, hUe] with x h1 h2
    rw [h1, h2]
    simp only [T]
    by_cases hx : x ∈ S <;> simp [hx]
  set z : MSp (μγ γ) ψ := ⟨Tae, lt_of_le_of_lt hle u.2⟩
  refine ⟨z, S, |c|, ?_, ?_, hS, inter_subset_left, ?_, ?_, ?_⟩
  · rw [← MSp.coe_le_coe, Submodule.coe_zero, ← AEEqFun.coeFn_le]
    filter_upwards [hcoe, hu0, AEEqFun.coeFn_zero (μ := μγ γ) (β := ℝ)] with x h1 h2 h0
    show (0 : ℝ →ₘ[μγ γ] ℝ) x ≤ Tae x
    rw [h1, h0]
    simp only [T, Pi.zero_apply]
    by_cases hx : x ∈ S <;> simp [hx, h2]
  · rw [MSp.norm_def, MSp.norm_def]
    exact ENNReal.toReal_mono u.2.ne hle
  · rw [← measure_restrict_Iγ inter_subset_left]
    have h1 : (μγ γ) S = (μγ γ) {x | c < Um x} := by
      rw [Measure.restrict_apply' (measurableSet_Iγ γ), Measure.restrict_apply'
        (measurableSet_Iγ γ)]
      congr 1; ext x; simp only [S, mem_inter_iff, mem_ofPred_eq]; tauto
    rw [h1]
    exact measure_congr (Filter.eventuallyEq_set.2 (hUe.mono fun x hx => by
      simp only [mem_ofPred_eq, hx]))
  · filter_upwards [hcoe] with x hx hxS
    show Tae x = 0
    rw [hx]; simp [T, hxS]
  · filter_upwards [AEEqFun.coeFn_sub (u : ℝ →ₘ[μγ γ] ℝ) Tae, hcoe, hUe, hu0,
      ae_restrict_mem (measurableSet_Iγ γ)] with x h1 h2 h3 h4 hxI
    show |((u : ℝ →ₘ[μγ γ] ℝ) - Tae) x| ≤ |c|
    rw [h1, Pi.sub_apply, h2, h3]
    show |Um x - S.indicator Um x| ≤ |c|
    by_cases hx : c < Um x
    · rw [indicator_of_mem (show x ∈ S from ⟨hxI, hx⟩), sub_self, abs_zero]
      exact abs_nonneg c
    · rw [indicator_of_notMem (show x ∉ S from fun h => hx h.2), sub_zero, abs_of_nonneg h4,
        abs_of_nonneg hc]
      exact not_lt.1 hx

/-- **Thesis, Theorem 5.5 (i), necessity** (repaired; see the module docstring). -/
theorem thesis_theorem_5_5_i_necessity {γr : ℝ} (hγr : 0 < γr) (hiso : Imported.IsoTheorem)
    (h27 : Imported.Theorem27 (MSp (μγ (ENNReal.ofReal γr)) ψ))
    (hS : Imported.SingularSymmetricFunctional (ENNReal.ofReal γr) ψ) (hψ : IsGauge ψ)
    (hG : IsGrothendieck (MSp (μγ (ENNReal.ofReal γr)) ψ)) : ∃ s > 1, LowerGapAtZero ψ s := by
  set γ := ENNReal.ofReal γr
  have hD := h27.1 (thesis_prop_2_22 hG)
  by_contra hgap
  obtain ⟨φ, hφpos, hφ0, hφsym, hφsing⟩ :=
    hS (thesis_lemma_5_2_zero γ (ENNReal.ofReal_pos.2 hγr) hψ hD) hgap
  obtain ⟨u, hu0, hφu⟩ := exists_pos_of_ne_zero hφpos hφ0
  have hufin : ∀ c, (μγ γ) {x | c < (u : ℝ →ₘ[μγ γ] ℝ) x} < ∞ := fun c =>
    lt_of_le_of_lt (measure_mono (subset_univ _)) (by
      rw [Measure.restrict_apply_univ, volume_Iγ]; exact ENNReal.ofReal_lt_top)
  -- level sets of `u` become small
  have hsmall : ∀ ε : ℝ≥0∞, 0 < ε → ∃ c : ℝ, 0 ≤ c ∧
      (μγ γ) {x | c < (u : ℝ →ₘ[μγ γ] ℝ) x} ≤ ε := by
    intro ε hε
    have h := tendsto_measure_iInter_atTop (μ := μγ γ)
      (s := fun n : ℕ => {x | (n : ℝ) < (u : ℝ →ₘ[μγ γ] ℝ) x})
      (fun n => nullMeasurableSet_lt aemeasurable_const
        (u : ℝ →ₘ[μγ γ] ℝ).aestronglyMeasurable.aemeasurable)
      (fun n k hnk x (hx : (k : ℝ) < _) => lt_of_le_of_lt (Nat.cast_le.2 hnk : (n : ℝ) ≤ k) hx)
      ⟨0, (hufin _).ne⟩
    have hI : (⋂ n : ℕ, {x | (n : ℝ) < (u : ℝ →ₘ[μγ γ] ℝ) x}) = ∅ := by
      ext x
      simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
      exact exists_nat_ge _
    rw [hI, measure_empty] at h
    obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds hε)).exists
    exact ⟨n, Nat.cast_nonneg n, hn.le⟩
  choose c hc0 hcm using fun n : ℕ =>
    hsmall (ENNReal.ofReal (γr / 2 ^ (n + 2))) (ENNReal.ofReal_pos.2 (by positivity))
  choose z S C hz0 hznorm hSm hSI hSvol hzS hC using fun n => exists_trunc γ u hu0 (hc0 n)
  -- target intervals
  set m : ℕ → ℝ := fun n => (volume (S n)).toReal
  have hSfin : ∀ n, volume (S n) < ∞ := fun n => by rw [hSvol]; exact hufin _
  have hm0 : ∀ n, 0 ≤ m n := fun n => ENNReal.toReal_nonneg
  have hmle : ∀ n, m n ≤ γr / 2 ^ (n + 2) := fun n => by
    have := (hSvol n).le.trans (hcm n)
    exact (ENNReal.toReal_le_toReal (hSfin n).ne ENNReal.ofReal_ne_top).2 this |>.trans
      (by rw [ENNReal.toReal_ofReal (by positivity)])
  set J : ℕ → Set ℝ := fun n => Ioc (γr / 2 ^ (n + 1)) (γr / 2 ^ (n + 1) + m n)
  have hJI : ∀ n, J n ⊆ Iγ γ := by
    intro n x hx
    have h1 : γr / 2 ^ (n + 1) + γr / 2 ^ (n + 2) < γr := by
      have : γr / 2 ^ (n + 2) < γr / 2 ^ (n + 1) := div_lt_div_of_pos_left hγr (by positivity)
        (pow_lt_pow_right₀ one_lt_two (by omega))
      have : γr / 2 ^ (n + 1) ≤ γr / 2 := div_le_div_of_nonneg_left hγr.le (by norm_num)
        (by calc (2:ℝ) = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ one_le_two (by omega))
      linarith
    refine ⟨(ENNReal.ofReal_lt_ofReal_iff hγr).2 (by linarith [hx.2, hmle n]),
      lt_trans (by positivity) hx.1⟩
  have hJvol : ∀ n, volume (S n) = volume (J n) := fun n => by
    rw [Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_toReal (hSfin n).ne]
  choose v hv0 hvnorm hvsupp hvrearr using fun n =>
    exists_copy_into γ hiso (z n) (hSm n) measurableSet_Ioc (hSI n) (hJI n) (hJvol n) (hzS n)
  -- the copies are disjoint
  have hJd : ∀ n k, n < k → Disjoint (J n) (J k) := by
    intro n k hnk
    rw [Set.disjoint_left]
    intro x hxn hxk
    have h1 : γr / 2 ^ (k + 1) + m k < γr / 2 ^ k := by
      have := hmle k
      have : γr / 2 ^ (k + 2) < γr / 2 ^ (k + 1) := div_lt_div_of_pos_left hγr (by positivity)
        (pow_lt_pow_right₀ one_lt_two (by omega))
      have : γr / 2 ^ (k + 1) + γr / 2 ^ (k + 1) = γr / 2 ^ k := by
        rw [pow_succ]; field_simp; ring
      linarith
    have h2 : γr / 2 ^ k ≤ γr / 2 ^ (n + 1) :=
      div_le_div_of_nonneg_left hγr.le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
    linarith [hxn.1, hxk.2]
  have hdis : Pairwise fun i j => LDisjoint (v i) (v j) := by
    intro i j hij
    apply Subtype.ext
    rw [MSp.coe_inf, MSp.coe_abs, MSp.coe_abs, Submodule.coe_zero, AEEqFun.ext_iff]
    filter_upwards [AEEqFun.coeFn_inf |((v i : MSp (μγ γ) ψ) : ℝ →ₘ[μγ γ] ℝ)|
        |((v j : MSp (μγ γ) ψ) : ℝ →ₘ[μγ γ] ℝ)|,
      AEEqFun.coeFn_abs ((v i : MSp (μγ γ) ψ) : ℝ →ₘ[μγ γ] ℝ),
      AEEqFun.coeFn_abs ((v j : MSp (μγ γ) ψ) : ℝ →ₘ[μγ γ] ℝ), hvsupp i, hvsupp j,
      AEEqFun.coeFn_zero (μ := μγ γ) (β := ℝ)] with x h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, h6]
    simp only [Pi.zero_apply]
    have hd : Disjoint (J i) (J j) := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact hJd i j h
      · exact (hJd j i h).symm
    by_cases hx : x ∈ J i
    · have hx' : x ∉ J j := Set.disjoint_left.1 hd hx
      simp [h5 hx']
    · simp [h4 hx]
  -- `φ` is constant on the copies
  have hval : ∀ n, φ (v n) = φ u := by
    intro n
    rw [hφsym _ _ (hv0 n) (hz0 n) (hvrearr n)]
    have := hφsing (u - z n) ⟨C n, hC n⟩
    rw [map_sub] at this
    linarith
  have hlim := hD v ‖u‖ (fun n => (hvnorm n).trans_le (hznorm n)) hdis φ
  simp only [hval] at hlim
  exact hφu.ne' (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- **Thesis, Theorem 5.5 (i)**: the characterization for finite `γ`. -/
theorem thesis_theorem_5_5_i_iff {γr : ℝ} (hγr : 0 < γr) (hiso : Imported.IsoTheorem)
    (hK : Imported.KuehnSufficiency (MSp (μγ (ENNReal.ofReal γr)) fun t => ψ t + t))
    (h233 : Imported.Prop233 (MSp (μγ (ENNReal.ofReal γr)) fun t => ψ t + t))
    (h27' : Imported.Theorem27 (MSp (μγ (ENNReal.ofReal γr)) fun t => ψ t + t))
    (h27 : Imported.Theorem27 (MSp (μγ (ENNReal.ofReal γr)) ψ))
    (hS : Imported.SingularSymmetricFunctional (ENNReal.ofReal γr) ψ) (hψ : IsGauge ψ) :
    IsGrothendieck (MSp (μγ (ENNReal.ofReal γr)) ψ) ↔ ∃ s > 1, LowerGapAtZero ψ s := by
  constructor
  · exact thesis_theorem_5_5_i_necessity hγr hiso h27 hS hψ
  · rintro ⟨s, hs, h0⟩
    exact thesis_theorem_5_5_i hγr hiso hK h233 h27' hψ hs h0

end GM
