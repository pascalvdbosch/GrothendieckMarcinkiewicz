import GrothendieckMarcinkiewicz.Space.Necessity

/-!
# Proposition 5.3 and necessity in Theorem 5.5 (ii)

**Thesis, Proposition 5.3.** If the dual of `M_ψ(0, ∞)` has order continuous norm, then (20)
holds. The thesis uses the existence of a nonzero positive symmetric functional when (20)
fails ([19, Theorem 3.4], imported as `Imported.SymmetricFunctional`), and a sequence of
disjoint copies of one element with the same rearrangement, which here is built from the
isomorphism theorem: `(0, ∞)` is split into the disjoint sets
`Aₙ = {x > 0 : (unpair ⌊x⌋).1 = n}` of infinite measure, each isomorphic to `(0, ∞)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GM

namespace Imported

/-- **Dodds, de Pagter, Sedaev, Semenov, Sukochev, *Singular symmetric functionals and Banach
limits with additional invariance properties* (Izvestiya Math. 67, 2003), Theorem 3.4, in the
form used in the thesis (proof of Proposition 5.3).** If `ψ(0+) = 0`,
`ψ(∞) = ∞` and (20) fails, then `M_ψ(0, ∞)` carries a nonzero positive functional taking equal
values on positive elements with equal rearrangements. (The exact formulation in [19] has not
been checked against the source.) -/
def SymmetricFunctional (ψ : ℝ → ℝ) : Prop :=
  (∀ L > 0, ∃ t > 0, ψ t < L) → (∀ L : ℝ, ∃ t > 0, L < ψ t) → ¬ (∃ s > 1, LowerGap ψ s) →
    ∃ φ : StrongDual ℝ (MSp (μγ ∞) ψ), IsPosFun φ ∧ φ ≠ 0 ∧
      ∀ f g : MSp (μγ ∞) ψ, 0 ≤ f → 0 ≤ g →
        rearr (μγ ∞) (fun x => ‖(f : ℝ →ₘ[μγ ∞] ℝ) x‖ₑ) =
          rearr (μγ ∞) (fun x => ‖(g : ℝ →ₘ[μγ ∞] ℝ) x‖ₑ) → φ f = φ g

end Imported

/-- The pieces `Aₙ = {x > 0 : (unpair ⌊x⌋).1 = n}`. -/
def piece (n : ℕ) : Set ℝ := Iγ ∞ ∩ {x | (Nat.unpair ⌊x⌋₊).1 = n}

theorem measurableSet_piece (n : ℕ) : MeasurableSet (piece n) :=
  (measurableSet_Iγ ∞).inter (Nat.measurable_floor (measurableSet_singleton n |>.preimage
    (measurable_from_nat (f := fun m : ℕ => (Nat.unpair m).1))))

theorem piece_subset (n : ℕ) : piece n ⊆ Iγ ∞ := inter_subset_left

theorem disjoint_piece {n m : ℕ} (h : n ≠ m) : Disjoint (piece n) (piece m) :=
  Set.disjoint_left.2 fun x hx hy => h (hx.2.symm.trans hy.2)

theorem volume_piece (n : ℕ) : volume (piece n) = ∞ := by
  have hsub : (⋃ k : ℕ, Ioo (Nat.pair n k : ℝ) (Nat.pair n k + 1)) ⊆ piece n := by
    intro x hx
    obtain ⟨k, hk1, hk2⟩ := mem_iUnion.1 hx
    have hx0 : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg _) hk1
    refine ⟨⟨ENNReal.ofReal_lt_top, hx0⟩, ?_⟩
    have : ⌊x⌋₊ = Nat.pair n k := (Nat.floor_eq_iff hx0.le).2 ⟨hk1.le, hk2⟩
    simp [this, Nat.unpair_pair]
  refine top_le_iff.1 (le_trans ?_ (measure_mono hsub))
  rw [measure_iUnion (fun i j hij => ?_) fun k => measurableSet_Ioo]
  · simp only [Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_one]
    rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
  · rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
    have hne : Nat.pair n i ≠ Nat.pair n j := fun h => hij (by
      have := congrArg Nat.unpair h; simp [Nat.unpair_pair] at this; exact this)
    rcases lt_or_gt_of_ne hne with h | h
    · have : (Nat.pair n i : ℝ) + 1 ≤ Nat.pair n j := by exact_mod_cast h
      linarith
    · have : (Nat.pair n j : ℝ) + 1 ≤ Nat.pair n i := by exact_mod_cast h
      linarith

variable {ψ : ℝ → ℝ}

/-- A copy of `u` supported in `Aₙ`, with the same rearrangement. -/
theorem exists_copy (hiso : Imported.IsoTheorem) (u : MSp (μγ ∞) ψ) (n : ℕ) :
    ∃ v : MSp (μγ ∞) ψ, 0 ≤ v ∧ ‖v‖ = ‖u‖ ∧
      (∀ᵐ x ∂(μγ ∞), x ∉ piece n → (v : ℝ →ₘ[μγ ∞] ℝ) x = 0) ∧
      rearr (μγ ∞) (fun x => ‖(v : ℝ →ₘ[μγ ∞] ℝ) x‖ₑ) =
        rearr (μγ ∞) (fun x => ‖(u : ℝ →ₘ[μγ ∞] ℝ) x‖ₑ) := by
  obtain ⟨e⟩ := hiso (Iγ ∞) (piece n) (measurableSet_Iγ ∞) (measurableSet_piece n)
    (by rw [volume_Iγ, volume_piece])
  set U : ℝ → ℝ := fun y => |(u : ℝ →ₘ[μγ ∞] ℝ) y|
  have hU : AEStronglyMeasurable U (μγ ∞) := (u : ℝ →ₘ[μγ ∞] ℝ).aestronglyMeasurable.norm
  set V : ℝ → ℝ := (piece n).indicator fun x => U (e.invFun x)
  have hrestr : (μγ ∞).restrict (piece n) = volume.restrict (piece n) := by
    rw [Measure.restrict_restrict (measurableSet_piece n), inter_eq_left.2 (piece_subset n)]
  have hV : AEStronglyMeasurable V (μγ ∞) := by
    rw [aestronglyMeasurable_indicator_iff (measurableSet_piece n), hrestr]
    exact hU.comp_measurePreserving e.measurePreserving_inv
  -- the distribution of `‖V‖` equals that of `‖u‖`
  have hdist : ∀ s, distrib (μγ ∞) (fun x => ‖V x‖ₑ) s =
      distrib (μγ ∞) (fun x => ‖(u : ℝ →ₘ[μγ ∞] ℝ) x‖ₑ) s := by
    intro s
    unfold distrib
    have h1 : {x | s < ‖V x‖ₑ} = piece n ∩ e.invFun ⁻¹' {y | s < ‖U y‖ₑ} := by
      ext x
      simp only [V, mem_ofPred_eq, mem_inter_iff, mem_preimage]
      by_cases hx : x ∈ piece n
      · simp [hx]
      · simp [hx]
    have h2 : {y | s < ‖U y‖ₑ} = {y | s < ‖(u : ℝ →ₘ[μγ ∞] ℝ) y‖ₑ} := by
      ext y; simp [U]
    rw [h1, h2, inter_comm, ← Measure.restrict_apply' (measurableSet_piece n), hrestr]
    exact e.measurePreserving_inv.measure_preimage
      (nullMeasurableSet_lt aemeasurable_const (u : ℝ →ₘ[μγ ∞] ℝ).aestronglyMeasurable.eNorm)
  have hrearr : rearr (μγ ∞) (fun x => ‖V x‖ₑ) =
      rearr (μγ ∞) (fun x => ‖(u : ℝ →ₘ[μγ ∞] ℝ) x‖ₑ) := by
    unfold rearr; simp_rw [hdist]
  set Vae : ℝ →ₘ[μγ ∞] ℝ := AEEqFun.mk V hV
  have hcoe : ∀ᵐ x ∂(μγ ∞), Vae x = V x := AEEqFun.coeFn_mk V hV
  have hrearr' : rearr (μγ ∞) (fun x => ‖Vae x‖ₑ) =
      rearr (μγ ∞) (fun x => ‖(u : ℝ →ₘ[μγ ∞] ℝ) x‖ₑ) := by
    rw [rearr_congr_ae (g := fun x => ‖V x‖ₑ) (hcoe.mono fun x hx => by
      show ‖Vae x‖ₑ = ‖V x‖ₑ; rw [hx]), hrearr]
  have hmn : mnorm (μγ ∞) ψ Vae = mnorm (μγ ∞) ψ (u : ℝ →ₘ[μγ ∞] ℝ) := by
    unfold mnorm marcNorm; rw [hrearr']
  refine ⟨⟨Vae, by show mnorm _ _ _ < ⊤; rw [hmn]; exact u.2⟩, ?_, ?_, ?_, hrearr'⟩
  · rw [← MSp.coe_le_coe, Submodule.coe_zero, ← AEEqFun.coeFn_le]
    filter_upwards [hcoe, AEEqFun.coeFn_zero (μ := μγ ∞) (β := ℝ)] with x h1 h0
    show (0 : ℝ →ₘ[μγ ∞] ℝ) x ≤ Vae x
    rw [h1, h0]
    simp only [V, Pi.zero_apply]
    exact indicator_nonneg (fun y _ => abs_nonneg _) x
  · show (mnorm (μγ ∞) ψ Vae).toReal = (mnorm (μγ ∞) ψ (u : ℝ →ₘ[μγ ∞] ℝ)).toReal
    rw [hmn]
  · filter_upwards [hcoe] with x hx hxn
    show Vae x = 0
    rw [hx]; simp [V, hxn]

/-- **Thesis, Proposition 5.3.** -/
theorem thesis_prop_5_3 (hiso : Imported.IsoTheorem) (h19 : Imported.SymmetricFunctional ψ)
    (hψ : IsGauge ψ) (hD : DisjointWeaklyNull (MSp (μγ ∞) ψ)) : ∃ s > 1, LowerGap ψ s := by
  by_contra hgap
  obtain ⟨φ, hφpos, hφ0, hφsym⟩ := h19 (thesis_lemma_5_2_zero ∞ ENNReal.zero_lt_top hψ hD)
    (thesis_lemma_5_2_top hψ hD) hgap
  -- a positive element seen by `φ`
  obtain ⟨u, hu0, hφu⟩ : ∃ u : MSp (μγ ∞) ψ, 0 ≤ u ∧ 0 < φ u := by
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
  choose v hv0 hvnorm hvsupp hvrearr using fun n => exists_copy hiso u n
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
  have hval : ∀ n, φ (v n) = φ u := fun n =>
    hφsym _ _ (hv0 n) hu0 (hvrearr n)
  have hlim := hD v ‖u‖ (fun n => (hvnorm n).le) hdis φ
  simp only [hval] at hlim
  exact hφu.ne' (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- **Thesis, Theorem 5.5 (ii), necessity.** If `M_ψ(0, ∞)` is Grothendieck, then (20) holds,
equivalently the endpoint conditions (21) (Lemma 3.32). -/
theorem thesis_theorem_5_5_ii_necessity (hiso : Imported.IsoTheorem)
    (h27 : Imported.Theorem27 (MSp (μγ ∞) ψ)) (h19 : Imported.SymmetricFunctional ψ)
    (hψ : IsGauge ψ) (hG : IsGrothendieck (MSp (μγ ∞) ψ)) : ∃ s > 1, LowerGap ψ s :=
  thesis_prop_5_3 hiso h19 hψ (h27.1 (thesis_prop_2_22 hG))

/-- **Thesis, Theorem 5.5 (ii)**: the characterization for `γ = ∞`. -/
theorem thesis_theorem_5_5_ii_iff (hiso : Imported.IsoTheorem)
    (hK : Imported.KuehnSufficiency (MSp (μγ ∞) ψ)) (h233 : Imported.Prop233 (MSp (μγ ∞) ψ))
    (h27 : Imported.Theorem27 (MSp (μγ ∞) ψ)) (h19 : Imported.SymmetricFunctional ψ)
    (hψ : IsGauge ψ) :
    IsGrothendieck (MSp (μγ ∞) ψ) ↔ ∃ s > 1, LowerGapAtZero ψ s ∧ LowerGapAtTop ψ s := by
  constructor
  · intro hG
    obtain ⟨s, hs, h⟩ := thesis_theorem_5_5_ii_necessity hiso h27 h19 hψ hG
    exact ⟨s, hs, (hψ.thesis_lemma_3_32 hs).1 h⟩
  · rintro ⟨s, hs, h0, htop⟩
    exact thesis_theorem_5_5_ii hiso hK h233 h27 hψ hs h0 htop

end GM
