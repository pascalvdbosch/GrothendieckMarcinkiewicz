import GrothendieckMarcinkiewicz.Space.Necessity

/-!
# Proposition 5.3 and necessity in Theorem 5.5 (ii)

Disjoint copies of one element of `M_ψ(0, ∞)` with the same rearrangement, built from the
isomorphism theorem (used for Proposition 5.3 in `Space/Prop53Free.lean`): `(0, ∞)` is split into the disjoint sets
`Aₙ = {x > 0 : (unpair ⌊x⌋).1 = n}` of infinite measure, each isomorphic to `(0, ∞)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GM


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
theorem exists_copy (u : MSp (μγ ∞) ψ) (n : ℕ) :
    ∃ v : MSp (μγ ∞) ψ, 0 ≤ v ∧ ‖v‖ = ‖u‖ ∧
      (∀ᵐ x ∂(μγ ∞), x ∉ piece n → (v : ℝ →ₘ[μγ ∞] ℝ) x = 0) ∧
      rearr (μγ ∞) (fun x => ‖(v : ℝ →ₘ[μγ ∞] ℝ) x‖ₑ) =
        rearr (μγ ∞) (fun x => ‖(u : ℝ →ₘ[μγ ∞] ℝ) x‖ₑ) := by
  obtain ⟨e⟩ := isoTheorem_pos (measurableSet_Iγ ∞) (measurableSet_piece n) inter_subset_right
    ((piece_subset n).trans inter_subset_right)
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

end GM
