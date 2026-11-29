import GrothendieckMarcinkiewicz.Space.NecessityZero

/-!
# Lemma 5.4

**Thesis, Lemma 5.4.** For `γ < ∞`, the dual of `M_ψ(0, γ)` has order continuous norm if and only
if condition (23) holds: `lim inf_{t ↓ 0} M_ψ(s, t) > 1` for some `s > 1`.

* Necessity: dual order continuity gives disjoint weakly null sequences (Theorem 2.7), and then
  (23) (`lowerGapAtZero_of_disjointWeaklyNull`, the repaired argument of `Space/NecessityZero`).
* Sufficiency: under (23), the gauge `ψ(t) + t` satisfies (20) and gives the same space with an
  equivalent norm; there bounded disjoint sequences are weakly null (Theorem 5.1), and this passes
  to `M_ψ(0, γ)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GM

variable {ψ : ℝ → ℝ}

/-- Bounded disjoint sequences are weakly null in `M_{ψ₂}` when they are so in `M_{ψ₁}` and the two
norms are equivalent. -/
theorem MSp.disjointWeaklyNull_of_comparable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {ψ₁ ψ₂ : ℝ → ℝ} {K₁ K₂ : ℝ} (hK₂ : 0 < K₂)
    (h₁ : ∀ f : X →ₘ[μ] ℝ, mnorm μ ψ₁ f ≤ ENNReal.ofReal K₁ * mnorm μ ψ₂ f)
    (h₂ : ∀ f : X →ₘ[μ] ℝ, mnorm μ ψ₂ f ≤ ENNReal.ofReal K₂ * mnorm μ ψ₁ f)
    (hW : DisjointWeaklyNull (MSp μ ψ₁)) : DisjointWeaklyNull (MSp μ ψ₂) := by
  intro u C hC hdis φ
  let v : ℕ → MSp μ ψ₁ := fun n =>
    ⟨(u n).1, lt_of_le_of_lt (h₁ _) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (u n).2)⟩
  let ι0 : MSp μ ψ₁ →ₗ[ℝ] MSp μ ψ₂ :=
    { toFun := fun f => ⟨f.1, lt_of_le_of_lt (h₂ _) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top f.2)⟩
      map_add' := fun f g => Subtype.ext (by simp only [Submodule.coe_add])
      map_smul' := fun c f => Subtype.ext (by simp only [Submodule.coe_smul, RingHom.id_apply]) }
  have hι0 : ∀ f, ‖ι0 f‖ ≤ K₂ * ‖f‖ := fun f => by
    rw [MSp.norm_def, MSp.norm_def]
    calc (mnorm μ ψ₂ f.1).toReal ≤ (ENNReal.ofReal K₂ * mnorm μ ψ₁ f.1).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top f.2).ne (h₂ _)
      _ = K₂ * (mnorm μ ψ₁ f.1).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK₂.le]
  let ι := ι0.mkContinuous K₂ hι0
  have hιv : ∀ n, ι (v n) = u n := fun n => Subtype.ext rfl
  have hvb : ∀ n, ‖v n‖ ≤ max K₁ 0 * C := fun n => by
    rw [MSp.norm_def]
    calc (mnorm μ ψ₁ (u n).1).toReal ≤ (ENNReal.ofReal K₁ * mnorm μ ψ₂ (u n).1).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (u n).2).ne (h₁ _)
      _ = max K₁ 0 * ‖u n‖ := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal', MSp.norm_def]
      _ ≤ max K₁ 0 * C := mul_le_mul_of_nonneg_left (hC n) (le_max_right _ _)
  have key : ∀ {ψ : ℝ → ℝ} (a b : MSp μ ψ),
      LDisjoint a b ↔ |(a : X →ₘ[μ] ℝ)| ⊓ |(b : X →ₘ[μ] ℝ)| = 0 := fun a b => by
    unfold LDisjoint
    rw [← MSp.coe_abs, ← MSp.coe_abs, ← MSp.coe_inf, ← ZeroMemClass.coe_zero (MSubmodule μ _),
      Subtype.coe_inj]
  have hvdis : Pairwise fun i j => LDisjoint (v i) (v j) := fun i j hij =>
    (key (v i) (v j)).2 ((key (u i) (u j)).1 (hdis hij))
  have := hW v _ hvb hvdis (φ.comp ι)
  simpa only [ContinuousLinearMap.comp_apply, hιv] using this

/-- **Thesis, Lemma 5.4.** -/
theorem thesis_lemma_5_4 {γr : ℝ} (hγr : 0 < γr) (hψ : IsGauge ψ) :
    DualOrderContinuous (MSp (μγ (ENNReal.ofReal γr)) ψ) ↔ ∃ s > 1, LowerGapAtZero ψ s := by
  constructor
  · intro hD
    exact lowerGapAtZero_of_disjointWeaklyNull hγr hψ (disjointWeaklyNull_of_dualOrderContinuous hD)
  · rintro ⟨s, hs, h0⟩
    refine dualOrderContinuous_of_disjointWeaklyNull ?_
    have hW := MSp.disjointWeaklyNull (μ := μγ (ENNReal.ofReal γr)) hψ.add_id
      ⟨s, hs, hψ.lowerGap_add_id hs h0⟩
    have hμ : (μγ (ENNReal.ofReal γr)) univ = ENNReal.ofReal γr := by
      rw [Measure.restrict_apply_univ, volume_Iγ]
    have hψγ := hψ.pos hγr
    set K' : ℝ := 1 + γr / ψ γr
    have hK' : 0 < K' := by positivity
    -- `mnorm (ψ + t) ≤ mnorm ψ` and `mnorm ψ ≤ K' mnorm (ψ + t)`
    have hA : ∀ f : ℝ →ₘ[μγ (ENNReal.ofReal γr)] ℝ,
        mnorm (μγ (ENNReal.ofReal γr)) (fun t => ψ t + t) f ≤
          ENNReal.ofReal 1 * mnorm (μγ (ENNReal.ofReal γr)) ψ f := fun f =>
      marcNorm_le_of_le_on hψ.add_id hψ hγr hμ one_pos
        (fun t ht _ => by simp only [one_mul]; linarith) _
    have hB : ∀ f : ℝ →ₘ[μγ (ENNReal.ofReal γr)] ℝ,
        mnorm (μγ (ENNReal.ofReal γr)) ψ f ≤
          ENNReal.ofReal K' * mnorm (μγ (ENNReal.ofReal γr)) (fun t => ψ t + t) f := fun f =>
      marcNorm_le_of_le_on hψ hψ.add_id hγr hμ hK' (fun t ht htγ => by
        have h := hψ.div_anti ht htγ
        rw [div_le_div_iff₀ hγr ht] at h
        have : t ≤ γr / ψ γr * ψ t := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hψγ]; linarith
        show ψ t + t ≤ (1 + γr / ψ γr) * ψ t
        linarith) _
    exact MSp.disjointWeaklyNull_of_comparable hK' hA hB hW

end GM
