import GrothendieckMarcinkiewicz.Lattice.SignedRMK
import GrothendieckMarcinkiewicz.Lattice.DualPIdeal

/-!
# Corollary 2.20

**Thesis, Corollary 2.20.** The dual of a principal ideal `E_u` of a Banach lattice is an L-space
(`isLSpace_dual_pIdeal`) and is represented by regular signed measures: `E_u ≅ C(K)` (Kakutani,
Theorem 2.14), and every `φ ∈ E_u'` is `x ↦ ∫ S x dμ₁ - ∫ S x dμ₂` with `μ₁ ⟂ μ₂` finite regular and
`‖φ‖ = μ₁(K) + μ₂(K)` (Theorem 2.19) (`thesis_corollary_2_20`). The thesis also identifies the dual
with a concrete `L¹(μ)` (Theorem 2.15); that part is not formalized.
-/

open MeasureTheory Set

namespace GM

universe uE

variable {E : Type uE} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E] [CompleteSpace E]

/-- **Thesis, Corollary 2.20.** -/
theorem thesis_corollary_2_20 (u : E) [Fact (0 ≤ u)] :
    IsLSpace (LDual (PIdeal u)) ∧
    ∃ (K : Type uE) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : MeasurableSpace K) (_ : BorelSpace K) (S : PIdeal u →ₗ[ℝ] C(K, ℝ)),
      (∀ x, ‖S x‖ = ‖x‖) ∧ (∀ a b, S (a ⊔ b) = S a ⊔ S b) ∧ S PIdeal.unit = 1 ∧
      Function.Surjective S ∧
      ∀ φ : StrongDual ℝ (PIdeal u), ∃ μ₁ μ₂ : Measure K, IsFiniteMeasure μ₁ ∧
        IsFiniteMeasure μ₂ ∧ μ₁.Regular ∧ μ₂.Regular ∧ μ₁ ⟂ₘ μ₂ ∧
        (∀ x, φ x = (∫ k, S x k ∂μ₁) - ∫ k, S x k ∂μ₂) ∧ ‖φ‖ = μ₁.real univ + μ₂.real univ := by
  refine ⟨isLSpace_dual_pIdeal u, ?_⟩
  obtain ⟨K, hT, hC, hT2, S, hiso, hsup, hS1, hsurj⟩ :=
    thesis_theorem_2_14 (PIdeal.hunit (u := u))
  letI : MeasurableSpace K := borel K
  haveI : BorelSpace K := ⟨rfl⟩
  refine ⟨K, hT, hC, hT2, borel K, ⟨rfl⟩, S, hiso, hsup, hS1, hsurj, fun φ => ?_⟩
  have hinj : Function.Injective S := fun a b hab => by
    have : ‖S (a - b)‖ = 0 := by rw [map_sub, hab, sub_self, norm_zero]
    rw [hiso, norm_eq_zero, sub_eq_zero] at this; exact this
  set Se : PIdeal u ≃ₗ[ℝ] C(K, ℝ) := LinearEquiv.ofBijective S ⟨hinj, hsurj⟩
  have hSe : ∀ f, S (Se.symm f) = f := fun f => Se.apply_symm_apply f
  set ν : StrongDual ℝ C(K, ℝ) := LinearMap.mkContinuous (φ.toLinearMap ∘ₗ Se.symm.toLinearMap)
    ‖φ‖ fun f => by
      show ‖φ (Se.symm f)‖ ≤ ‖φ‖ * ‖f‖
      calc ‖φ (Se.symm f)‖ ≤ ‖φ‖ * ‖Se.symm f‖ := φ.le_opNorm _
        _ = ‖φ‖ * ‖f‖ := by rw [← hiso, hSe]
  have hν : ∀ x, ν (S x) = φ x := fun x => by
    show φ (Se.symm (S x)) = φ x
    congr 1; exact Se.symm_apply_apply x
  obtain ⟨μ₁, μ₂, h1, h2, h3, h4, h5, hrep, hnorm⟩ := thesis_theorem_2_19 ν
  have hnormeq : ‖φ‖ = ‖ν‖ := by
    apply le_antisymm
    · refine φ.opNorm_le_bound (ContinuousLinearMap.opNorm_nonneg ν) fun x => ?_
      rw [← hν, ← hiso]; exact ν.le_opNorm _
    · exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
  exact ⟨μ₁, μ₂, h1, h2, h3, h4, h5, fun x => by rw [← hν, hrep], hnormeq.trans hnorm⟩

end GM
