import GrothendieckMarcinkiewicz.Lattice.CKDualCompact
import GrothendieckMarcinkiewicz.Lattice.Theorem213
import GrothendieckMarcinkiewicz.Lattice.Kakutani
import GrothendieckMarcinkiewicz.Lattice.KuehnLemmas

/-!
# Theorem 2.26 (Dunford–Pettis), the converse in every L-space

**Thesis, Theorem 2.26.** A bounded subset of an L-space is relatively weakly compact if and only if
it is almost order bounded. The direction "relatively weakly compact ⇒ almost order bounded" is
`thesis_theorem_2_26` (`Lattice/DunfordPettis`); here is the converse.

* Order intervals of an L-space are relatively weakly compact (`isRelWeaklyCompact_orderInterval_L`).
  The dual `E'` is an M-space with unit (Theorem 2.13), so `E' ≅ C(K)` (Kakutani); then
  `Λ y = (h ↦ (S⁻¹h)(y))` embeds `E` isometrically into `C(K)'`, mapping `[-u, u]` into the order
  interval `[-Λu, Λu]`, which is relatively weakly compact (`isRelWeaklyCompact_orderInterval`).
  Relative weak compactness pulls back along isometric embeddings (Eberlein–Šmulian, Hahn–Banach).
* Grothendieck's lemma (`isRelWeaklyCompact_of_forall_approx`) concludes.
-/

open Filter Topology Set MeasureTheory

namespace GM

/-- Relative weak compactness pulls back along a linear isometry. -/
theorem isRelWeaklyCompact_of_isometry {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W] (T : V →ₗᵢ[ℝ] W) {A : Set V}
    (h : IsRelWeaklyCompact (T '' A)) : IsRelWeaklyCompact A := by
  refine isRelWeaklyCompact_of_isRelWeaklySeqCompact fun x hx => ?_
  obtain ⟨φ, w, hφ, hw⟩ := isRelWeaklySeqCompact_of_isRelWeaklyCompact h (fun n => T (x n))
    fun n => ⟨x n, hx n, rfl⟩
  -- the limit lies in the (closed, convex) range
  have hrange : w ∈ range T := by
    by_contra hnot
    have hclosed : IsClosed (range T) := T.isometry.isClosedEmbedding.isClosed_range
    have hconv : Convex ℝ (range T) := by
      rw [show range T = (LinearMap.range T.toLinearMap : Set W) from rfl]
      exact (LinearMap.range T.toLinearMap).convex
    obtain ⟨f, r, hfw, hf⟩ := geometric_hahn_banach_point_closed hconv hclosed hnot
    have hlim := hw f
    have : r ≤ f w := ge_of_tendsto hlim (Eventually.of_forall fun k => (hf _ ⟨_, rfl⟩).le)
    linarith
  obtain ⟨z, rfl⟩ := hrange
  refine ⟨φ, z, hφ, fun g => ?_⟩
  -- extend `g ∘ T⁻¹` from the range
  set e := LinearEquiv.ofInjective T.toLinearMap T.injective
  set g₀ : LinearMap.range T.toLinearMap →ₗ[ℝ] ℝ := g.toLinearMap ∘ₗ e.symm.toLinearMap
  have hg₀ : ∀ a, g₀ ⟨T a, LinearMap.mem_range_self _ a⟩ = g a := fun a => by
    show g (e.symm ⟨T a, _⟩) = g a
    congr 1
    exact e.symm_apply_apply a
  have hbound : ∀ y : LinearMap.range T.toLinearMap, ‖g₀ y‖ ≤ ‖g‖ * ‖y‖ := by
    rintro ⟨_, a, rfl⟩
    show ‖g₀ ⟨T a, LinearMap.mem_range_self _ a⟩‖ ≤
      ‖g‖ * ‖(⟨T a, LinearMap.mem_range_self _ a⟩ : LinearMap.range T.toLinearMap)‖
    rw [hg₀]
    calc ‖g a‖ ≤ ‖g‖ * ‖a‖ := g.le_opNorm a
      _ = ‖g‖ * ‖(⟨T a, _⟩ : LinearMap.range T.toLinearMap)‖ := by
          rw [Submodule.coe_norm]; exact congrArg _ (T.norm_map a).symm
  obtain ⟨G, hG, -⟩ := exists_extension_norm_eq (LinearMap.range T.toLinearMap)
    (g₀.mkContinuous ‖g‖ hbound)
  have hGT : ∀ a, G (T a) = g a := fun a => by
    rw [hG ⟨T a, LinearMap.mem_range_self _ a⟩, LinearMap.mkContinuous_apply, hg₀]
  have := hw G
  simp only [hGT] at this
  exact this

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E] [CompleteSpace E]

/-- The dual of an L-space, with the norm functional as order unit (Theorem 2.13). -/
theorem hunit_dual_lSpace (hL : IsLSpace E) (f : LDual E) :
    ‖f‖ ≤ 1 ↔ |f| ≤ LDual.ofDual (lNormFun hL) := by
  rw [← LDual.norm_toDual, thesis_theorem_2_13_i hL, LDual.le_def]
  constructor
  · intro h x hx
    refine LDual.abs_apply_le_of hx fun y hy => ?_
    exact (le_abs_self _).trans (h x y hy)
  · intro h x y hyx
    have hx : 0 ≤ x := (abs_nonneg y).trans hyx
    calc |LDual.toDual f y| = |f y| := rfl
      _ ≤ |f| |y| := LDual.abs_apply_le f y
      _ ≤ |f| x := LDual.apply_mono (abs_nonneg f) hyx
      _ ≤ _ := h x hx

/-- Order intervals of an L-space are relatively weakly compact. -/
theorem isRelWeaklyCompact_orderInterval_L (hL : IsLSpace E) {u : E} (hu : 0 ≤ u) :
    IsRelWeaklyCompact {y : E | |y| ≤ u} := by
  obtain ⟨K, hTop, hC, hT2, S, hiso, hsup, -, hsurj⟩ := thesis_theorem_2_14 (hunit_dual_lSpace hL)
  letI : MeasurableSpace K := borel K
  haveI : BorelSpace K := ⟨rfl⟩
  have hinj : Function.Injective S := fun a b hab => by
    have : ‖S (a - b)‖ = 0 := by rw [map_sub, hab, sub_self, norm_zero]
    rw [hiso, norm_eq_zero, sub_eq_zero] at this; exact this
  set Se : LDual E ≃ₗ[ℝ] C(K, ℝ) := LinearEquiv.ofBijective S ⟨hinj, hsurj⟩
  have hSe : ∀ f, S (Se.symm f) = f := fun f => Se.apply_symm_apply f
  have hSsymm_sup : ∀ f f', Se.symm (f ⊔ f') = Se.symm f ⊔ Se.symm f' := fun f f' =>
    hinj (by rw [hSe, hsup, hSe, hSe])
  have hSabs : ∀ h, |Se.symm h| = Se.symm |h| := fun h => by
    have h1 : |h| = h ⊔ -h := rfl
    have h2 : |Se.symm h| = Se.symm h ⊔ -Se.symm h := rfl
    rw [h1, hSsymm_sup, map_neg, h2]
  have hSnorm : ∀ h, ‖Se.symm h‖ = ‖h‖ := fun h => by rw [← hiso, hSe]
  -- the embedding `Λ : E → C(K)'`
  have hbd : ∀ (y : E) (h : C(K, ℝ)), ‖Se.symm h y‖ ≤ ‖y‖ * ‖h‖ := fun y h => by
    calc ‖Se.symm h y‖ ≤ ‖LDual.toDual (Se.symm h)‖ * ‖y‖ := (LDual.toDual _).le_opNorm y
      _ = ‖y‖ * ‖h‖ := by rw [LDual.norm_toDual, hSnorm, mul_comm]
  set Λ0 : E →ₗ[ℝ] StrongDual ℝ C(K, ℝ) :=
    { toFun := fun y => LinearMap.mkContinuous
        { toFun := fun h => Se.symm h y
          map_add' := fun a b => by rw [map_add]; rfl
          map_smul' := fun c a => by rw [map_smul]; rfl } ‖y‖ fun h => hbd y h
      map_add' := fun a b => by ext h; simp
      map_smul' := fun c a => by ext h; simp }
  have hΛ0 : ∀ y h, Λ0 y h = Se.symm h y := fun y h => rfl
  have hΛnorm : ∀ y, ‖Λ0 y‖ = ‖y‖ := fun y => by
    refine le_antisymm ((Λ0 y).opNorm_le_bound (norm_nonneg _) fun h => by
      rw [hΛ0]; exact hbd y h) ?_
    obtain ⟨f, hf1, hfy⟩ := exists_dual_vector'' ℝ y
    have := (Λ0 y).le_opNorm (S (LDual.ofDual f))
    rw [hΛ0, show Se.symm (S (LDual.ofDual f)) = LDual.ofDual f from Se.symm_apply_apply _,
      LDual.ofDual_apply, hfy, hiso, LDual.norm_ofDual] at this
    calc ‖y‖ = ‖((‖y‖ : ℝ) : ℝ)‖ := by rw [Real.norm_of_nonneg (norm_nonneg _)]
      _ ≤ ‖Λ0 y‖ * ‖f‖ := by simpa using this
      _ ≤ ‖Λ0 y‖ * 1 := by gcongr
      _ = ‖Λ0 y‖ := mul_one _
  set Λ : E →ₗᵢ[ℝ] StrongDual ℝ C(K, ℝ) := { Λ0 with norm_map' := hΛnorm }
  -- the image of the order interval lies in an order interval of `C(K)'`
  have hΛu : IsPosFun (Λ u) := fun h hh => by
    show 0 ≤ Se.symm h u
    have : 0 ≤ Se.symm h := by
      have := hSabs h
      rw [abs_of_nonneg hh] at this
      rw [← this]; exact abs_nonneg _
    exact LDual.apply_nonneg this hu
  have hsub : Λ '' {y : E | |y| ≤ u} ⊆ {ν : StrongDual ℝ C(K, ℝ) | ∀ f, |ν f| ≤ Λ u |f|} := by
    rintro _ ⟨y, hy, rfl⟩ f
    show |Se.symm f y| ≤ Se.symm |f| u
    rw [← hSabs]
    calc |Se.symm f y| ≤ |Se.symm f| |y| := LDual.abs_apply_le _ y
      _ ≤ |Se.symm f| u := LDual.apply_mono (abs_nonneg _) hy
  have hK := isRelWeaklyCompact_orderInterval (Λ u) hΛu
  refine isRelWeaklyCompact_of_isometry (W := StrongDual ℝ C(K, ℝ)) Λ ?_
  -- a subset of a relatively weakly compact set
  unfold IsRelWeaklyCompact at hK ⊢
  exact hK.of_isClosed_subset isClosed_closure (closure_mono (image_mono hsub))

/-- **Thesis, Theorem 2.26 (Dunford–Pettis), converse**: in an L-space, almost order bounded sets
are relatively weakly compact. -/
theorem thesis_theorem_2_26_converse (hL : IsLSpace E) {A : Set E} (hA : IsAlmostOrderBounded A) :
    IsRelWeaklyCompact A := by
  refine isRelWeaklyCompact_of_forall_approx fun ε hε => ?_
  obtain ⟨u, hu, hu'⟩ := hA ε hε
  refine ⟨{y : E | |y| ≤ u}, isRelWeaklyCompact_orderInterval_L hL hu, fun a ha => ?_⟩
  obtain ⟨b, c, rfl, hb, hc⟩ := hu' a ha
  exact ⟨b, hb, by rw [add_sub_cancel_left]; exact hc⟩

/-- **Thesis, Theorem 2.26 (Dunford–Pettis)**: a subset of an L-space is relatively weakly compact
if and only if it is almost order bounded. -/
theorem thesis_theorem_2_26_iff (hL : IsLSpace E) {A : Set E} :
    IsRelWeaklyCompact A ↔ IsAlmostOrderBounded A :=
  ⟨thesis_theorem_2_26' hL, thesis_theorem_2_26_converse hL⟩

end GM
