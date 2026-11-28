import GrothendieckMarcinkiewicz.Lattice.LSpace
import GrothendieckMarcinkiewicz.Lattice.Dual

/-!
# Theorem 2.13: duals of L-spaces and M-spaces

**Thesis, Theorem 2.13.** (1) The dual of an L-space is an M-space with order unit. (2) The dual of
an M-space is an L-space.

The dual is not given a lattice structure in this development; order statements about functionals
are phrased through their values (Riesz–Kantorovich), as elsewhere (`IsPosFun`, `FDisjoint`).

* (1) `thesis_theorem_2_13_i`: on an L-space the norm extends from the positive cone to a positive
  functional `lNormFun` (`lNormFun x = ‖x⁺‖ - ‖x⁻‖`), and the dual unit ball is the order interval
  `[-e, e]` for `e = lNormFun`: `‖f‖ ≤ 1` iff `|f y| ≤ e x` whenever `|y| ≤ x` (that is `|f| ≤ e`
  by the Riesz–Kantorovich formula). So `e` is an order unit of `E'` and the dual norm is the order
  unit norm, which makes `E'` an M-space with unit `e` (Lemma 2.12).
* (2) `thesis_theorem_2_13_ii`, for an M-space with order unit `u` and the order unit norm (the case
  used in the thesis, for principal ideals `E_u`): a positive functional has norm `f u`, so the norm
  is additive on the positive cone of the dual.
-/

open Filter Topology

namespace GM

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

/-! ### (2) The dual of an M-space with order unit -/

section MSpace

variable {u : E} (hunit : ∀ x : E, ‖x‖ ≤ 1 ↔ |x| ≤ u)
include hunit

theorem nonneg_of_unit : 0 ≤ u := by
  have := (hunit 0).1 (by simp)
  rwa [abs_zero] at this

theorem abs_le_norm_smul_unit (x : E) : |x| ≤ ‖x‖ • u := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [abs_zero, norm_zero, zero_smul]
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h2 := (hunit _).1 h1
  rw [abs_smul', abs_of_pos (inv_pos.2 hn)] at h2
  have h3 := smul_le_smul_of_nonneg' h2 hn.le
  rwa [smul_smul, mul_inv_cancel₀ hn.ne', one_smul] at h3

/-- On an M-space with order unit `u`, a positive functional has norm `f u`. -/
theorem norm_eq_apply_unit {f : StrongDual ℝ E} (hf : IsPosFun f) : ‖f‖ = f u := by
  have hu0 := nonneg_of_unit hunit
  have hu1 : ‖u‖ ≤ 1 := (hunit u).2 (by rw [abs_of_nonneg hu0])
  apply le_antisymm
  · refine f.opNorm_le_bound (hf u hu0) fun x => ?_
    rw [Real.norm_eq_abs]
    calc |f x| ≤ f |x| := hf.le_abs x
      _ ≤ f (‖x‖ • u) := hf.mono_apply (abs_le_norm_smul_unit hunit x)
      _ = f u * ‖x‖ := by rw [map_smul, smul_eq_mul, mul_comm]
  · calc f u ≤ ‖f u‖ := Real.le_norm_self _
      _ ≤ ‖f‖ * ‖u‖ := f.le_opNorm u
      _ ≤ ‖f‖ * 1 := by gcongr
      _ = ‖f‖ := mul_one _

/-- **Thesis, Theorem 2.13 (2)**, for an M-space with order unit: the norm of the dual is additive
on positive functionals, so the dual is an L-space. -/
theorem thesis_theorem_2_13_ii {f g : StrongDual ℝ E} (hf : IsPosFun f) (hg : IsPosFun g) :
    ‖f + g‖ = ‖f‖ + ‖g‖ := by
  have hfg : IsPosFun (f + g) := fun x hx => by
    simp only [add_apply]; exact add_nonneg (hf x hx) (hg x hx)
  rw [norm_eq_apply_unit hunit hfg, norm_eq_apply_unit hunit hf, norm_eq_apply_unit hunit hg,
    add_apply]

end MSpace

/-! ### (1) The dual of an L-space -/

section LSpace

variable (hL : IsLSpace E)
include hL

/-- On an L-space, `‖p‖ - ‖q‖` depends only on `p - q` for `p, q ≥ 0`. -/
theorem norm_sub_norm_eq {p q p' q' : E} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp' : 0 ≤ p') (hq' : 0 ≤ q') (h : p - q = p' - q') : ‖p‖ - ‖q‖ = ‖p'‖ - ‖q'‖ := by
  have h1 : p + q' = p' + q := by
    calc p + q' = (p - q) + q + q' := by abel
      _ = (p' - q') + q + q' := by rw [h]
      _ = p' + q := by abel
  have h2 := hL p q' hp hq'
  have h3 := hL p' q hp' hq
  rw [h1] at h2
  linarith

/-- The norm on an L-space, extended linearly from the positive cone. -/
noncomputable def lNormFun : StrongDual ℝ E :=
  LinearMap.mkContinuous
    { toFun := fun x => ‖x⁺‖ - ‖x⁻‖
      map_add' := fun x y => by
        have := norm_sub_norm_eq hL (posPart_nonneg (x + y)) (negPart_nonneg (x + y))
          (add_nonneg (posPart_nonneg x) (posPart_nonneg y))
          (add_nonneg (negPart_nonneg x) (negPart_nonneg y)) (by
            rw [posPart_sub_negPart, add_sub_add_comm, posPart_sub_negPart, posPart_sub_negPart])
        rw [this, hL _ _ (posPart_nonneg x) (posPart_nonneg y),
          hL _ _ (negPart_nonneg x) (negPart_nonneg y)]
        ring
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rcases le_or_gt 0 c with hc | hc
        · have := norm_sub_norm_eq hL (posPart_nonneg (c • x)) (negPart_nonneg (c • x))
            (smul_nonneg_of_nonneg (posPart_nonneg x) hc)
            (smul_nonneg_of_nonneg (negPart_nonneg x) hc) (by
              rw [posPart_sub_negPart, ← smul_sub, posPart_sub_negPart])
          rw [this, norm_smul, norm_smul, Real.norm_of_nonneg hc]
          ring
        · have hc' : 0 ≤ -c := by linarith
          have := norm_sub_norm_eq hL (posPart_nonneg (c • x)) (negPart_nonneg (c • x))
            (smul_nonneg_of_nonneg (negPart_nonneg x) hc')
            (smul_nonneg_of_nonneg (posPart_nonneg x) hc') (by
              rw [posPart_sub_negPart, ← smul_sub, neg_smul, ← smul_neg, neg_sub,
                posPart_sub_negPart])
          rw [this, norm_smul, norm_smul, Real.norm_of_nonneg hc']
          ring } 1 fun x => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Real.norm_eq_abs]
    calc |‖x⁺‖ - ‖x⁻‖| ≤ ‖x⁺‖ + ‖x⁻‖ := by
          rw [abs_le]; constructor <;> linarith [norm_nonneg x⁺, norm_nonneg x⁻]
      _ = ‖x⁺ + x⁻‖ := (hL _ _ (posPart_nonneg x) (negPart_nonneg x)).symm
      _ = ‖x‖ := by rw [posPart_add_negPart, norm_abs_eq_norm]

theorem lNormFun_apply (x : E) : lNormFun hL x = ‖x⁺‖ - ‖x⁻‖ := rfl

theorem lNormFun_apply_of_nonneg {x : E} (hx : 0 ≤ x) : lNormFun hL x = ‖x‖ := by
  rw [lNormFun_apply, posPart_eq_self.2 hx, negPart_eq_zero.2 hx, norm_zero, sub_zero]

theorem isPosFun_lNormFun : IsPosFun (lNormFun hL) := fun x hx => by
  rw [lNormFun_apply_of_nonneg hL hx]; exact norm_nonneg x

/-- **Thesis, Theorem 2.13 (1).** On an L-space, the dual unit ball is the order interval
`[-e, e]` of the norm functional `e = lNormFun`: `‖f‖ ≤ 1` iff `|f| ≤ e`, i.e. `|f y| ≤ e x`
whenever `|y| ≤ x` (Riesz–Kantorovich). -/
theorem thesis_theorem_2_13_i (f : StrongDual ℝ E) :
    ‖f‖ ≤ 1 ↔ ∀ x y : E, |y| ≤ x → |f y| ≤ lNormFun hL x := by
  constructor
  · intro hf x y hyx
    have hx : 0 ≤ x := (abs_nonneg y).trans hyx
    rw [lNormFun_apply_of_nonneg hL hx, ← Real.norm_eq_abs]
    calc ‖f y‖ ≤ ‖f‖ * ‖y‖ := f.le_opNorm y
      _ ≤ 1 * ‖x‖ := by
          gcongr
          exact norm_le_norm_of_abs_le_abs (by rwa [abs_of_nonneg hx])
      _ = ‖x‖ := one_mul _
  · intro h
    refine f.opNorm_le_bound zero_le_one fun y => ?_
    have := h |y| y le_rfl
    rw [lNormFun_apply_of_nonneg hL (abs_nonneg y), norm_abs_eq_norm] at this
    rw [Real.norm_eq_abs, one_mul]; exact this

/-- The norm functional is an order unit of the dual: `|f| ≤ ‖f‖ e`. -/
theorem abs_apply_le_norm_mul_lNormFun (f : StrongDual ℝ E) {x y : E} (hyx : |y| ≤ x) :
    |f y| ≤ ‖f‖ * lNormFun hL x := by
  have hx : 0 ≤ x := (abs_nonneg y).trans hyx
  rw [lNormFun_apply_of_nonneg hL hx, ← Real.norm_eq_abs]
  calc ‖f y‖ ≤ ‖f‖ * ‖y‖ := f.le_opNorm y
    _ ≤ ‖f‖ * ‖x‖ := by
        gcongr
        exact norm_le_norm_of_abs_le_abs (by rwa [abs_of_nonneg hx])

end LSpace

end GM
