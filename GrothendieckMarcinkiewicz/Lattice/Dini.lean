import GrothendieckMarcinkiewicz.Lattice.Theorem27

/-!
# Lemma 2.4 (Dini) and Proposition 2.22 along the thesis

**Thesis, Lemma 2.4.** Decreasing weakly null sequences are norm null. The proof follows the
thesis: `0` lies in the weak closure of the convex hull of the sequence, hence in its norm
closure by **Mazur's theorem** (Mathlib, `Convex.toWeakSpace_closure`); a convex combination
`Σ αₘ u_{nₘ}` of norm `< ε` dominates `u_{n_M}`, and the norm is monotone.

The lemma is proved for an ordered cone in a normed space (`dini_cone`): this covers a Banach
lattice (`thesis_lemma_2_4`) and the positive cone of its dual, which is how the thesis applies it
in **Proposition 2.22** (`thesis_prop_2_22_via_lemma_2_4`). The earlier proof of Proposition 2.22
(`thesis_prop_2_22`, Hahn–Banach separation directly in the dual) is kept.
-/

open Filter Topology Set

namespace GM

section Cone

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A sequence tending weakly to `0` (against every continuous functional) tends to `0` in the
weak topology. -/
theorem tendsto_toWeakSpace_of_forall {u : ℕ → V}
    (hu : ∀ φ : StrongDual ℝ V, Tendsto (fun n => φ (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => toWeakSpace ℝ V (u n)) atTop (𝓝 0) := by
  have hB : Function.Injective (topDualPairing ℝ V).flip := fun x y hxy =>
    SeparatingDual.eq_iff_forall_dual_eq.2 fun g => by
      have := LinearMap.congr_fun hxy g
      simpa using this
  refine (WeakBilin.tendsto_iff_forall_eval_tendsto (B := (topDualPairing ℝ V).flip) hB).2
    fun φ => ?_
  show Tendsto (fun i => φ (u i)) atTop (𝓝 (φ 0))
  rw [map_zero]
  exact hu φ

/-- **Dini's lemma for an ordered cone** (thesis Lemma 2.4, in the form needed in the dual). Let
`P` be a convex cone on which the norm is monotone. A sequence with `P (u n)` and
`P (u n - u (n + 1))` that is weakly null is norm null. -/
theorem dini_cone (P : V → Prop) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (c : ℝ) a, 0 ≤ c → P a → P (c • a)) (hzero : P 0)
    (hmono : ∀ a b, P a → P (b - a) → ‖a‖ ≤ ‖b‖) {u : ℕ → V} (hu : ∀ n, P (u n))
    (hdec : ∀ n, P (u n - u (n + 1)))
    (hw : ∀ φ : StrongDual ℝ V, Tendsto (fun n => φ (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => ‖u n‖) atTop (𝓝 0) := by
  -- `P (u n - u m)` for `n ≤ m`
  have hdec' : ∀ n m, n ≤ m → P (u n - u m) := by
    intro n m hnm
    induction hnm with
    | refl => rw [sub_self]; exact hzero
    | @step k _ ih =>
      have := hadd _ _ ih (hdec k)
      rwa [sub_add_sub_cancel] at this
  set s := convexHull ℝ (range u)
  -- `0` is in the weak closure of `s`, hence in its norm closure (Mazur)
  have h0weak : (0 : WeakSpace ℝ V) ∈ closure (toWeakSpace ℝ V '' s) :=
    mem_closure_of_tendsto (tendsto_toWeakSpace_of_forall hw)
      (Eventually.of_forall fun n => ⟨u n, subset_convexHull ℝ _ ⟨n, rfl⟩, rfl⟩)
  rw [← (convex_convexHull ℝ (range u)).toWeakSpace_closure ℝ] at h0weak
  obtain ⟨z, hz, hz0⟩ := h0weak
  have hz0' : z = 0 := (toWeakSpace ℝ V).injective (by rw [hz0, map_zero])
  rw [hz0'] at hz
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, hys, hy⟩ := Metric.mem_closure_iff.1 hz ε hε
  rw [dist_zero_left] at hy
  -- `y = Σ αᵢ u_{nᵢ}` dominates `u_N` for `N ≥ all nᵢ`
  obtain ⟨ι, _, w, z', hw0, hw1, hz', rfl⟩ := mem_convexHull_iff_exists_fintype.1 hys
  choose idx hidx using fun i => hz' i
  set N := Finset.univ.sup idx
  have hN : ∀ i, idx i ≤ N := fun i => Finset.le_sup (Finset.mem_univ i)
  have hdom : P ((∑ i, w i • z' i) - u N) := by
    have hrw : (∑ i, w i • z' i) - u N = ∑ i, w i • (u (idx i) - u N) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, hidx]
    rw [hrw]
    refine Finset.sum_induction _ P (fun a b => hadd a b) hzero fun i _ => ?_
    exact hsmul _ _ (hw0 i) (hdec' _ _ (hN i))
  have huN : ‖u N‖ < ε := lt_of_le_of_lt (hmono _ _ (hu N) hdom) hy
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_zero_right, norm_norm]
  exact lt_of_le_of_lt (hmono _ _ (hu n) (hdec' N n hn)) huN

end Cone

/-! ### Lemma 2.4 in a Banach lattice -/

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

/-- **Thesis, Lemma 2.4.** A decreasing sequence of positive elements of a Banach lattice that is
weakly null is norm null. -/
theorem thesis_lemma_2_4 {u : ℕ → E} (hu : ∀ n, 0 ≤ u n) (hdec : ∀ n, u (n + 1) ≤ u n)
    (hw : ∀ φ : StrongDual ℝ E, Tendsto (fun n => φ (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => ‖u n‖) atTop (𝓝 0) := by
  have hsm : ∀ (c : ℝ) (a : E), 0 ≤ c → 0 ≤ a → 0 ≤ c • a := fun c a hc ha =>
    smul_nonneg_of_nonneg ha hc
  exact dini_cone (fun a => 0 ≤ a) (fun a b ha hb => add_nonneg ha hb) (fun c a hc ha => hsm c a hc ha)
    le_rfl (fun a b ha hab => norm_le_norm_of_abs_le_abs (by
      rw [abs_of_nonneg ha, abs_of_nonneg (by simpa using add_nonneg ha hab)]
      simpa using hab)) hu (fun n => sub_nonneg.2 (hdec n)) hw

/-! ### Proposition 2.22 along the thesis -/

/-- **Thesis, Proposition 2.22, with the thesis's proof**: a decreasing sequence of positive
functionals with infimum `0` is weak* null, hence weakly null by the Grothendieck property, hence
norm null by Lemma 2.4 applied in the dual. -/
theorem thesis_prop_2_22_via_lemma_2_4 (hE : IsGrothendieck E) : DualOrderContinuous E := by
  intro f hpos hdec hlim
  have hweak := hE f (weakStar_null_of_cone hlim)
  refine dini_cone (V := StrongDual ℝ E) IsPosFun (fun a b ha hb x hx => ?_)
    (fun c a hc ha x hx => ?_) (fun x _ => le_rfl) (fun a b ha hab => ?_) hpos
    (fun n x hx => ?_) hweak
  · simp only [add_apply]; exact add_nonneg (ha x hx) (hb x hx)
  · simp only [smul_apply, smul_eq_mul]; exact mul_nonneg hc (ha x hx)
  · exact ha.norm_mono fun x hx => by
      have := hab x hx
      simp only [sub_apply, sub_nonneg] at this
      exact this
  · simp only [sub_apply, sub_nonneg]; exact hdec n x hx

end GM
