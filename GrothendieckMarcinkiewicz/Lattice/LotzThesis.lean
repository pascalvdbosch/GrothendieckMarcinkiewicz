import GrothendieckMarcinkiewicz.Lattice.Lotz
import GrothendieckMarcinkiewicz.Lattice.DualLattice
import GrothendieckMarcinkiewicz.Lattice.LSpace
import GrothendieckMarcinkiewicz.Banach.WeakTopology

/-!
# Lemma 2.32 and Theorem 2.34 along the thesis

* **Thesis, Lemma 2.32** (`thesis_lemma_2_32`): for an `ℓ¹`-basic sequence `(u'ₙ)` in `E'` there is
  `δ > 0` such that every finite `A ⊆ ℕ` has `u_A ∈ E`, `‖u_A‖ ≤ 1`, with `u'ₙ(u_A) > δ` for
  `n ∈ A`. As in the thesis: the functional `Σ αₙ u'ₙ ↦ Σ αₙ` on the span is bounded by `1/c`
  (`c` the lower `ℓ¹` constant), it extends to `v'' ∈ E''` (Hahn–Banach), and Goldstine's
  theorem gives `u_A`.
* **Thesis, Theorem 2.34, with the thesis's proof** (`thesis_theorem_2_34_via_lemma_2_31`): a weak*
  null disjoint sequence of positive functionals that is not weakly null has an `ℓ¹`-basic
  subsequence (Lemma 2.31, applied in the dual Banach lattice `LDual E`); Lemma 2.32 gives the
  norming vectors, and the rest is Lotz's argument (`lotz_core`, with Proposition 2.33).
-/

open Filter Topology Set Finset

namespace GM

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

/-- **Thesis, Lemma 2.32.** -/
theorem thesis_lemma_2_32 (u : ℕ → LDual E) (hu : IsL1Basic u) :
    ∃ δ > 0, ∀ A : Finset ℕ, ∃ x : E, ‖x‖ ≤ 1 ∧ ∀ n ∈ A, δ < u n x := by
  classical
  obtain ⟨c, hc, C, hbound⟩ := hu
  set b : ℕ → StrongDual ℝ E := fun n => LDual.toDual (u n)
  -- the lower `ℓ¹` estimate for finitely supported coefficients
  have hlow : ∀ (s : Finset ℕ) (g : ℕ → ℝ), c * ∑ i ∈ s, |g i| ≤ ‖∑ i ∈ s, g i • b i‖ := by
    intro s g
    set N := s.sup id + 1
    have hsN : s ⊆ range N := fun i hi => mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) hi))
    set α : ℕ → ℝ := fun n => if n ∈ s then g n else 0
    have h1 : ∑ n ∈ range N, α n • u n = ∑ i ∈ s, g i • u i := by
      rw [← sum_subset hsN (fun n _ hn => by simp [α, hn])]
      exact sum_congr rfl fun n hn => by simp [α, hn]
    have h2 : ∑ n ∈ range N, |α n| = ∑ i ∈ s, |g i| := by
      rw [← sum_subset hsN (fun n _ hn => by simp [α, hn])]
      exact sum_congr rfl fun n hn => by simp [α, hn]
    have := (hbound N α).1
    rw [h1, h2] at this
    exact this
  -- linear independence
  have hli : LinearIndependent ℝ b := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have := hlow s g
    rw [hg, norm_zero] at this
    have hsum : ∑ i ∈ s, |g i| = 0 := le_antisymm
      ((mul_le_mul_iff_of_pos_left hc).1 (by simpa using this)) (sum_nonneg fun _ _ => abs_nonneg _)
    exact abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 hsum i hi)
  -- the coefficient-sum functional on the span
  set W := Submodule.span ℝ (range b)
  set ℓ : W →ₗ[ℝ] ℝ := (Finsupp.lsum ℝ fun _ : ℕ => (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) ∘ₗ hli.repr
  have hℓb : ∀ n, ℓ ⟨b n, Submodule.subset_span ⟨n, rfl⟩⟩ = 1 := fun n => by
    simp only [ℓ, LinearMap.comp_apply]
    rw [hli.repr_eq_single n _ rfl]
    simp
  have hℓbound : ∀ w : W, ‖ℓ w‖ ≤ c⁻¹ * ‖w‖ := by
    intro w
    set f := hli.repr w
    have hw : (w : StrongDual ℝ E) = ∑ i ∈ f.support, f i • b i := by
      have := hli.linearCombination_repr w
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
      exact this.symm
    have hℓw : ℓ w = ∑ i ∈ f.support, f i := by
      simp only [ℓ, LinearMap.comp_apply, f, Finsupp.lsum_apply, LinearMap.id_apply, Finsupp.sum]
    rw [hℓw, Real.norm_eq_abs, le_inv_mul_iff₀ hc]
    calc c * |∑ i ∈ f.support, f i| ≤ c * ∑ i ∈ f.support, |f i| := by
          gcongr; exact abs_sum_le_sum_abs _ _
      _ ≤ ‖∑ i ∈ f.support, f i • b i‖ := hlow _ _
      _ = ‖w‖ := by rw [← hw]; rfl
  obtain ⟨v, hv, hvn⟩ := exists_extension_norm_eq W (ℓ.mkContinuous c⁻¹ hℓbound)
  have hvb : ∀ n, v (b n) = 1 := fun n => by
    rw [show b n = ((⟨b n, Submodule.subset_span ⟨n, rfl⟩⟩ : W) : StrongDual ℝ E) from rfl, hv]
    exact hℓb n
  have hvnorm : ‖v‖ ≤ c⁻¹ := by
    rw [hvn]; exact LinearMap.mkContinuous_norm_le _ (inv_nonneg.2 hc.le) _
  -- Goldstine, for `c • v`
  have hcv : ‖c • v‖ ≤ 1 := by
    calc ‖c • v‖ ≤ ‖c‖ * ‖v‖ := ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ c * c⁻¹ := by rw [Real.norm_of_nonneg hc.le]; gcongr
      _ = 1 := mul_inv_cancel₀ hc.ne'
  refine ⟨c / 2, half_pos hc, fun A => ?_⟩
  obtain ⟨x, hx, hxI⟩ := goldstine_approx hcv (A.image b) (half_pos hc)
  refine ⟨x, hx, fun n hn => ?_⟩
  have h := hxI (b n) (mem_image_of_mem b hn)
  rw [smul_apply, hvb, smul_eq_mul, mul_one, abs_lt] at h
  show c / 2 < b n x
  linarith [h.1]

/-- **Thesis, Theorem 2.34**, with the thesis's proof (Lemmas 2.31 and 2.32). -/
theorem thesis_theorem_2_34_via_lemma_2_31 [CompleteSpace E] (hK : Imported.KuehnSufficiency E)
    (h233 : Imported.Prop233 E) (hCI : CountableInterpolation E) (hOC : DualOrderContinuous E)
    (G : Set (E →L[ℝ] E)) (hGpos : ∀ T ∈ G, ∀ x, 0 ≤ x → 0 ≤ T x)
    (hGdis : ∀ T ∈ G, ∀ f g : StrongDual ℝ E, IsPosFun f → IsPosFun g → FDisjoint f g →
      FDisjoint (f.comp T) (g.comp T))
    (u₀ : E) (hu₀ : 0 ≤ u₀)
    (h1 : ∀ u : E, ‖u‖ ≤ 1 → ∃ T ∈ G, |u| ≤ T u₀)
    (h2 : ∀ (u : ℕ → E) (T : ℕ → E →L[ℝ] E), (∀ n, 0 ≤ u n ∧ u n ≤ u₀) →
      Pairwise (fun i j => LDisjoint (u i) (u j)) → (∀ n, T n ∈ G) →
      ∃ v, 0 ≤ v ∧ ∀ n, T n (u n) ≤ v) :
    IsGrothendieck E := by
  apply hK hCI hOC
  intro f hpos hdis hw Φ
  by_contra hnot
  -- the sequence in the dual Banach lattice
  set w : ℕ → LDual E := fun n => LDual.ofDual (f n)
  obtain ⟨M, hM⟩ := banach_steinhaus (g := f) fun x => by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ (hw x))
    exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩
  have hwdis : Pairwise fun i j => LDisjoint (w i) (w j) := fun i j hij => by
    show |w i| ⊓ |w j| = 0
    rw [abs_of_nonneg (show (0 : LDual E) ≤ w i from hpos i),
      abs_of_nonneg (show (0 : LDual E) ≤ w j from hpos j)]
    exact (LDual.inf_eq_zero_iff (hpos i) (hpos j)).2 (hdis hij)
  rcases thesis_lemma_2_31 w (C := M) (fun n => hM n) hwdis with ⟨y, hy⟩ | ⟨σ, hσ, hbasic⟩
  · -- weakly convergent: the limit is the weak* limit `0`
    have hy0 : y = 0 := by
      refine LDual.ext fun x => ?_
      have h1' : Tendsto (fun n => f n x) atTop (𝓝 (y x)) :=
        hy (NormedSpace.inclusionInDoubleDual ℝ E x)
      exact tendsto_nhds_unique h1' (hw x)
    apply hnot
    have h' : Tendsto (fun n => Φ (f n)) atTop (𝓝 (Φ (LDual.toDual y))) := hy Φ
    rwa [hy0, show LDual.toDual (0 : LDual E) = 0 from rfl, map_zero] at h'
  · -- an `ℓ¹`-basic subsequence: Lemma 2.32 and Lotz's argument
    obtain ⟨δ, hδ, hnorm⟩ := thesis_lemma_2_32 (w ∘ σ) hbasic
    exact lotz_core h233 G hGpos hGdis u₀ hu₀ h1 h2 (fun k => f (σ k)) (fun k => hpos _)
      (fun i j hij => hdis (hσ.injective.ne hij)) (fun x => (hw x).comp hσ.tendsto_atTop) hδ
      hnorm

end GM
