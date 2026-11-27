import GrothendieckMarcinkiewicz.Lattice.Dual

/-!
# Quasi-uniform convexity on disjoint elements

**Thesis, Lemma 2.8.** If `‖u + v‖ ≤ β max(‖u‖, ‖v‖)` for disjoint `u`, `v` with a fixed
`β < 2`, then every bounded disjoint sequence is weakly null (condition (ii) of Theorem 2.7,
which is equivalent to order continuity of the dual norm).

The proof is the thesis's dyadic averaging argument, with sums over dyadic blocks in place of
averages, and without passing to positive parts: a sign change of the functional suffices.
-/

open Filter Topology Finset

namespace GM

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

variable (E) in
/-- Condition (ii) of thesis Theorem 2.7: bounded disjoint sequences are weakly null. -/
def DisjointWeaklyNull : Prop :=
  ∀ (u : ℕ → E) (C : ℝ), (∀ n, ‖u n‖ ≤ C) → Pairwise (fun i j => LDisjoint (u i) (u j)) →
    ∀ φ : StrongDual ℝ E, Tendsto (fun n => φ (u n)) atTop (𝓝 0)

omit [HasSolidNorm E] [NormedSpace ℝ E] in
/-- Sums over disjoint index sets of a disjoint family are disjoint. -/
theorem lDisjoint_sum {ι : Type*} (u : ι → E) {A B : Finset ι}
    (hdis : ∀ i ∈ A, ∀ j ∈ B, LDisjoint (u i) (u j)) :
    LDisjoint (∑ i ∈ A, u i) (∑ j ∈ B, u j) := by
  set a := ∑ i ∈ A, |u i|
  set b := ∑ j ∈ B, |u j|
  have hb0 : 0 ≤ b := sum_nonneg fun j _ => abs_nonneg _
  have hab : a ⊓ b = 0 := by
    apply le_antisymm
    · calc a ⊓ b ≤ ∑ i ∈ A, |u i| ⊓ b := sum_inf_le A _ (fun i => abs_nonneg _) hb0
        _ ≤ ∑ i ∈ A, ∑ j ∈ B, |u i| ⊓ |u j| := by
            refine sum_le_sum fun i _ => ?_
            rw [inf_comm]
            refine (sum_inf_le B _ (fun j => abs_nonneg _) (abs_nonneg _)).trans ?_
            exact le_of_eq (sum_congr rfl fun j _ => inf_comm _ _)
        _ = 0 := sum_eq_zero fun i hi => sum_eq_zero fun j hj => hdis i hi j hj
    · exact le_inf (sum_nonneg fun i _ => abs_nonneg _) hb0
  apply le_antisymm
  · rw [← hab]
    exact inf_le_inf (abs_sum_le_sum_abs' A u) (abs_sum_le_sum_abs' B u)
  · exact le_inf (abs_nonneg _) (abs_nonneg _)

/-- From a sequence along which `φ` does not tend to `0`, extract a subsequence on which `φ`
or `-φ` stays above some `ε > 0`. -/
theorem exists_subseq_ge {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : StrongDual ℝ F)
    (w : ℕ → F) (h : ¬ Tendsto (fun n => φ (w n)) atTop (𝓝 0)) :
    ∃ ε > 0, ∃ Ψ : StrongDual ℝ F, ‖Ψ‖ = ‖φ‖ ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ k, ε ≤ Ψ (w (σ k)) := by
  rw [Metric.tendsto_atTop] at h
  push Not at h
  obtain ⟨ε, hε, hfreq⟩ := h
  have hfr : ∃ᶠ n in atTop, ε ≤ φ (w n) ∨ φ (w n) ≤ -ε := by
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hn, hdist⟩ := hfreq N
    refine ⟨n, hn, ?_⟩
    rw [Real.dist_eq, sub_zero] at hdist
    rcases le_abs'.1 hdist with h | h
    · exact Or.inr h
    · exact Or.inl h
  rcases frequently_or_distrib.1 hfr with h | h
  · obtain ⟨σ, hσ, hσ'⟩ := extraction_of_frequently_atTop h
    exact ⟨ε, hε, φ, rfl, σ, hσ, hσ'⟩
  · obtain ⟨σ, hσ, hσ'⟩ := extraction_of_frequently_atTop h
    exact ⟨ε, hε, -φ, norm_neg φ, σ, hσ, fun k => by
      simp only [neg_apply]; linarith [hσ' k]⟩

omit [HasSolidNorm E] in
/-- **Thesis, Lemma 2.8.** -/
theorem thesis_lemma_2_8 {β : ℝ} (hβ : β < 2)
    (h : ∀ u v : E, LDisjoint u v → ‖u + v‖ ≤ β * max ‖u‖ ‖v‖) : DisjointWeaklyNull E := by
  intro u C hC hdis φ
  by_contra hnot
  obtain ⟨ε, hε, Ψ, -, σ, hσ, hΨ⟩ := exists_subseq_ge φ u hnot
  set b := max β 1
  have hb1 : 1 ≤ b := le_max_right _ _
  have hb2 : b < 2 := max_lt hβ one_lt_two
  have h' : ∀ x y : E, LDisjoint x y → ‖x + y‖ ≤ b * max ‖x‖ ‖y‖ := fun x y hxy =>
    (h x y hxy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (le_max_of_le_left (norm_nonneg _)))
  set w : ℕ → E := fun i => u (σ i)
  have hwdis : ∀ i j, i ≠ j → LDisjoint (w i) (w j) := fun i j hij => hdis (hσ.injective.ne hij)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set S : ℕ → ℕ → E := fun k n => ∑ i ∈ Ico (n * 2 ^ k) ((n + 1) * 2 ^ k), w i
  have hsplit : ∀ k n, S (k + 1) n = S k (2 * n) + S k (2 * n + 1) := by
    intro k n
    simp only [S]
    rw [show n * 2 ^ (k + 1) = 2 * n * 2 ^ k by ring,
      show (n + 1) * 2 ^ (k + 1) = (2 * n + 1 + 1) * 2 ^ k by ring,
      ← sum_Ico_consecutive _ (Nat.mul_le_mul_right (2 ^ k) (show 2 * n ≤ 2 * n + 1 by omega))
        (Nat.mul_le_mul_right (2 ^ k) (show 2 * n + 1 ≤ 2 * n + 1 + 1 by omega))]
  have hnorm : ∀ k n, ‖S k n‖ ≤ b ^ k * C := by
    intro k
    induction k with
    | zero => intro n; simpa [S] using hC (σ n)
    | succ k ih =>
      intro n
      rw [hsplit]
      have hd : LDisjoint (S k (2 * n)) (S k (2 * n + 1)) := by
        apply lDisjoint_sum
        intro i hi j hj
        apply hwdis
        rintro rfl
        simp only [mem_Ico] at hi hj
        omega
      calc ‖S k (2 * n) + S k (2 * n + 1)‖ ≤ b * max ‖S k (2 * n)‖ ‖S k (2 * n + 1)‖ := h' _ _ hd
        _ ≤ b * (b ^ k * C) := by gcongr; exact max_le (ih _) (ih _)
        _ = b ^ (k + 1) * C := by ring
  have hval : ∀ k, (2 : ℝ) ^ k * ε ≤ Ψ (S k 0) := by
    intro k
    simp only [S, zero_mul, zero_add, one_mul, map_sum]
    calc (2 : ℝ) ^ k * ε = ∑ _i ∈ Ico 0 (2 ^ k), ε := by simp
      _ ≤ ∑ i ∈ Ico 0 (2 ^ k), Ψ (w i) := sum_le_sum fun i _ => hΨ i
  -- `(2/b)^k ε ≤ ‖Ψ‖ C` for all `k`, impossible
  have hbound : ∀ k, (2 / b) ^ k * ε ≤ ‖Ψ‖ * C := by
    intro k
    have h1 := (hval k).trans ((Real.le_norm_self _).trans (Ψ.le_opNorm _))
    have h2 : ‖Ψ‖ * ‖S k 0‖ ≤ ‖Ψ‖ * (b ^ k * C) := mul_le_mul_of_nonneg_left (hnorm k 0)
      (norm_nonneg _)
    have hbk : 0 < b ^ k := by positivity
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ hbk]
    nlinarith
  have htend : Tendsto (fun k => (2 / b) ^ k * ε) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div (by linarith)).2 hb2)).atTop_mul_const hε
  obtain ⟨k, hk⟩ := (htend.eventually_gt_atTop (‖Ψ‖ * C)).exists
  linarith [hbound k]

end GM
