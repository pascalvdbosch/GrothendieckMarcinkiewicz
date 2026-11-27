import Mathlib

/-!
# Banach lattices: disjointness and the sliding hump

Thesis §2.1. A Banach lattice is a real Banach space with a lattice order compatible with
addition and a solid norm (`HasSolidNorm`). We do not need scalar compatibility of the order
for the results here.

* `LDisjoint u v`: `|u| ⊓ |v| = 0`.
* `sum_le_of_disjoint`: a finite sum of disjoint positive elements below `v` is below `v`.
* `thesis_lemma_2_5`: disjoint order bounded sequences are weakly null.
* `thesis_lemma_2_6`: the sliding hump lemma.
-/

open Filter Topology Finset

namespace GM

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

/-- Disjointness in a vector lattice: `|u| ⊓ |v| = 0`. -/
def LDisjoint (u v : E) : Prop := |u| ⊓ |v| = 0

theorem add_inf_le_of_nonneg {a b c : E} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b) ⊓ c ≤ a ⊓ c + b ⊓ c := by
  rw [inf_add, add_inf, add_inf]
  refine le_inf (le_inf ?_ ?_) (le_inf ?_ ?_)
  · exact inf_le_left
  · calc (a + b) ⊓ c ≤ c := inf_le_right
      _ ≤ a + c := le_add_of_nonneg_left ha
  · calc (a + b) ⊓ c ≤ c := inf_le_right
      _ ≤ c + b := le_add_of_nonneg_right hb
  · calc (a + b) ⊓ c ≤ c := inf_le_right
      _ ≤ c + c := le_add_of_nonneg_left hc

theorem sum_inf_le {ι : Type*} (S : Finset ι) (u : ι → E) (h0 : ∀ i, 0 ≤ u i) {c : E}
    (hc : 0 ≤ c) : (∑ i ∈ S, u i) ⊓ c ≤ ∑ i ∈ S, u i ⊓ c := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hc]
  | insert j S hj ih =>
    rw [sum_insert hj, sum_insert hj]
    calc (u j + ∑ i ∈ S, u i) ⊓ c ≤ u j ⊓ c + (∑ i ∈ S, u i) ⊓ c :=
          add_inf_le_of_nonneg (h0 j) (sum_nonneg fun i _ => h0 i) hc
      _ ≤ u j ⊓ c + ∑ i ∈ S, u i ⊓ c := by gcongr

/-- A finite sum of pairwise disjoint positive elements equals their supremum, hence is below
every common upper bound. -/
theorem sum_le_of_disjoint {ι : Type*} (S : Finset ι) (u : ι → E) (h0 : ∀ i, 0 ≤ u i)
    (hdis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → u i ⊓ u j = 0) {v : E} (hv : ∀ i ∈ S, u i ≤ v)
    (hv0 : 0 ≤ v) : ∑ i ∈ S, u i ≤ v := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hv0
  | insert j S hj ih =>
    rw [sum_insert hj]
    have hS : ∑ i ∈ S, u i ≤ v := ih (fun i hi k hk hik => hdis i (mem_insert_of_mem hi) k
      (mem_insert_of_mem hk) hik) (fun i hi => hv i (mem_insert_of_mem hi))
    have hinf : (∑ i ∈ S, u i) ⊓ u j = 0 := by
      apply le_antisymm
      · calc (∑ i ∈ S, u i) ⊓ u j ≤ ∑ i ∈ S, u i ⊓ u j := sum_inf_le S u h0 (h0 j)
          _ = 0 := sum_eq_zero fun i hi => hdis i (mem_insert_of_mem hi) j (mem_insert_self j S)
              (fun h => hj (h ▸ hi))
      · exact le_inf (sum_nonneg fun i _ => h0 i) (h0 j)
    have h := inf_add_sup (∑ i ∈ S, u i) (u j)
    rw [hinf, zero_add] at h
    rw [add_comm, ← h]
    exact sup_le hS (hv j (mem_insert_self j S))

theorem abs_sum_le_sum_abs' {ι : Type*} (S : Finset ι) (u : ι → E) :
    |∑ i ∈ S, u i| ≤ ∑ i ∈ S, |u i| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [sum_insert hj, sum_insert hj]
    exact (abs_add_le _ _).trans (by gcongr)

variable [HasSolidNorm E] [NormedSpace ℝ E]

/-- **Thesis, Lemma 2.5.** A disjoint order bounded sequence in a Banach lattice is weakly
null. The thesis reduces to positive functionals; here the signs are absorbed into the
sequence, which avoids the modulus of a functional. -/
theorem thesis_lemma_2_5 (u : ℕ → E) {v : E} (hv : ∀ n, |u n| ≤ v)
    (hdis : Pairwise fun i j => LDisjoint (u i) (u j)) (φ : StrongDual ℝ E) :
    Tendsto (fun n => φ (u n)) atTop (𝓝 0) := by
  have hv0 : 0 ≤ v := (abs_nonneg (u 0)).trans (hv 0)
  -- partial sums of `|φ(u n)|` are bounded by `‖φ‖ ‖v‖`
  have hbound : ∀ N, ∑ n ∈ range N, |φ (u n)| ≤ ‖φ‖ * ‖v‖ := by
    intro N
    set ε : ℕ → E := fun n => if 0 ≤ φ (u n) then u n else -u n
    have hε : ∀ n, φ (ε n) = |φ (u n)| := by
      intro n; simp only [ε]; split_ifs with h
      · exact (abs_of_nonneg h).symm
      · rw [map_neg, abs_of_neg (not_le.1 h)]
    have hεabs : ∀ n, |ε n| = |u n| := by
      intro n; simp only [ε]; split_ifs <;> simp
    have hsum : ∑ n ∈ range N, |u n| ≤ v :=
      sum_le_of_disjoint _ _ (fun n => abs_nonneg _)
        (fun i _ j _ hij => hdis hij) (fun n _ => hv n) hv0
    have habs : |∑ n ∈ range N, ε n| ≤ |v| := by
      calc |∑ n ∈ range N, ε n| ≤ ∑ n ∈ range N, |ε n| := abs_sum_le_sum_abs' _ _
        _ = ∑ n ∈ range N, |u n| := sum_congr rfl fun n _ => hεabs n
        _ ≤ v := hsum
        _ = |v| := (abs_of_nonneg hv0).symm
    calc ∑ n ∈ range N, |φ (u n)| = φ (∑ n ∈ range N, ε n) := by
          rw [map_sum]; exact sum_congr rfl fun n _ => (hε n).symm
      _ ≤ ‖φ (∑ n ∈ range N, ε n)‖ := Real.le_norm_self _
      _ ≤ ‖φ‖ * ‖∑ n ∈ range N, ε n‖ := φ.le_opNorm _
      _ ≤ ‖φ‖ * ‖v‖ := by gcongr; exact norm_le_norm_of_abs_le_abs habs
  have hs : Summable fun n => |φ (u n)| :=
    summable_of_sum_range_le (fun n => abs_nonneg _) hbound
  have := hs.tendsto_atTop_zero
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 this

omit [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] in
/-- **Thesis, Lemma 2.6 (sliding hump).** If `(u m)` is weakly null and every `u m` is seen
by some `f k` with `|f k (u m)| > ε`, then there are strictly increasing `m n`, `k n` with
`|f (k n) (u (m n))| > ε`. -/
theorem thesis_lemma_2_6 (u : ℕ → E) (hu : ∀ φ : StrongDual ℝ E, Tendsto (fun m => φ (u m))
    atTop (𝓝 0)) (f : ℕ → StrongDual ℝ E) {ε : ℝ} (hε : 0 < ε)
    (hsup : ∀ m, ∃ k, ε < |f k (u m)|) :
    ∃ m k : ℕ → ℕ, StrictMono m ∧ StrictMono k ∧ ∀ n, ε < |f (k n) (u (m n))| := by
  -- one step: from `(m, k)` to `(m', k')` with `m < m'`, `k < k'`
  have step : ∀ p : ℕ × ℕ, ∃ q : ℕ × ℕ, p.1 < q.1 ∧ p.2 < q.2 ∧ ε < |f q.2 (u q.1)| := by
    rintro ⟨m, k⟩
    have hev : ∀ᶠ m' in atTop, m < m' ∧ ∀ j ∈ range (k + 1), |f j (u m')| < ε := by
      refine (eventually_gt_atTop m).and ?_
      rw [eventually_all_finset]
      intro j _
      have := (tendsto_zero_iff_abs_tendsto_zero _).1 (hu (f j))
      exact this.eventually (gt_mem_nhds hε)
    obtain ⟨m', hm', hsmall⟩ := hev.exists
    obtain ⟨k', hk'⟩ := hsup m'
    refine ⟨(m', k'), hm', ?_, hk'⟩
    by_contra hle
    push Not at hle
    exact absurd (hsmall k' (mem_range.2 (by simp only at hle; omega))) (not_lt.2 hk'.le)
  choose g hg using step
  obtain ⟨k₀, hk₀⟩ := hsup 0
  let seq : ℕ → ℕ × ℕ := fun n => Nat.rec (0, k₀) (fun _ p => g p) n
  have hseq : ∀ n, seq (n + 1) = g (seq n) := fun n => rfl
  refine ⟨fun n => (seq n).1, fun n => (seq n).2, strictMono_nat_of_lt_succ fun n => ?_,
    strictMono_nat_of_lt_succ fun n => ?_, fun n => ?_⟩
  · rw [hseq]; exact (hg _).1
  · rw [hseq]; exact (hg _).2.1
  · cases n with
    | zero => exact hk₀
    | succ n =>
      show ε < |f (seq (n + 1)).2 (u (seq (n + 1)).1)|
      rw [hseq]; exact (hg _).2.2

end GM
