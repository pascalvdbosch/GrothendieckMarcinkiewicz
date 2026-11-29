import Mathlib

/-!
# A gliding hump lemma

Let `u k i` be real numbers with uniformly bounded rows in `ℓ¹`, tending to `0` in every column,
such that for every set `S ⊆ ℕ` the sums `Σ_{i ∈ S} u k i` tend to `0`. Then the diagonal cannot
stay above a fixed `δ > 0` (`gliding_hump`). This is the scalar core of the Dunford–Pettis theorem
(thesis Theorem 2.26): along a sparse sequence `n_r`, the sum over `S = {n_r}` of row `n_{r+1}` is
dominated by its diagonal term.
-/

open Filter Topology Finset

namespace GM

theorem gliding_hump {u : ℕ → ℕ → ℝ} {M δ : ℝ} (hδ : 0 < δ)
    (hrow : ∀ k J, ∑ i ∈ range J, |u k i| ≤ M)
    (hcol : ∀ i, Tendsto (fun k => u k i) atTop (𝓝 0))
    (hS : ∀ S : Set ℕ, Tendsto (fun k => ∑' i, S.indicator (u k) i) atTop (𝓝 0))
    (hdiag : ∀ᶠ k in atTop, δ ≤ u k k) : False := by
  have hsum : ∀ k, Summable fun i => |u k i| := fun k =>
    summable_of_sum_range_le (fun i => abs_nonneg _) (hrow k)
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 hdiag
  have hnext : ∀ p : ℕ, ∃ m, p < m ∧ k0 ≤ m ∧ ∑ i ∈ range (p + 1), |u m i| ≤ δ / 4 ∧
      ∑' i, |u p (i + m)| ≤ δ / 4 := by
    intro p
    have h1 : ∀ᶠ m in atTop, ∑ i ∈ range (p + 1), |u m i| ≤ δ / 4 := by
      have : ∀ J, Tendsto (fun m => ∑ i ∈ range J, |u m i|) atTop (𝓝 0) := by
        intro J
        induction J with
        | zero => simp
        | succ J ih =>
          simp only [sum_range_succ]
          simpa using ih.add (hcol J).abs
      have := this (p + 1)
      exact this.eventually (ge_mem_nhds (by positivity))
    have h2 : ∀ᶠ m in atTop, ∑' i, |u p (i + m)| ≤ δ / 4 :=
      (tendsto_sum_nat_add fun i => |u p i|).eventually (ge_mem_nhds (by positivity))
    obtain ⟨m, hm⟩ :=
      (h1.and (h2.and ((eventually_gt_atTop p).and (eventually_ge_atTop k0)))).exists
    exact ⟨m, hm.2.2.1, hm.2.2.2, hm.1, hm.2.1⟩
  choose nx hnx1 hnx2 hnx3 hnx4 using hnext
  set n : ℕ → ℕ := fun r => nx^[r] k0
  have hn_succ : ∀ r, n (r + 1) = nx (n r) := fun r => Function.iterate_succ_apply' nx r k0
  have hmono : StrictMono n := strictMono_nat_of_lt_succ fun r => by rw [hn_succ]; exact hnx1 _
  set S := Set.range n
  have hgap : ∀ r j, n r < j → j < n (r + 1) → j ∉ S := by
    rintro r j h1 h2 ⟨s, rfl⟩
    rw [hmono.lt_iff_lt] at h1 h2
    omega
  have hmemS : ∀ r, n r ∈ S := fun r => ⟨r, rfl⟩
  clear_value S n
  have key : ∀ p m q : ℕ, p < m → m < q → k0 ≤ m → m = nx p → q = nx m → m ∈ S →
      (∀ j, p < j → j < m → j ∉ S) → (∀ j, m < j → j < q → j ∉ S) →
      δ / 2 ≤ ∑' i, S.indicator (u m) i := by
    intro p m q hpm hmq hk hm hq hmS hgap1 hgap2
    set g := S.indicator (u m) with hgdef
    have hgle : ∀ i, |g i| ≤ |u m i| := fun i => by
      simp only [hgdef, Set.indicator]; split_ifs <;> simp
    have hgs : Summable fun i => |g i| :=
      (hsum m).of_nonneg_of_le (fun _ => abs_nonneg _) hgle
    have hg : Summable g := hgs.of_abs
    have hsplit : ∑' i, g i = ∑ i ∈ range m, g i + g m + ∑' i, g (i + (m + 1)) := by
      rw [← hg.sum_add_tsum_nat_add (m + 1), sum_range_succ]
    have hgm : g m = u m m := Set.indicator_of_mem hmS _
    have hlow : |∑ i ∈ range m, g i| ≤ δ / 4 := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [← sum_range_add_sum_Ico _ (show p + 1 ≤ m by omega)]
      have hz : ∑ i ∈ Ico (p + 1) m, |g i| = 0 := sum_eq_zero fun i hi => by
        rw [mem_Ico] at hi
        rw [hgdef, Set.indicator_of_notMem (hgap1 i (by omega) hi.2), abs_zero]
      rw [hz, add_zero]
      have h3 := hnx3 p
      rw [← hm] at h3
      exact (sum_le_sum fun i _ => hgle i).trans h3
    have hhigh : |∑' i, g (i + (m + 1))| ≤ δ / 4 := by
      have hs1 : Summable fun i => |g (i + (m + 1))| :=
        (summable_nat_add_iff (f := fun i => |g i|) (m + 1)).2 hgs
      have hn := norm_tsum_le_tsum_norm (f := fun i => g (i + (m + 1)))
        (by simpa [Real.norm_eq_abs] using hs1)
      simp only [Real.norm_eq_abs] at hn
      refine hn.trans ?_
      rw [← hs1.sum_add_tsum_nat_add (q - (m + 1))]
      have hz : ∑ i ∈ range (q - (m + 1)), |g (i + (m + 1))| = 0 := sum_eq_zero fun i hi => by
        rw [mem_range] at hi
        rw [hgdef, Set.indicator_of_notMem (hgap2 (i + (m + 1)) (by omega) (by omega)), abs_zero]
      rw [hz, zero_add]
      have hre : ∀ i, i + (q - (m + 1)) + (m + 1) = i + q := fun i => by omega
      simp only [hre]
      have h4 := hnx4 m
      rw [← hq] at h4
      refine le_trans ?_ h4
      exact Summable.tsum_le_tsum (fun i => hgle _)
        ((summable_nat_add_iff (f := fun i => |g i|) q).2 hgs)
        ((summable_nat_add_iff (f := fun i => |u m i|) q).2 (hsum m))
    have hdm : δ ≤ u m m := hk0 m hk
    rw [hsplit, hgm]
    have := abs_le.1 hlow
    have := abs_le.1 hhigh
    linarith
  have hbig : ∀ r, δ / 2 ≤ ∑' i, S.indicator (u (n (r + 1))) i := fun r =>
    key (n r) (n (r + 1)) (n (r + 2)) (hmono (Nat.lt_succ_self r))
      (hmono (Nat.lt_succ_self (r + 1))) (by rw [hn_succ]; exact hnx2 _) (hn_succ r)
      (hn_succ (r + 1)) (hmemS _) (hgap r) (hgap (r + 1))
  have hlim : Tendsto (fun r => ∑' i, S.indicator (u (n (r + 1))) i) atTop (𝓝 0) :=
    (hS S).comp ((hmono.tendsto_atTop).comp (tendsto_add_atTop_nat 1))
  obtain ⟨r, hr⟩ := (hlim.eventually (gt_mem_nhds (half_pos hδ))).exists
  exact absurd (hbig r) (not_le.2 hr)

end GM
