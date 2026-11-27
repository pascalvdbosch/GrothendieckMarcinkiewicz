import GrothendieckMarcinkiewicz.Gauge.Basic

/-!
# Shell summation

`research/atomic-packing.md`, the estimate (8). Let `vₖ > 0` be values and `cₖ ≥ 0`
coefficients (countably many) such that `∑_{vₖ ≤ r} cₖ ≤ r` for every `r > 0`. Then for
`0 ≤ β < 1` and `D > 0`,

  `∑_{vₖ ≤ D} cₖ vₖ^{-β} ≤ 2^β / (1 - 2^{-(1-β)}) · D^{1-β}`.

In the note `vₖ = Φ(sₖ)` and `cₖ = b_{sₖ} sₖ`; the shells `2^{-j-1} D < vₖ ≤ 2^{-j} D` are
in the gauge value, so long intervals of slow growth of `Φ` cost nothing.
-/

open Set Filter
open scoped ENNReal

namespace GM

theorem shell_sum {K : Type*} (v : K → ℝ) (hv : ∀ k, 0 < v k) (c : K → ℝ≥0∞)
    (hc : ∀ r : ℝ, 0 < r → ∑' k, {k | v k ≤ r}.indicator c k ≤ ENNReal.ofReal r)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {D : ℝ} (hD : 0 < D) :
    ∑' k, {k | v k ≤ D}.indicator (fun k => c k * ENNReal.ofReal (v k ^ (-β))) k ≤
      ENNReal.ofReal (2 ^ β / (1 - 2 ^ (-(1 - β))) * D ^ (1 - β)) := by
  -- shells `Sⱼ = {2^{-j-1} D < v ≤ 2^{-j} D}`
  set S : ℕ → Set K := fun j => {k | D / 2 ^ (j + 1) < v k ∧ v k ≤ D / 2 ^ j}
  have hshell : ∀ k, v k ≤ D → ∃ j, k ∈ S j := fun k hk =>
    IsGauge.exists_block one_lt_two (hv k) hk
  set ρ : ℝ := 2 ^ (-(1 - β))
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  -- termwise bound by a sum over shells
  have hterm : ∀ k, {k | v k ≤ D}.indicator (fun k => c k * ENNReal.ofReal (v k ^ (-β))) k ≤
      ∑' j, (S j).indicator (fun k => c k * ENNReal.ofReal ((D / 2 ^ (j + 1)) ^ (-β))) k := by
    intro k
    by_cases hk : v k ≤ D
    · obtain ⟨j, hj⟩ := hshell k hk
      rw [indicator_of_mem (show k ∈ {k | v k ≤ D} from hk)]
      refine le_trans ?_ (ENNReal.le_tsum j)
      rw [indicator_of_mem hj]
      have hx : (0:ℝ) < D / 2 ^ (j + 1) := by positivity
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos hx hj.1.le (by linarith)))
    · rw [indicator_of_notMem (show k ∉ {k | v k ≤ D} from hk)]; exact bot_le
  -- each shell is controlled by the hypothesis at `r = 2^{-j} D`
  have hshellsum : ∀ j, ∑' k, (S j).indicator (fun k => c k *
      ENNReal.ofReal ((D / 2 ^ (j + 1)) ^ (-β))) k ≤
      ENNReal.ofReal (2 ^ β * D ^ (1 - β) * ρ ^ j) := by
    intro j
    have hr : 0 < D / 2 ^ j := by positivity
    calc ∑' k, (S j).indicator (fun k => c k * ENNReal.ofReal ((D / 2 ^ (j + 1)) ^ (-β))) k
        ≤ ∑' k, {k | v k ≤ D / 2 ^ j}.indicator c k * ENNReal.ofReal ((D / 2 ^ (j + 1)) ^ (-β)) := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          by_cases hk : k ∈ S j
          · rw [indicator_of_mem hk, indicator_of_mem (show k ∈ {k | v k ≤ D / 2 ^ j} from hk.2)]
          · rw [indicator_of_notMem hk]; exact bot_le
      _ = (∑' k, {k | v k ≤ D / 2 ^ j}.indicator c k) *
            ENNReal.ofReal ((D / 2 ^ (j + 1)) ^ (-β)) := ENNReal.tsum_mul_right
      _ ≤ ENNReal.ofReal (D / 2 ^ j) * ENNReal.ofReal ((D / 2 ^ (j + 1)) ^ (-β)) := by
          gcongr; exact hc _ hr
      _ = ENNReal.ofReal (2 ^ β * D ^ (1 - β) * ρ ^ j) := by
          rw [← ENNReal.ofReal_mul hr.le]
          congr 1
          set J : ℝ := (j : ℝ) with hJ
          have h2 : (0:ℝ) < 2 := two_pos
          have e1 : D / 2 ^ j = D * (2:ℝ) ^ (-J) := by
            rw [Real.rpow_neg h2.le, Real.rpow_natCast, div_eq_mul_inv]
          have e2 : (D / 2 ^ (j + 1)) ^ (-β) = D ^ (-β) * (2:ℝ) ^ ((J + 1) * β) := by
            rw [Real.div_rpow hD.le (by positivity), ← Real.rpow_natCast (2:ℝ) (j + 1),
              ← Real.rpow_mul h2.le, div_eq_mul_inv, ← Real.rpow_neg h2.le]
            congr 2; push_cast; ring
          have e3 : ρ ^ j = (2:ℝ) ^ (-(1 - β) * J) := by
            simp only [ρ]; rw [← Real.rpow_natCast, ← Real.rpow_mul h2.le]
          have eD : D * D ^ (-β) = D ^ (1 - β) := by
            rw [sub_eq_add_neg, Real.rpow_add hD, Real.rpow_one]
          rw [e1, e2, e3]
          calc D * 2 ^ (-J) * (D ^ (-β) * 2 ^ ((J + 1) * β))
              = (D * D ^ (-β)) * (2 ^ (-J) * 2 ^ ((J + 1) * β)) := by ring
            _ = D ^ (1 - β) * 2 ^ (-J + (J + 1) * β) := by rw [eD, ← Real.rpow_add h2]
            _ = D ^ (1 - β) * (2 ^ β * 2 ^ (-(1 - β) * J)) := by
                rw [← Real.rpow_add h2]; congr 2; ring
            _ = 2 ^ β * D ^ (1 - β) * 2 ^ (-(1 - β) * J) := by ring
  calc ∑' k, {k | v k ≤ D}.indicator (fun k => c k * ENNReal.ofReal (v k ^ (-β))) k
      ≤ ∑' k, ∑' j, (S j).indicator
          (fun k => c k * ENNReal.ofReal ((D / 2 ^ (j + 1)) ^ (-β))) k := ENNReal.tsum_le_tsum hterm
    _ = ∑' j, ∑' k, (S j).indicator
          (fun k => c k * ENNReal.ofReal ((D / 2 ^ (j + 1)) ^ (-β))) k := ENNReal.tsum_comm
    _ ≤ ∑' j, ENNReal.ofReal (2 ^ β * D ^ (1 - β) * ρ ^ j) := ENNReal.tsum_le_tsum hshellsum
    _ = ENNReal.ofReal (∑' j : ℕ, 2 ^ β * D ^ (1 - β) * ρ ^ j) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
          ((summable_geometric_of_lt_one hρ0 hρ1).mul_left _)).symm
    _ = ENNReal.ofReal (2 ^ β / (1 - ρ) * D ^ (1 - β)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]
        congr 1; ring

end GM
