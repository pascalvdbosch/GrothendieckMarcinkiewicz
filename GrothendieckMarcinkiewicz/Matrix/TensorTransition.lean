import Mathlib

/-!
# Replication bounds for the tensor transition tests

For the local state with eigenvalues `6/11, 3/11, 2/11`, a balanced word of length `3m`
has eigenvalue `(36/1331)^m`, and the inverse-dimension transition is `(1/27)^m`.
Their ratio grows to infinity but more slowly than the available `2^m` copies. The same
argument applies to the two-level state with eigenvalues `2/3, 1/3` and balanced words of length `2m`.
-/

open Filter Topology

namespace GM

/-- The inverse-dimension transition divided by the balanced eigenvalue. -/
theorem tensorTransition_ratio (m : ℕ) :
    (1 / 27 : ℝ) ^ m / (36 / 1331 : ℝ) ^ m = (1331 / 972 : ℝ) ^ m := by
  rw [← div_pow]
  norm_num

/-- The corresponding ratio for the binary tensor test. -/
theorem binaryTensorTransition_ratio (m : ℕ) :
    (1 / 4 : ℝ) ^ m / (2 / 9 : ℝ) ^ m = (9 / 8 : ℝ) ^ m := by
  rw [← div_pow]
  norm_num

/-- The copy count before rounding grows beyond any fixed bound. -/
theorem binaryTensorTransition_ratio_tendsto :
    Tendsto (fun m : ℕ => (9 / 8 : ℝ) ^ m) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

theorem tensorTransition_ratio_tendsto :
    Tendsto (fun m : ℕ => (1331 / 972 : ℝ) ^ m) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

/-- Rounding the replication count up uses a vanishing fraction of a binary reservoir. -/
theorem tensorTransition_ceiling_fraction
    (q s : ℝ) (hq : 0 ≤ q) (hq₂ : q < 2) (hs : 0 < s) :
    Tendsto (fun m : ℕ => (⌈q ^ m / s⌉₊ : ℝ) / 2 ^ m) atTop (𝓝 0) := by
  have hbase : Tendsto
      (fun m : ℕ => (q / 2) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by linarith)
  have htwo : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hupper :
      Tendsto (fun m : ℕ => (q / 2) ^ m / s + (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa using (hbase.div_const s).add htwo
  refine squeeze_zero (fun m => div_nonneg (Nat.cast_nonneg _) (by positivity)) ?_ hupper
  · intro m
    calc
      (⌈q ^ m / s⌉₊ : ℝ) / 2 ^ m
          ≤ ((q ^ m / s) + 1) / 2 ^ m := by
              gcongr
              exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ q ^ m / s)).le
      _ = (q / 2) ^ m / s + (1 / 2 : ℝ) ^ m := by
        simp only [add_div, div_pow, one_pow, div_right_comm (q ^ m) s]

/-- The rounded transition is at most the requested transition and tends to it
as the unrounded replication scale grows. This gives the pointwise error bound. -/
theorem tensorTransition_rounding (R s : ℝ) (hR : 0 < R) (hs : 0 < s) :
    s / (1 + s / R) ≤ R / (⌈R / s⌉₊ : ℝ) ∧ R / (⌈R / s⌉₊ : ℝ) ≤ s := by
  have hratio : 0 < R / s := div_pos hR hs
  have hceil : R / s ≤ (⌈R / s⌉₊ : ℝ) := Nat.le_ceil _
  have hcount : 0 < (⌈R / s⌉₊ : ℝ) := lt_of_lt_of_le hratio hceil
  have hplus : 0 < 1 + s / R := by positivity
  constructor
  · apply (div_le_div_iff₀ hplus hcount).2
    calc
      s * (⌈R / s⌉₊ : ℝ) ≤ s * (R / s + 1) :=
        mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one hratio.le).le hs.le
      _ = R * (1 + s / R) := by field_simp [hs.ne', hR.ne']
  · exact (div_le_iff₀ hcount).2 <| by
      calc
        R = s * (R / s) := by field_simp [hs.ne']
        _ ≤ s * (⌈R / s⌉₊ : ℝ) := mul_le_mul_of_nonneg_left hceil hs.le

/-- There are at least `2^m` balanced tails of `m` blocks over an alphabet of
size `d ≥ 2`. A permutation in each block uses each symbol precisely once. -/
theorem tensorBalanced_block_count (d m : ℕ) (hd : 2 ≤ d) :
    2 ^ m ≤ Fintype.card (Fin m → Equiv.Perm (Fin d)) := by
  let first : Fin d := ⟨0, by omega⟩
  let second : Fin d := ⟨1, by omega⟩
  have distinct : first ≠ second := by
    intro h
    have eq := congrArg Fin.val h
    simp [first, second] at eq
  let encode (bits : Fin m → Bool) (i : Fin m) : Equiv.Perm (Fin d) :=
    if bits i then Equiv.swap first second else Equiv.refl _
  have hinj : Function.Injective encode := by
    intro bits other h
    funext i
    have hvalue := congrArg (fun f : Fin m → Equiv.Perm (Fin d) => f i first) h
    cases hbits : bits i <;> cases hother : other i
    · rfl
    · simpa [encode, hbits, hother] using (distinct (by simpa [encode, hbits, hother] using hvalue))
    · simpa [encode, hbits, hother] using (distinct (by simpa [encode, hbits, hother] using hvalue.symm))
    · rfl
  simpa [Fintype.card_fun] using (Fintype.card_le_of_injective encode hinj)

end GM
