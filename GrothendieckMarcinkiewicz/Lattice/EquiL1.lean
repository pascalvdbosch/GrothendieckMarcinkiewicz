import GrothendieckMarcinkiewicz.Lattice.DualLattice
import GrothendieckMarcinkiewicz.Lattice.Phillips

/-!
# Weak* null sequences under the countable interpolation property

Seever's theorem in the form of Polyrakis–Xanthos (*Grothendieck ordered Banach spaces with an
interpolation property*, Proc. AMS 2013, Theorem 6): if `E` has the countable interpolation
property and `fₙ → 0` weak*, then `fₙ(wₘ) → 0` uniformly in `n` for every positive sequence `(wₘ)`
whose partial sums are bounded by some `x` (an *`ℓ¹`-sequence*).

Proof. Otherwise there are `bᵢ = f_{nᵢ}` with `nᵢ → ∞` and `kᵢ = w_{mᵢ}` with `|bᵢ(kᵢ)| ≥ γ`. Put
`φ = Σ cᵢ |bᵢ|`. For `S ⊆ ℕ` the upper bounds of the partial sums `Σ_{i ∈ S, i < N} kᵢ` contain a
`φ`-minimal element `u_S` (interpolate between the partial sums and a minimizing sequence), and
every `bᵢ` takes the same value on all `φ`-minimal upper bounds. Interpolation shows that
`u_S + u_T` is minimal for `S ∪ T` (`S ∩ T = ∅`), so `S ↦ bᵢ(u_S)` is finitely additive; it tends
to `0` for each `S` since `u_S` is fixed. Phillips' lemma gives `bᵢ(kᵢ) = bᵢ(u_{{i}}) → 0`.
-/

open Filter Topology Set

namespace GM

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

namespace LDual

theorem apply_mono {φ : LDual E} (hφ : 0 ≤ φ) {a b : E} (h : a ≤ b) : φ a ≤ φ b := by
  have := (le_def.1 hφ) (b - a) (sub_nonneg.2 h)
  rw [zero_apply, map_sub] at this; linarith

theorem apply_nonneg {φ : LDual E} (hφ : 0 ≤ φ) {a : E} (h : 0 ≤ a) : 0 ≤ φ a := by
  simpa using apply_mono hφ h

end LDual

/-- A `φ`-minimal upper bound of a monotone sequence below `x`, by countable interpolation. -/
theorem exists_min_ub (hCI : CountableInterpolation E) {φ : LDual E} (hφ : 0 ≤ φ) {a : ℕ → E}
    (ha : Monotone a) {x : E} (hax : ∀ n, a n ≤ x) :
    ∃ u, (∀ n, a n ≤ u) ∧ u ≤ x ∧ ∀ z, (∀ n, a n ≤ z) → φ u ≤ φ z := by
  set U := {z : E | ∀ n, a n ≤ z}
  have hne : (φ '' U).Nonempty := ⟨φ x, x, hax, rfl⟩
  have hbdd : BddBelow (φ '' U) := ⟨φ (a 0), by
    rintro _ ⟨z, hz, rfl⟩; exact LDual.apply_mono hφ (hz 0)⟩
  obtain ⟨s, -, hs, hsU⟩ := exists_seq_tendsto_sInf hne hbdd
  choose w hwU hws using hsU
  set v : ℕ → E := fun j => Nat.rec (x ⊓ w 0) (fun j vj => vj ⊓ w (j + 1)) j
  have hv0 : v 0 = x ⊓ w 0 := rfl
  have hvs : ∀ j, v (j + 1) = v j ⊓ w (j + 1) := fun j => rfl
  have hvanti : Antitone v := antitone_nat_of_succ_le fun j => by rw [hvs]; exact inf_le_left
  have hvw : ∀ j, v j ≤ w j := fun j => by
    cases j with
    | zero => rw [hv0]; exact inf_le_right
    | succ j => rw [hvs]; exact inf_le_right
  have hvx : ∀ j, v j ≤ x := fun j => (hvanti (Nat.zero_le j)).trans (by rw [hv0]; exact inf_le_left)
  have hav : ∀ n j, a n ≤ v j := by
    intro n j
    induction j with
    | zero => rw [hv0]; exact le_inf (hax n) (hwU 0 n)
    | succ j ih => rw [hvs]; exact le_inf ih (hwU _ n)
  obtain ⟨u, hu⟩ := hCI a v ha hvanti fun n => hav n n
  refine ⟨u, fun n => (hu n).1, (hu 0).2.trans (hvx 0), fun z hz => ?_⟩
  have h1 : ∀ j, φ u ≤ s j := fun j =>
    (LDual.apply_mono hφ ((hu j).2.trans (hvw j))).trans (hws j).le
  have h2 : φ u ≤ sInf (φ '' U) := ge_of_tendsto' hs h1
  exact h2.trans (csInf_le hbdd ⟨z, hz, rfl⟩)

/-- All `φ`-minimal upper bounds have the same value under a functional that vanishes on the
positive `φ`-null elements. -/
theorem eq_of_min_ub {φ b : LDual E} (hφ : 0 ≤ φ) (hb : ∀ y, 0 ≤ y → φ y = 0 → b y = 0)
    {a : ℕ → E} {u u' : E} (hu : ∀ n, a n ≤ u) (hu' : ∀ n, a n ≤ u')
    (hmin : ∀ z, (∀ n, a n ≤ z) → φ u ≤ φ z) (hmin' : ∀ z, (∀ n, a n ≤ z) → φ u' ≤ φ z) :
    b u = b u' := by
  set m := u ⊓ u'
  have hm : ∀ n, a n ≤ m := fun n => le_inf (hu n) (hu' n)
  have key : ∀ v, m ≤ v → (∀ z, (∀ n, a n ≤ z) → φ v ≤ φ z) → b v = b m := by
    intro v hmv hv
    have h1 : φ (v - m) = 0 := by
      have := hv m hm
      have := LDual.apply_nonneg hφ (sub_nonneg.2 hmv)
      rw [map_sub] at this ⊢; linarith
    have := hb _ (sub_nonneg.2 hmv) h1
    rw [map_sub] at this; linarith
  rw [key u inf_le_left hmin, key u' inf_le_right hmin']

/-- **Seever / Polyrakis–Xanthos.** Under the countable interpolation property, a bounded weak*
null sequence converges to `0` uniformly on every positive sequence with bounded partial sums. -/
theorem eventually_abs_lt_of_cip (hCI : CountableInterpolation E) {f : ℕ → StrongDual ℝ E}
    {M : ℝ} (hM : ∀ n, ‖f n‖ ≤ M) (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 0))
    {w : ℕ → E} (hw0 : ∀ m, 0 ≤ w m) {x : E} (hwx : ∀ N, ∑ m ∈ Finset.range N, w m ≤ x) :
    ∀ γ > 0, ∀ᶠ m in atTop, ∀ n, |f n (w m)| < γ := by
  classical
  intro γ hγ
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  -- for a fixed functional, `f n (w m) → 0`
  have hfix : ∀ n, Tendsto (fun m => f n (w m)) atTop (𝓝 0) := by
    intro n
    set g : LDual E := |LDual.ofDual (f n)|
    have hg0 : 0 ≤ g := abs_nonneg _
    have hsum : ∀ N, ∑ m ∈ Finset.range N, g (w m) ≤ g x := fun N => by
      rw [← map_sum]; exact LDual.apply_mono hg0 (hwx N)
    have hs : Summable fun m => g (w m) :=
      summable_of_sum_range_le (fun m => LDual.apply_nonneg hg0 (hw0 m)) hsum
    refine squeeze_zero_norm (fun m => ?_) hs.tendsto_atTop_zero
    rw [Real.norm_eq_abs]
    have := LDual.abs_apply_le (LDual.ofDual (f n)) (w m)
    rwa [abs_of_nonneg (hw0 m)] at this
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  have hfreq : ∀ i, ∃ᶠ m in atTop, ∃ n, i ≤ n ∧ γ ≤ |f n (w m)| := by
    intro i
    have hev : ∀ᶠ m in atTop, ∀ n ∈ Finset.range i, |f n (w m)| < γ :=
      (Finset.range i).eventually_all.2 fun n _ => by
        have := (hfix n).abs
        rw [abs_zero] at this
        exact this.eventually (gt_mem_nhds hγ)
    refine (hcon.and_eventually hev).mono fun m ⟨h1, h2⟩ => ?_
    push Not at h1
    obtain ⟨n, hn⟩ := h1
    refine ⟨n, ?_, hn⟩
    by_contra hni
    exact absurd (h2 n (Finset.mem_range.2 (not_le.1 hni))) (not_lt.2 hn)
  obtain ⟨μ, hμ, hμP⟩ := Filter.extraction_forall_of_frequently hfreq
  choose ν hνi hνγ using hμP
  set b : ℕ → LDual E := fun i => LDual.ofDual (f (ν i))
  set k : ℕ → E := fun i => w (μ i)
  have hbw : ∀ z, Tendsto (fun i => b i z) atTop (𝓝 0) := fun z =>
    (hf z).comp (tendsto_atTop_mono hνi tendsto_id)
  have hbM : ∀ i, ‖b i‖ ≤ M := fun i => hM _
  have hk0 : ∀ i, 0 ≤ k i := fun i => hw0 _
  -- the partial sums of `k` stay below `x`
  have hksub : ∀ (s : Finset ℕ) N, (∀ i ∈ s, i < N) → ∑ i ∈ s, k i ≤ x := by
    intro s N hs
    have h1 : ∑ i ∈ s, k i = ∑ m ∈ s.image μ, w m := (Finset.sum_image fun i _ j _ h =>
      hμ.injective h).symm
    rw [h1]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (μ N)) ?_
      fun m _ _ => hw0 m) (hwx _)
    intro m hm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hm
    exact Finset.mem_range.2 (hμ (hs i hi))
  -- the control functional `φ`
  set c : ℕ → ℝ := fun i => ((2 : ℝ) ^ i * (M + 1))⁻¹
  have hc0 : ∀ i, 0 < c i := fun i => inv_pos.2 (by positivity)
  have hcb : ∀ i, ‖c i • |b i|‖ ≤ (1 / 2) ^ i := fun i => by
    rw [norm_smul, Real.norm_of_nonneg (hc0 i).le, LDual.norm_abs]
    calc c i * ‖b i‖ ≤ c i * (M + 1) := by gcongr; linarith [hbM i]
      _ = (1 / 2) ^ i := by
        simp only [c]; rw [mul_inv, mul_assoc, inv_mul_cancel₀ (by linarith), mul_one]
        rw [one_div, inv_pow]
  have hsumm : Summable fun i => c i • |b i| :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num)) hcb
  set φ : LDual E := ∑' i, c i • |b i|
  have hφapply : ∀ y, HasSum (fun i => c i * |b i| y) (φ y) := fun y =>
    hsumm.hasSum.mapL (ContinuousLinearMap.apply ℝ ℝ y)
  have hφ0 : 0 ≤ φ := LDual.le_def.2 fun y hy => by
    rw [LDual.zero_apply]
    exact (hφapply y).nonneg fun i =>
      mul_nonneg (hc0 i).le (LDual.apply_nonneg (abs_nonneg _) hy)
  have hbnull : ∀ i y, 0 ≤ y → φ y = 0 → b i y = 0 := by
    intro i y hy hφy
    have hle : c i * |b i| y ≤ φ y :=
      (hφapply y).summable.le_tsum i (fun j _ =>
        mul_nonneg (hc0 j).le (LDual.apply_nonneg (abs_nonneg _) hy)) |>.trans_eq (hφapply y).tsum_eq
    have h0 : |b i| y ≤ 0 := by
      rw [hφy] at hle
      by_contra hpos
      push Not at hpos
      have := mul_pos (hc0 i) hpos
      linarith
    have := LDual.abs_apply_le (b i) y
    rw [abs_of_nonneg hy] at this
    exact abs_nonpos_iff.1 (this.trans h0)
  -- partial sums over a set
  set A : Set ℕ → ℕ → E := fun S N => ∑ i ∈ (Finset.range N).filter (· ∈ S), k i
  have hAmono : ∀ S, Monotone (A S) := fun S => monotone_nat_of_le_succ fun N => by
    simp only [A, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.sum_insert (by simp)]; exact le_add_of_nonneg_left (hk0 N)
    · exact le_rfl
  have hAx : ∀ S N, A S N ≤ x := fun S N =>
    hksub _ N fun i hi => Finset.mem_range.1 (Finset.mem_filter.1 hi).1
  have hA0 : ∀ S, A S 0 = 0 := fun S => by simp [A]
  have hAunion : ∀ S T, Disjoint S T → ∀ N, A (S ∪ T) N = A S N + A T N := by
    intro S T hST N
    simp only [A]
    rw [← Finset.sum_union]
    · congr 1; ext i; simp [Finset.mem_filter, Set.mem_union, and_or_left]
    · rw [Finset.disjoint_left]
      intro i hi hi'
      exact Set.disjoint_left.1 hST (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hi').2
  -- minimal upper bounds
  have hex : ∀ S, ∃ u, (∀ n, A S n ≤ u) ∧ u ≤ x ∧ ∀ z, (∀ n, A S n ≤ z) → φ u ≤ φ z :=
    fun S => exists_min_ub hCI hφ0 (hAmono S) (hAx S)
  choose u huA hux humin using hex
  have hu0 : ∀ S, 0 ≤ u S := fun S => by simpa [hA0] using huA S 0
  -- finite additivity
  have hadd : ∀ S T, Disjoint S T → ∀ i, b i (u (S ∪ T)) = b i (u S) + b i (u T) := by
    intro S T hST i
    rw [← map_add]
    refine eq_of_min_ub hφ0 (hbnull i) (huA _) (fun N => ?_) (humin _) (fun z hz => ?_)
    · rw [hAunion S T hST]; exact add_le_add (huA S N) (huA T N)
    · obtain ⟨h, hh⟩ := hCI (A T) (fun N => z - A S N) (hAmono T)
        (fun N N' hNN => sub_le_sub_left (hAmono S hNN) z) fun N => by
          rw [le_sub_iff_add_le, add_comm, ← hAunion S T hST]; exact hz N
      have h1 : φ (u T) ≤ φ h := humin T h fun N => (hh N).1
      have h2 : φ (u S) ≤ φ (z - h) := humin S _ fun N => by
        rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]; exact (hh N).2
      rw [map_add]
      rw [map_sub] at h2
      linarith
  have hsing : ∀ i, b i (u {i}) = b i (k i) := by
    intro i
    have hAi : ∀ N, A {i} N ≤ k i := fun N => by
      simp only [A]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := {i}) ?_ fun j _ _ => hk0 j) ?_
      · intro j hj
        simp only [Finset.mem_filter, Set.mem_singleton_iff] at hj
        exact Finset.mem_singleton.2 hj.2
      · rw [Finset.sum_singleton]
    refine eq_of_min_ub hφ0 (hbnull i) (huA _) hAi (humin _) fun z hz => ?_
    refine LDual.apply_mono hφ0 (le_trans (le_of_eq ?_) (hz (i + 1)))
    symm
    refine Finset.sum_eq_single_of_mem i (by simp) ?_
    intro j hj hji
    simp only [Finset.mem_filter, Set.mem_singleton_iff] at hj
    exact absurd hj.2 hji
  -- Phillips' lemma
  have hbound : ∀ i S, |b i (u S)| ≤ M * ‖x‖ := fun i S => by
    rw [← Real.norm_eq_abs]
    calc ‖b i (u S)‖ ≤ ‖b i‖ * ‖u S‖ := (LDual.toDual (b i)).le_opNorm _
      _ ≤ M * ‖x‖ := mul_le_mul (hbM i) (norm_le_of_nonneg_le (hu0 S) (hux S)) (norm_nonneg _) hM0
  have hlim := phillips_diag (fun i S => b i (u S)) (fun i S T hST => hadd S T hST i) hbound
    fun S => hbw (u S)
  simp only [hsing] at hlim
  have := (hlim.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < γ by rw [abs_zero]; exact hγ))).exists
  obtain ⟨i, hi⟩ := this
  exact absurd (hνγ i) (not_le.2 hi)

end GM
