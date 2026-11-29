import GrothendieckMarcinkiewicz.Lattice.BandProj
import GrothendieckMarcinkiewicz.Lattice.GlidingHump
import GrothendieckMarcinkiewicz.Lattice.LSpace
import GrothendieckMarcinkiewicz.Banach.EberleinSmulian

/-!
# The Dunford–Pettis theorem (Theorem 2.26) and Corollary 2.29

**Definition 2.25.** `A` is *almost order bounded* if for every `ε > 0` there is `u ≥ 0` with
`A ⊆ [-u, u] + ε ball(E)` (`IsAlmostOrderBounded`).

**Thesis, Theorem 2.26 (Dunford–Pettis), the direction used.** In an L-space a relatively weakly
compact set is almost order bounded (`thesis_theorem_2_26`).

Proof. It suffices that `‖(a⁺ - u)⁺‖ ≤ ε` uniformly on `A` for some `u` (and the same for `-A`).
If not, choose `aₙ ∈ A` recursively with `‖(aₙ⁺ - Nₙ wₙ)⁺‖ > ε`, where `wₙ = Σ_{k<n} |a_k|` and
`Nₙ` grows fast; pass to a weakly convergent subsequence `b_j`. The pieces
`t_j = (b_j⁺ - N w)⁺` are almost disjoint: the band projection of `t_i` onto `t_j` (`i < j`) has norm
`≤ M/N` (`nsmul_bpPos_posPart_le`). Removing from each `t_i` its projection onto the later pieces
gives disjoint `d_i ≤ b_i⁺` with `‖d_i‖ ≥ ε/2`. The functionals `ψ_i(y) = ‖P_{d_i} y⁺‖ - ‖P_{d_i} y⁻‖`
satisfy `Σ_i |ψ_i(y)| ≤ ‖y‖` and `ψ_i(b_i) ≥ ε/2`; testing weak convergence on the functionals
`Σ_{i ∈ S} ψ_i` contradicts the gliding hump lemma (`gliding_hump`).

**Corollary 2.29.** A normalized finitely disjoint sequence in an L-space is not relatively weakly
compact (`thesis_corollary_2_29`), from Theorem 2.26 and Lemma 2.27.
-/

open Filter Topology Finset Pointwise

namespace GM

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

/-- **Definition 2.25.** Almost order bounded sets. -/
def IsAlmostOrderBounded (A : Set E) : Prop :=
  ∀ ε > 0, ∃ u : E, 0 ≤ u ∧ ∀ a ∈ A, ∃ b c, a = b + c ∧ |b| ≤ u ∧ ‖c‖ ≤ ε

variable [CompleteSpace E] (hL : IsLSpace E)
include hL

/-- The band projection onto a finite sum is at most the sum of the projections. -/
theorem bpPos_sum_le {t : ℕ → E} (ht : ∀ j, 0 ≤ t j) {y : E} (hy : 0 ≤ y) (s : Finset ℕ) :
    bpPos (∑ j ∈ s, t j) y ≤ ∑ j ∈ s, bpPos (t j) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact le_of_eq (bpPos_eq_zero hL le_rfl hy (inf_eq_right.2 hy))
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (bpPos_add_left_le hL (ht a) (sum_nonneg fun j _ => ht j) hy).trans
      (add_le_add le_rfl ih)

/-- The growth sequence of the Dunford–Pettis proof: if no `u` works for `ε`, there are `aₙ ∈ A`,
`wₙ ≥ 0` dominating the earlier `|a_k|`, and fast growing `Nₙ` with `‖(aₙ⁺ - Nₙ wₙ)⁺‖ > ε`. -/
theorem exists_growth_seq {A : Set E} {M ε : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hcon : ∀ u : E, 0 ≤ u → ∃ a ∈ A, ε < ‖(a⁺ - u)⁺‖) :
    ∃ (a w : ℕ → E) (N : ℕ → ℕ), (∀ n, a n ∈ A) ∧ (∀ n, 0 ≤ w n) ∧
      (∀ k n, k < n → |a k| ≤ w n) ∧ (∀ n, ε < ‖((a n)⁺ - N n • w n)⁺‖) ∧
      (∀ n, (0 : ℝ) < N n) ∧ ∀ n, M / N n ≤ ε / 2 ^ (n + 3) := by
  choose pick hpickA hpick using hcon
  -- the growth factors
  set N : ℕ → ℕ := fun n => ⌈M * 2 ^ (n + 3) / ε⌉₊ + 1
  have hNpos : ∀ n, (0 : ℝ) < N n := fun n => by positivity
  have hMN : ∀ n, M / N n ≤ ε / 2 ^ (n + 3) := fun n => by
    rw [div_le_div_iff₀ (hNpos n) (by positivity)]
    have : M * 2 ^ (n + 3) / ε ≤ N n := by
      have := Nat.le_ceil (M * 2 ^ (n + 3) / ε)
      simp only [N]; push_cast; linarith
    rw [div_le_iff₀ hε] at this
    linarith
  -- the recursion: `w n = Σ_{k<n} |a k|`
  let st : ℕ → {w : E // 0 ≤ w} := fun n =>
    Nat.rec (motive := fun _ => {w : E // 0 ≤ w}) ⟨0, le_rfl⟩
      (fun n w => ⟨w.1 + |pick (N n • w.1) (nsmul_nonneg w.2 _)|, add_nonneg w.2 (abs_nonneg _)⟩) n
  set w : ℕ → E := fun n => (st n).1
  have hw0 : ∀ n, 0 ≤ w n := fun n => (st n).2
  set a : ℕ → E := fun n => pick (N n • w n) (nsmul_nonneg (hw0 n) _)
  have hw_succ : ∀ n, w (n + 1) = w n + |a n| := fun n => rfl
  have haA : ∀ n, a n ∈ A := fun n => hpickA _ _
  have ha : ∀ n, ε < ‖((a n)⁺ - N n • w n)⁺‖ := fun n => hpick _ _
  have hwmono : Monotone w := monotone_nat_of_le_succ fun n => by
    rw [hw_succ]; exact le_add_of_nonneg_right (abs_nonneg _)
  have hak : ∀ k n, k < n → |a k| ≤ w n := fun k n h =>
    (by rw [hw_succ]; exact le_add_of_nonneg_left (hw0 k) : |a k| ≤ w (k + 1)).trans (hwmono h)
  exact ⟨a, w, N, haA, hw0, hak, ha, hNpos, hMN⟩

/-- The disjointification of the Dunford–Pettis proof: from a growth sequence, disjoint pieces
`0 ≤ dᵢ ≤ bᵢ⁺` with `‖dᵢ‖ > ε/2`. -/
theorem exists_disjoint_pieces {b w : ℕ → E} {N : ℕ → ℕ} {M ε : ℝ} (hε : 0 < ε)
    (hbM : ∀ j, ‖b j‖ ≤ M) (hw0 : ∀ j, 0 ≤ w j) (hbw : ∀ i j, i < j → |b i| ≤ w j)
    (hbt : ∀ j, ε < ‖((b j)⁺ - N j • w j)⁺‖) (hNpos : ∀ j, (0 : ℝ) < N j)
    (hMN : ∀ j, M / N j ≤ ε / 2 ^ (j + 3)) :
    ∃ d : ℕ → E, (∀ i, 0 ≤ d i) ∧ (∀ i, d i ≤ (b i)⁺) ∧ (∀ i j, i ≠ j → d i ⊓ d j = 0) ∧
      ∀ i, ε / 2 < ‖d i‖ := by
  set t : ℕ → E := fun j => ((b j)⁺ - N j • w j)⁺
  have ht0 : ∀ j, 0 ≤ t j := fun j => posPart_nonneg _
  have htb : ∀ j, t j ≤ (b j)⁺ := fun j => by
    calc t j ≤ ((b j)⁺)⁺ := posPart_mono (sub_le_self _ (nsmul_nonneg (hw0 j) _))
      _ = (b j)⁺ := posPart_of_nonneg (posPart_nonneg _)
  have htε : ∀ j, ε < ‖t j‖ := fun j => hbt j
  -- almost disjointness
  have hcross : ∀ i j, i < j → ‖bpPos (t j) (t i)‖ ≤ ε / 2 ^ (j + 3) := by
    intro i j hij
    set x := |b j|
    set y := |b i|
    have hx : 0 ≤ x := abs_nonneg _
    have hy : 0 ≤ y := abs_nonneg _
    have hti : t i ≤ y := (htb i).trans (posPart_le_abs' _)
    have htj : t j ≤ (x - N j • y)⁺ := posPart_mono (sub_le_sub (posPart_le_abs' _)
      (nsmul_le_nsmul_right (hbw i j hij) _))
    set Y := bpPos ((x - N j • y)⁺) y
    have h1 : bpPos (t j) (t i) ≤ Y :=
      (bpPos_mono hL (ht0 j) (ht0 i) hti).trans
        (bpPos_mono_left hL (ht0 j) (posPart_nonneg _) htj hy)
    have hY0 : 0 ≤ Y := bpPos_nonneg hL (posPart_nonneg _) hy
    have h2 := nsmul_bpPos_posPart_le hL hx hy (N j)
    have h3 : (N j : ℝ) * ‖Y‖ ≤ M := by
      have := norm_le_of_nonneg_le (nsmul_nonneg hY0 _) h2
      rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast, norm_abs_eq_norm] at this
      exact this.trans (hbM j)
    have h4 : ‖Y‖ ≤ M / N j := by rw [le_div_iff₀ (hNpos _), mul_comm]; exact h3
    exact (norm_le_of_nonneg_le (bpPos_nonneg hL (ht0 j) (ht0 i)) h1).trans
      (h4.trans (hMN _))
  -- disjointification
  set Rs : ℕ → ℕ → E := fun i K => ∑ j ∈ Ico (i + 1) (i + 1 + K), t j
  have hRs0 : ∀ i K, 0 ≤ Rs i K := fun i K => sum_nonneg fun j _ => ht0 j
  have hRsmono : ∀ i, Monotone (Rs i) := fun i K K' h =>
    sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (by omega)) fun j _ _ => ht0 j
  set W : ℕ → ℕ → E := fun i K => bpPos (Rs i K) (t i)
  have hWmono : ∀ i, Monotone (W i) := fun i K K' h =>
    bpPos_mono_left hL (hRs0 i K) (hRs0 i K') (hRsmono i h) (ht0 i)
  have hW : ∀ i, ∃ z, Tendsto (W i) atTop (𝓝 z) := fun i =>
    exists_tendsto_of_monotone hL (fun K => bpPos_nonneg hL (hRs0 i K) (ht0 i)) (hWmono i)
      (y := t i) fun K => bpPos_le hL (hRs0 i K) (ht0 i)
  choose z hz using hW
  have hz0 : ∀ i, 0 ≤ z i := fun i =>
    ge_of_tendsto (hz i) (Eventually.of_forall fun K => bpPos_nonneg hL (hRs0 i K) (ht0 i))
  have hzt : ∀ i, z i ≤ t i := fun i =>
    le_of_tendsto (hz i) (Eventually.of_forall fun K => bpPos_le hL (hRs0 i K) (ht0 i))
  have hWz : ∀ i K, W i K ≤ z i := fun i K => (hWmono i).ge_of_tendsto (hz i) K
  have hznorm : ∀ i, ‖z i‖ ≤ ε / 4 := by
    intro i
    refine le_of_tendsto ((continuous_norm.tendsto _).comp (hz i))
      (Eventually.of_forall fun K => ?_)
    show ‖W i K‖ ≤ ε / 4
    have h1 : W i K ≤ ∑ j ∈ Ico (i + 1) (i + 1 + K), bpPos (t j) (t i) :=
      bpPos_sum_le hL ht0 (ht0 i) _
    have h2 := norm_le_of_nonneg_le (bpPos_nonneg hL (hRs0 i K) (ht0 i)) h1
    rw [norm_sum_of_lSpace hL _ _ fun j => bpPos_nonneg hL (ht0 j) (ht0 i)] at h2
    refine h2.trans ?_
    calc ∑ j ∈ Ico (i + 1) (i + 1 + K), ‖bpPos (t j) (t i)‖
        ≤ ∑ j ∈ Ico (i + 1) (i + 1 + K), ε / 2 ^ (j + 3) :=
          sum_le_sum fun j hj => hcross i j (by rw [mem_Ico] at hj; omega)
      _ ≤ ∑ j ∈ range (i + 1 + K), ε / 2 ^ (j + 3) :=
          sum_le_sum_of_subset_of_nonneg (fun j hj => by
            rw [mem_Ico] at hj; rw [mem_range]; omega) fun j _ _ => by positivity
      _ = ε / 8 * ∑ j ∈ range (i + 1 + K), (1 / 2 : ℝ) ^ j := by
          rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
          rw [one_div_pow, pow_add]; ring
      _ ≤ ε / 8 * 2 := by gcongr; exact sum_geometric_two_le _
      _ = ε / 4 := by ring
  set d : ℕ → E := fun i => t i - z i
  have hd0 : ∀ i, 0 ≤ d i := fun i => sub_nonneg.2 (hzt i)
  have hdt : ∀ i, d i ≤ t i := fun i => sub_le_self _ (hz0 i)
  have hdnorm : ∀ i, ε / 2 < ‖d i‖ := by
    intro i
    have := hL (d i) (z i) (hd0 i) (hz0 i)
    rw [show d i + z i = t i from sub_add_cancel _ _] at this
    linarith [htε i, hznorm i]
  have hdt' : ∀ i j, i < j → d i ⊓ t j = 0 := by
    intro i j hij
    set K := j - i
    have h1 : d i ≤ t i - W i K := sub_le_sub_left (hWz i K) _
    have h2 := sub_bpPos_inf_eq_zero hL (hRs0 i K) (ht0 i)
    have h3 : t j ≤ Rs i K :=
      single_le_sum (fun j _ => ht0 j) (mem_Ico.2 ⟨by omega, by omega⟩)
    refine le_antisymm ?_ (le_inf (hd0 i) (ht0 j))
    calc d i ⊓ t j ≤ (t i - W i K) ⊓ Rs i K := inf_le_inf h1 h3
      _ = 0 := h2
  have hdis : ∀ i j, i ≠ j → d i ⊓ d j = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact le_antisymm ((inf_le_inf_left _ (hdt j)).trans (hdt' i j h).le)
        (le_inf (hd0 i) (hd0 j))
    · rw [inf_comm]
      exact le_antisymm ((inf_le_inf_left _ (hdt i)).trans (hdt' j i h).le)
        (le_inf (hd0 j) (hd0 i))
  exact ⟨d, hd0, fun i => (hdt i).trans (htb i), hdis, hdnorm⟩

/-- The core of Dunford–Pettis: on a relatively weakly sequentially compact set of an L-space,
`‖(a⁺ - u)⁺‖ ≤ ε` uniformly for a suitable `u ≥ 0`. -/
theorem exists_posPart_sub_le {A : Set E} (hA : IsRelWeaklySeqCompact A) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : E, 0 ≤ u ∧ ∀ a ∈ A, ‖(a⁺ - u)⁺‖ ≤ ε := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨R, hR⟩ := bounded_of_isRelWeaklySeqCompact hA
  set M := |R| + 1
  have hM : 0 < M := by positivity
  have hAM : ∀ a ∈ A, ‖a‖ ≤ M := fun a ha => (hR a ha).trans (by linarith [le_abs_self R])
  obtain ⟨a, w, N, haA, hw0, hak, ha, hNpos, hMN⟩ := exists_growth_seq hL hε hM hcon
  -- a weakly convergent subsequence
  obtain ⟨φ, aL, hφ, hconv⟩ := hA a haA
  set b : ℕ → E := fun j => a (φ j)
  have hbM : ∀ j, ‖b j‖ ≤ M := fun j => hAM _ (haA _)
  obtain ⟨d, hd0, hdb, hdis, hdnorm⟩ := exists_disjoint_pieces hL (b := b) (w := fun j => w (φ j))
    (N := fun j => N (φ j)) hε hbM (fun j => hw0 _) (fun i j hij => hak _ _ (hφ hij))
    (fun j => ha _) (fun j => hNpos _) (fun j => (hMN _).trans
      (div_le_div_of_nonneg_left hε.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (hφ.id_le j) 3))))
  -- the functionals
  set ψ : ℕ → StrongDual ℝ E := fun i => bpFun hL (hd0 i)
  have hψsum : ∀ y J, ∑ i ∈ range J, |ψ i y| ≤ ‖y‖ := fun y J =>
    sum_abs_bpFun_le hL hd0 hdis y J
  have hψsumm : ∀ y, Summable fun i => |ψ i y| := fun y =>
    summable_of_sum_range_le (fun _ => abs_nonneg _) (hψsum y)
  have hdiag : ∀ k, ε / 2 ≤ ψ k (b k) := by
    intro k
    have hneg : bpPos (d k) (b k)⁻ = 0 := by
      refine bpPos_eq_zero hL (hd0 k) (negPart_nonneg _) (le_antisymm ?_
        (le_inf (negPart_nonneg _) (hd0 k)))
      calc (b k)⁻ ⊓ d k ≤ (b k)⁻ ⊓ (b k)⁺ := inf_le_inf_left _ (hdb k)
        _ = 0 := by rw [inf_comm]; exact posPart_inf_negPart_eq_zero _
    have hpos : d k ≤ bpPos (d k) (b k)⁺ := by
      calc d k = bpPos (d k) (d k) := (bpPos_self hL (hd0 k)).symm
        _ ≤ bpPos (d k) (b k)⁺ := bpPos_mono hL (hd0 k) (hd0 k) (hdb k)
    show ε / 2 ≤ bpFun hL (hd0 k) (b k)
    rw [bpFun_apply, hneg, norm_zero, sub_zero]
    exact (hdnorm k).le.trans (norm_le_of_nonneg_le (hd0 k) hpos)
  -- the functionals `Σ_{i ∈ S} ψ i`
  have hG : ∀ S : Set ℕ, ∃ G : StrongDual ℝ E, ∀ y, G y = ∑' i, S.indicator (fun i => ψ i y) i := by
    intro S
    have hs : ∀ y, Summable (S.indicator fun i => ψ i y) := fun y => (hψsumm y).of_abs.indicator S
    refine ⟨LinearMap.mkContinuous
      { toFun := fun y => ∑' i, S.indicator (fun i => ψ i y) i
        map_add' := fun x y => by
          have : S.indicator (fun i => ψ i (x + y)) =
              S.indicator (fun i => ψ i x) + S.indicator (fun i => ψ i y) := by
            funext i; simp only [Set.indicator, Pi.add_apply]; split_ifs <;> simp
          show ∑' i, S.indicator (fun i => ψ i (x + y)) i = _
          rw [this]; exact (hs x).tsum_add (hs y)
        map_smul' := fun c x => by
          have : S.indicator (fun i => ψ i (c • x)) =
              fun i => c * S.indicator (fun i => ψ i x) i := by
            funext i; simp only [Set.indicator]; split_ifs <;> simp
          simp only [RingHom.id_apply, smul_eq_mul]
          rw [this, tsum_mul_left] } 1 fun y => ?_, fun y => rfl⟩
    simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
    have hab : Summable fun i => ‖S.indicator (fun i => ψ i y) i‖ := by
      simpa [Real.norm_eq_abs] using (hs y).abs
    refine (norm_tsum_le_tsum_norm hab).trans ?_
    calc ∑' i, ‖S.indicator (fun i => ψ i y) i‖ ≤ ∑' i, |ψ i y| :=
          Summable.tsum_le_tsum (fun i => by
            simp only [Set.indicator, Real.norm_eq_abs]; split_ifs <;> simp) hab (hψsumm y)
      _ ≤ ‖y‖ := Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) (hψsum y)
  -- the gliding hump
  set u : ℕ → ℕ → ℝ := fun k i => ψ i (b k) - ψ i aL
  refine gliding_hump (u := u) (M := M + ‖aL‖) (δ := ε / 4) (by positivity) ?_ ?_ ?_ ?_
  · intro k J
    calc ∑ i ∈ range J, |u k i| ≤ ∑ i ∈ range J, (|ψ i (b k)| + |ψ i aL|) :=
          sum_le_sum fun i _ => abs_sub _ _
      _ = ∑ i ∈ range J, |ψ i (b k)| + ∑ i ∈ range J, |ψ i aL| := sum_add_distrib
      _ ≤ M + ‖aL‖ := add_le_add ((hψsum _ J).trans (hbM k)) (hψsum _ J)
  · intro i
    have := hconv (ψ i)
    simpa [u] using this.sub_const (ψ i aL)
  · intro S
    obtain ⟨G, hGy⟩ := hG S
    have hlim := (hconv G).sub_const (G aL)
    rw [sub_self] at hlim
    refine hlim.congr fun k => ?_
    show G (b k) - G aL = _
    rw [hGy, hGy, ← ((hψsumm _).of_abs.indicator S).tsum_sub ((hψsumm _).of_abs.indicator S)]
    congr 1; funext i
    simp only [u, Set.indicator]; split_ifs <;> simp
  · have h0 : Tendsto (fun i => ψ i aL) atTop (𝓝 0) := (hψsumm aL).of_abs.tendsto_atTop_zero
    filter_upwards [(h0.abs.eventually (ge_mem_nhds (show |(0 : ℝ)| < ε / 4 by
      rw [abs_zero]; positivity)))] with k hk
    have := hdiag k
    show ε / 4 ≤ ψ k (b k) - ψ k aL
    have := le_abs_self (ψ k aL)
    linarith

/-- **Thesis, Theorem 2.26 (Dunford–Pettis)**, the direction used in the thesis: in an L-space, a
relatively weakly (sequentially) compact set is almost order bounded. -/
theorem thesis_theorem_2_26 {A : Set E} (hA : IsRelWeaklySeqCompact A) :
    IsAlmostOrderBounded A := by
  intro ε hε
  have hA' : IsRelWeaklySeqCompact (-A) := by
    intro x hx
    obtain ⟨φ, y, hφ, hy⟩ := hA (fun n => -x n) fun n => Set.mem_neg.1 (hx n)
    exact ⟨φ, -y, hφ, fun f => by simpa using (hy f).neg⟩
  obtain ⟨u₁, hu₁, h₁⟩ := exists_posPart_sub_le hL hA (half_pos hε)
  obtain ⟨u₂, hu₂, h₂⟩ := exists_posPart_sub_le hL hA' (half_pos hε)
  set u := u₁ + u₂
  have hu : 0 ≤ u := add_nonneg hu₁ hu₂
  refine ⟨u, hu, fun a haA => ⟨a⁺ ⊓ u - a⁻ ⊓ u, (a⁺ - u)⁺ - (a⁻ - u)⁺, ?_, ?_, ?_⟩⟩
  · have h1 := inf_add_posPart_sub a⁺ u
    have h2 := inf_add_posPart_sub a⁻ u
    rw [inf_comm] at h1 h2
    calc a = a⁺ - a⁻ := (posPart_sub_negPart a).symm
      _ = (a⁺ ⊓ u + (a⁺ - u)⁺) - (a⁻ ⊓ u + (a⁻ - u)⁺) := by rw [h1, h2]
      _ = _ := by abel
  · have hp : 0 ≤ a⁺ ⊓ u := le_inf (posPart_nonneg a) hu
    have hq : 0 ≤ a⁻ ⊓ u := le_inf (negPart_nonneg a) hu
    have hpq : (a⁺ ⊓ u) ⊓ (a⁻ ⊓ u) = 0 := le_antisymm
      ((inf_le_inf inf_le_left inf_le_left).trans (posPart_inf_negPart_eq_zero a).le)
      (le_inf hp hq)
    rw [abs_sub_of_inf_eq_zero hp hq hpq]
    exact add_le_of_inf_eq_zero hpq inf_le_right inf_le_right
  · have hm1 : (a⁺ - u)⁺ ≤ (a⁺ - u₁)⁺ :=
      posPart_mono (sub_le_sub_left (le_add_of_nonneg_right hu₂) _)
    have hm2 : (a⁻ - u)⁺ ≤ ((-a)⁺ - u₂)⁺ := by
      rw [posPart_neg]; exact posPart_mono (sub_le_sub_left (le_add_of_nonneg_left hu₁) _)
    have n1 := (norm_le_of_nonneg_le (posPart_nonneg _) hm1).trans (h₁ a haA)
    have n2 := (norm_le_of_nonneg_le (posPart_nonneg _) hm2).trans
      (h₂ (-a) (Set.neg_mem_neg.2 haA))
    calc ‖(a⁺ - u)⁺ - (a⁻ - u)⁺‖ ≤ ‖(a⁺ - u)⁺‖ + ‖(a⁻ - u)⁺‖ := norm_sub_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add n1 n2
      _ = ε := by ring

/-- **Theorem 2.26**, for relatively weakly compact sets (via Šmulian). -/
theorem thesis_theorem_2_26' {A : Set E} (hA : IsRelWeaklyCompact A) : IsAlmostOrderBounded A :=
  thesis_theorem_2_26 hL (isRelWeaklySeqCompact_of_isRelWeaklyCompact hA)

/-- **Thesis, Corollary 2.29.** A normalized finitely disjoint sequence in an L-space is not
relatively weakly compact. -/
theorem thesis_corollary_2_29 (v : ℕ → E) (hnorm : ∀ n, ‖v n‖ = 1)
    (hfd : ∀ N, ∃ T : Finset ℕ, T.card = N ∧ ∀ i ∈ T, ∀ j ∈ T, i ≠ j → |v i| ⊓ |v j| = 0) :
    ¬ IsRelWeaklyCompact (Set.range v) := by
  classical
  intro hK
  obtain ⟨u, hu, hF⟩ := thesis_theorem_2_26' hL hK (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖u‖)
  obtain ⟨T, hT, hTdis⟩ := hfd N
  have hinj : Set.InjOn v T := by
    intro i hi j hj hij
    by_contra hne
    have h := hTdis i hi j hj hne
    rw [hij, inf_idem] at h
    have h0 : ‖v j‖ = 0 := by rw [← norm_abs_eq_norm, h, norm_zero]
    rw [hnorm j] at h0
    exact one_ne_zero h0
  set G := T.image v
  have hG : G.card = N := by rw [card_image_of_injOn hinj, hT]
  have h27 := thesis_lemma_2_27 hL hu (ε := 1 / 2) G
    (by
      intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
      exact hTdis i hi j hj fun h => hxy (by rw [h]))
    (by intro x hx; obtain ⟨i, -, rfl⟩ := mem_image.1 hx; exact hnorm i)
    (by intro x hx; obtain ⟨i, -, rfl⟩ := mem_image.1 hx; exact hF _ ⟨i, rfl⟩)
  rw [hG] at h27
  linarith

end GM
