import GrothendieckMarcinkiewicz.Lattice.CKDualCompact
import GrothendieckMarcinkiewicz.Lattice.Extraction

/-!
# Grothendieck's weak compactness criterion (Theorem 2.24)

**Thesis, Theorem 2.24, (i) ⇔ (iii)** (`thesis_theorem_2_24`). For a bounded set `A` of `C(K)'`
(`K` compact Hausdorff): `A` is relatively weakly compact iff for every sequence `(fₙ)` of
pairwise disjoint norm one functions in `C(K)`, `∫ fₙ dμ → 0` uniformly in `μ ∈ A`.

Proof.
* (i) ⇒ (iii): by Dunford–Pettis (Theorem 2.26, the dual is an L-space by Theorem 2.13) `A` is
  almost order bounded, `A ⊆ [-u, u] + ε ball`; and `u(|fₙ|) → 0` since `Σ |fₙ| ≤ 1`.
* (iii) ⇒ (i): if `A` is not relatively weakly compact, it is not almost order bounded (the
  converse of Dunford–Pettis, `isRelWeaklyCompact_of_isAlmostOrderBounded`). The construction of
  the Dunford–Pettis proof (`exists_growth_seq`, `exists_disjoint_pieces`) gives `bᵢ ∈ ±A` and
  pairwise disjoint positive `dᵢ ≤ bᵢ⁺` with `‖dᵢ‖ > ε/2`; the extraction lemma
  (`exists_disjoint_extraction`) gives disjoint `h_m ∈ [0, 1]` with `d_{σ m}(h_m) ≥ ‖d_{σ m}‖/8`;
  and since `d ⊥ b⁻`, cutting `h_m` down (`FDisjoint`) makes `b⁻` small on it, so
  `b_{σ m}(f_m) ≥ ε/32` (`exists_testfun_of_not_isAlmostOrderBounded`).
-/

open Filter Topology Set Finset Pointwise

namespace GM

section General

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

/-- Almost order boundedness from uniform estimates of the positive parts on `A` and `-A`. -/
theorem isAlmostOrderBounded_of_posPart {A : Set E}
    (h₁ : ∀ ε > 0, ∃ u, 0 ≤ u ∧ ∀ a ∈ A, ‖(a⁺ - u)⁺‖ ≤ ε)
    (h₂ : ∀ ε > 0, ∃ u, 0 ≤ u ∧ ∀ a ∈ -A, ‖(a⁺ - u)⁺‖ ≤ ε) : IsAlmostOrderBounded A := by
  intro ε hε
  obtain ⟨u₁, hu₁, h₁⟩ := h₁ _ (half_pos hε)
  obtain ⟨u₂, hu₂, h₂⟩ := h₂ _ (half_pos hε)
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

omit [HasSolidNorm E] [NormedSpace ℝ E] in
/-- A finite sum of pairwise disjoint positive elements below `z` is below `z`. -/
theorem sum_range_le_of_disjoint {g : ℕ → E} (hg : ∀ i, 0 ≤ g i)
    (hdis : ∀ i j, i ≠ j → g i ⊓ g j = 0) {z : E} (hz : ∀ i, g i ≤ z) (J : ℕ) :
    ∑ i ∈ range J, g i ≤ z := by
  have key : ∀ J, ∑ i ∈ range J, g i ≤ z ∧ ∀ k, J ≤ k → (∑ i ∈ range J, g i) ⊓ g k = 0 := by
    intro J
    induction J with
    | zero =>
      simp only [range_zero, sum_empty]
      exact ⟨(hg 0).trans (hz 0), fun k _ => inf_eq_left.2 (hg k)⟩
    | succ J ih =>
      obtain ⟨h1, h2⟩ := ih
      have hS0 : 0 ≤ ∑ i ∈ range J, g i := sum_nonneg fun i _ => hg i
      rw [sum_range_succ]
      refine ⟨add_le_of_inf_eq_zero (h2 J le_rfl) h1 (hz J), fun k hk => ?_⟩
      refine le_antisymm ?_ (le_inf (add_nonneg hS0 (hg J)) (hg k))
      calc (∑ i ∈ range J, g i + g J) ⊓ g k ≤ (∑ i ∈ range J, g i) ⊓ g k + g J ⊓ g k :=
            add_inf_le_of_nonneg hS0 (hg J) (hg k)
        _ = 0 := by rw [h2 k (by omega), hdis J k (by omega), add_zero]
  exact (key J).1

omit [HasSolidNorm E] in
theorem FDisjoint.smul {f g : StrongDual ℝ E} (h : FDisjoint f g) (hf : IsPosFun f)
    (hg : IsPosFun g) {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') : FDisjoint (c • f) (c' • g) := by
  intro u hu ε hε
  have hk : 0 < c + c' + 1 := by linarith
  obtain ⟨x, hx0, hxu, hlt⟩ := h u hu (ε / (c + c' + 1)) (by positivity)
  refine ⟨x, hx0, hxu, ?_⟩
  simp only [smul_apply, smul_eq_mul]
  have h1 := hf x hx0
  have h2 := hg (u - x) (sub_nonneg.2 hxu)
  calc c * f x + c' * g (u - x) ≤ (c + c' + 1) * (f x + g (u - x)) := by nlinarith
    _ < (c + c' + 1) * (ε / (c + c' + 1)) := mul_lt_mul_of_pos_left hlt hk
    _ = ε := by field_simp

end General

section CK

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem ContinuousMap.norm_le_one_iff_abs_le (f : C(X, ℝ)) : ‖f‖ ≤ 1 ↔ |f| ≤ 1 := by
  rw [ContinuousMap.norm_le f zero_le_one, ContinuousMap.le_def]
  simp [Real.norm_eq_abs]

theorem isLSpace_dual_C : IsLSpace (LDual C(X, ℝ)) := fun f g hf hg =>
  thesis_theorem_2_13_ii (u := (1 : C(X, ℝ))) ContinuousMap.norm_le_one_iff_abs_le
    (f := LDual.toDual f) (g := LDual.toDual g) hf hg

variable [MeasurableSpace X] [BorelSpace X]

/-- The test functions, from uniform failure of the positive part estimate. -/
theorem exists_testfun_of_posPart {A : Set (LDual C(X, ℝ))} {M ε : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hAM : ∀ a ∈ A, ‖a‖ ≤ M) (hcon : ∀ u : LDual C(X, ℝ), 0 ≤ u → ∃ a ∈ A, ε < ‖(a⁺ - u)⁺‖) :
    ∃ (f : ℕ → C(X, ℝ)) (b : ℕ → LDual C(X, ℝ)), (∀ m, b m ∈ A) ∧
      (∀ m x, 0 ≤ f m x ∧ f m x ≤ 1) ∧ (∀ i j, i ≠ j → f i ⊓ f j = 0) ∧
      ∀ m, ε / 32 ≤ b m (f m) := by
  have hL : IsLSpace (LDual C(X, ℝ)) := isLSpace_dual_C
  obtain ⟨a, w, N, haA, hw0, hak, ha, hNpos, hMN⟩ := exists_growth_seq hL hε hM hcon
  obtain ⟨d, hd0, hdb, hdis, hdnorm⟩ :=
    exists_disjoint_pieces hL hε (fun j => hAM _ (haA j)) hw0 hak ha hNpos hMN
  have hdpos : ∀ i, 0 < ‖d i‖ := fun i => (half_pos hε).trans (hdnorm i)
  have hd1 : ∀ i, d i 1 = ‖d i‖ := fun i =>
    (norm_eq_apply_unit ContinuousMap.norm_le_one_iff_abs_le (f := LDual.toDual (d i))
      (hd0 i)).symm
  set ψ : ℕ → StrongDual ℝ C(X, ℝ) := fun i => ‖d i‖⁻¹ • LDual.toDual (d i)
  have hψpos : ∀ i, IsPosFun (ψ i) := fun i x hx => by
    simp only [ψ, smul_apply, smul_eq_mul, LDual.toDual_apply]
    exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (hd0 i x hx)
  have hψ1 : ∀ i, ψ i 1 = 1 := fun i => by
    simp only [ψ, smul_apply, smul_eq_mul, LDual.toDual_apply, hd1]
    exact inv_mul_cancel₀ (hdpos i).ne'
  have hfdis : ∀ i j, i ≠ j → FDisjoint (LDual.toDual (d i)) (LDual.toDual (d j)) :=
    fun i j hij => (LDual.inf_eq_zero_iff (hd0 i) (hd0 j)).1 (hdis i j hij)
  have hψfd : FinitelyDisjoint ψ := fun n => ⟨range n, card_range n, fun i _ j _ hij =>
    (hfdis i j hij).smul (hd0 i) (hd0 j) (inv_nonneg.2 (norm_nonneg _))
      (inv_nonneg.2 (norm_nonneg _))⟩
  obtain ⟨σ, h, hσ, hh01, hhdis, hhψ⟩ := exists_disjoint_extraction ψ hψpos hψ1 hψfd
  have hh0 : ∀ m, (0 : C(X, ℝ)) ≤ h m := fun m x => (hh01 m x).1
  -- `d ⊥ b⁻`: cut the `h m` down
  have hdneg : ∀ i, FDisjoint (LDual.toDual (d i)) (LDual.toDual (a i)⁻) := fun i =>
    (LDual.inf_eq_zero_iff (hd0 i) (negPart_nonneg _)).1 (le_antisymm
      (calc d i ⊓ (a i)⁻ ≤ (a i)⁺ ⊓ (a i)⁻ := inf_le_inf_right _ (hdb i)
        _ = 0 := posPart_inf_negPart_eq_zero _)
      (le_inf (hd0 i) (negPart_nonneg _)))
  choose x hx0 hxh hxlt using fun m => hdneg (σ m) (h m) (hh0 m) (ε / 64) (by positivity)
  set f : ℕ → C(X, ℝ) := fun m => h m - x m
  have hf0 : ∀ m, 0 ≤ f m := fun m => sub_nonneg.2 (hxh m)
  have hfh : ∀ m, f m ≤ h m := fun m => sub_le_self _ (hx0 m)
  refine ⟨f, fun m => a (σ m), fun m => haA _, fun m y => ⟨hf0 m y, (hfh m y).trans (hh01 m y).2⟩,
    fun i j hij => le_antisymm ((inf_le_inf (hfh i) (hfh j)).trans (hhdis i j hij).le)
      (le_inf (hf0 i) (hf0 j)), fun m => ?_⟩
  set i := σ m
  have hsplit : a i (f m) = (a i)⁺ (f m) - (a i)⁻ (f m) := by
    conv_lhs => rw [← posPart_sub_negPart (a i)]
    rfl
  have h1 : d i (f m) ≤ (a i)⁺ (f m) := hdb i _ (hf0 m)
  have h2 : d i (f m) = d i (h m) - d i (x m) := map_sub _ _ _
  have h3 : ‖d i‖ / 8 ≤ d i (h m) := by
    have := hhψ m
    simp only [ψ, smul_apply, smul_eq_mul, LDual.toDual_apply] at this
    rw [inv_mul_eq_div, le_div_iff₀ (hdpos i)] at this
    linarith
  have h4 := hxlt m
  simp only [LDual.toDual_apply] at h4
  have h5 : 0 ≤ d i (x m) := hd0 i _ (hx0 m)
  have h6 : 0 ≤ (a i)⁻ (h m - x m) := negPart_nonneg (a i) _ (hf0 m)
  have h7 := hdnorm i
  show ε / 32 ≤ a i (f m)
  rw [hsplit]
  have : (a i)⁻ (f m) = (a i)⁻ (h m - x m) := rfl
  linarith

/-- Uniform failure of almost order boundedness gives disjoint test functions in `[0, 1]`. -/
theorem exists_testfun_of_not_isAlmostOrderBounded {A : Set (LDual C(X, ℝ))}
    (hbd : ∃ M, ∀ a ∈ A, ‖a‖ ≤ M) (hA : ¬ IsAlmostOrderBounded A) :
    ∃ γ > 0, ∃ (f : ℕ → C(X, ℝ)) (b : ℕ → LDual C(X, ℝ)), (∀ m, b m ∈ A) ∧
      (∀ m x, 0 ≤ f m x ∧ f m x ≤ 1) ∧ (∀ i j, i ≠ j → f i ⊓ f j = 0) ∧
      ∀ m, γ ≤ |b m (f m)| := by
  obtain ⟨M₀, hM₀⟩ := hbd
  set M := |M₀| + 1
  have hM : 0 < M := by positivity
  have hAM : ∀ a ∈ A, ‖a‖ ≤ M := fun a ha => (hM₀ a ha).trans (by linarith [le_abs_self M₀])
  by_cases h₁ : ∀ ε > 0, ∃ u, 0 ≤ u ∧ ∀ a ∈ A, ‖(a⁺ - u)⁺‖ ≤ ε
  · by_cases h₂ : ∀ ε > 0, ∃ u, 0 ≤ u ∧ ∀ a ∈ -A, ‖(a⁺ - u)⁺‖ ≤ ε
    · exact absurd (isAlmostOrderBounded_of_posPart h₁ h₂) hA
    · push Not at h₂
      obtain ⟨ε, hε, hcon⟩ := h₂
      obtain ⟨f, b, hbA, hf01, hfdis, hb⟩ := exists_testfun_of_posPart hε hM
        (fun a ha => by simpa using hAM _ (Set.mem_neg.1 ha)) hcon
      refine ⟨ε / 32, by positivity, f, fun m => -b m, fun m => Set.mem_neg.1 (hbA m), hf01,
        hfdis, fun m => ?_⟩
      have : (-b m) (f m) = -(b m (f m)) := rfl
      rw [this, abs_neg]; exact (hb m).trans (le_abs_self _)
  · push Not at h₁
    obtain ⟨ε, hε, hcon⟩ := h₁
    obtain ⟨f, b, hbA, hf01, hfdis, hb⟩ := exists_testfun_of_posPart hε hM hAM hcon
    exact ⟨ε / 32, by positivity, f, b, hbA, hf01, hfdis, fun m => (hb m).trans (le_abs_self _)⟩

/-- **Thesis, Theorem 2.24 (Grothendieck's weak compactness criterion), (i) ⇔ (iii).** A bounded
set `A` of `C(K)'` is relatively weakly compact iff `a(fₙ) → 0` uniformly on `A` for every
sequence of pairwise disjoint norm one `fₙ ∈ C(K)`. -/
theorem thesis_theorem_2_24 {A : Set (LDual C(X, ℝ))} (hbd : ∃ M, ∀ a ∈ A, ‖a‖ ≤ M) :
    IsRelWeaklyCompact (LDual.toDual '' A) ↔
      ∀ f : ℕ → C(X, ℝ), (∀ m, ‖f m‖ = 1) → (∀ i j, i ≠ j → |f i| ⊓ |f j| = 0) →
        ∀ γ > 0, ∀ᶠ m in atTop, ∀ a ∈ A, |a (f m)| < γ := by
  have hL : IsLSpace (LDual C(X, ℝ)) := isLSpace_dual_C
  constructor
  · -- (i) ⇒ (iii), by Dunford–Pettis
    intro hK f hf1 hfdis γ hγ
    have hK' : IsRelWeaklyCompact A := by
      have : LDual.toDual '' A = A := Set.image_id' A
      rw [this] at hK; exact hK
    obtain ⟨u, hu, hu'⟩ := thesis_theorem_2_26' hL hK' (γ / 4) (by positivity)
    -- `u(|f m|) → 0`
    have habs1 : ∀ m, |f m| ≤ 1 := fun m => (ContinuousMap.norm_le_one_iff_abs_le _).1 (hf1 m).le
    have hsum : ∀ J, ∑ m ∈ range J, u |f m| ≤ u 1 := fun J => by
      rw [← map_sum]
      exact sub_nonneg.1 (by
        rw [← map_sub]
        exact hu _ (sub_nonneg.2 (sum_range_le_of_disjoint (fun m => abs_nonneg _) hfdis habs1 J)))
    have hsumm : Summable fun m => u |f m| :=
      summable_of_sum_range_le (fun m => hu _ (abs_nonneg _)) hsum
    filter_upwards [hsumm.tendsto_atTop_zero.eventually (gt_mem_nhds (half_pos hγ))] with m hm
    intro a ha
    obtain ⟨b, c, rfl, hb, hc⟩ := hu' a ha
    have h1 : |b (f m)| ≤ u |f m| := (LDual.abs_apply_le b (f m)).trans (hb _ (abs_nonneg _))
    have h2 : |c (f m)| ≤ γ / 4 := by
      rw [← Real.norm_eq_abs]
      calc ‖c (f m)‖ ≤ ‖LDual.toDual c‖ * ‖f m‖ := (LDual.toDual c).le_opNorm _
        _ ≤ γ / 4 * 1 := by rw [hf1, LDual.norm_toDual]; gcongr
        _ = γ / 4 := mul_one _
    calc |(b + c) (f m)| = |b (f m) + c (f m)| := rfl
      _ ≤ |b (f m)| + |c (f m)| := abs_add_le _ _
      _ < γ := by linarith
  · -- (iii) ⇒ (i), through the converse of Dunford–Pettis and the test functions
    intro h
    by_contra hK
    have hA : ¬ IsAlmostOrderBounded A := fun hA =>
      hK (isRelWeaklyCompact_of_isAlmostOrderBounded hA)
    obtain ⟨γ, hγ, f, b, hbA, hf01, hfdis, hb⟩ := exists_testfun_of_not_isAlmostOrderBounded hbd hA
    have hf0 : ∀ m, 0 ≤ f m := fun m x => (hf01 m x).1
    have hfne : ∀ m, f m ≠ 0 := fun m hm => by
      have := hb m; rw [hm, map_zero, abs_zero] at this; linarith
    have hfn : ∀ m, 0 < ‖f m‖ := fun m => norm_pos_iff.2 (hfne m)
    have hfle : ∀ m, ‖f m‖ ≤ 1 := fun m =>
      (ContinuousMap.norm_le _ zero_le_one).2 fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf01 m x).1]; exact (hf01 m x).2
    set g : ℕ → C(X, ℝ) := fun m => ‖f m‖⁻¹ • f m
    have hg1 : ∀ m, ‖g m‖ = 1 := fun m => by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hfn m).ne']
    have hgdis : ∀ i j, i ≠ j → |g i| ⊓ |g j| = 0 := by
      intro i j hij
      ext x
      have hfx := congrArg (fun k : C(X, ℝ) => k x) (hfdis i j hij)
      simp only [ContinuousMap.inf_apply, ContinuousMap.zero_apply] at hfx
      simp only [g, ContinuousMap.inf_apply, ContinuousMap.abs_apply, ContinuousMap.smul_apply,
        smul_eq_mul, ContinuousMap.zero_apply, abs_mul, abs_inv, abs_norm,
        abs_of_nonneg (hf01 i x).1, abs_of_nonneg (hf01 j x).1]
      rcases min_eq_iff.1 hfx with ⟨hi, -⟩ | ⟨hj, -⟩
      · rw [hi, mul_zero]
        exact min_eq_left (mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (hf01 j x).1)
      · rw [hj, mul_zero]
        exact min_eq_right (mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (hf01 i x).1)
    obtain ⟨m, hm⟩ := (h g hg1 hgdis γ hγ).exists
    have := hm (b m) (hbA m)
    have hval : |b m (g m)| = ‖f m‖⁻¹ * |b m (f m)| := by
      simp only [g, map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm]
    have hge : |b m (f m)| ≤ ‖f m‖⁻¹ * |b m (f m)| := by
      have h1 : 1 ≤ ‖f m‖⁻¹ := (one_le_inv₀ (hfn m)).2 (hfle m)
      nlinarith [abs_nonneg (b m (f m))]
    linarith [hb m]

end CK

end GM
