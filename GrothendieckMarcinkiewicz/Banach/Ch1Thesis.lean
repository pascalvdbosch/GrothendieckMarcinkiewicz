import GrothendieckMarcinkiewicz.Banach.Theorem127Thesis
import GrothendieckMarcinkiewicz.Banach.Lemma130

/-!
# Lemma 1.28, Corollary 1.29 and Lemma 1.30 along the thesis

The thesis proves these through Theorem 1.27 (operators into `c₀`):

* **Lemma 1.28** (`IsGrothendieck.of_surjective_via_theorem_1_27`): for `S : F → c₀`, the
  composition `S ∘ T` is weakly compact; by the open mapping theorem `S(ball F) ⊆ C · (S ∘ T)(ball E)`,
  so `S` is weakly compact.
* **Corollary 1.29** (complemented subspaces and quotients) from it.
* **Lemma 1.30** (`thesis_lemma_1_30_via_gantmacher`): the restriction of `T : E → c₀` to a closed
  Grothendieck subspace containing a bounded sequence is weakly compact.
* **Lemma 1.25, set form** (`thesis_lemma_1_25_sets`): Grothendieck iff relatively weak*
  sequentially compact subsets of the dual are relatively weakly compact (Eberlein–Šmulian and
  Lemma 1.10, `tendsto_weak_of_isRelWeaklyCompact`).

The earlier proofs (`IsGrothendieck.of_surjective`, direct via Hahn–Banach, and
`thesis_lemma_1_30`, via the elementary Theorem 1.27) are kept.
-/

open Filter Topology Set Pointwise

namespace GM

local notation "C₀" => ZeroAtInftyContinuousMap ℕ ℝ

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

theorem IsRelWeaklyCompact.mono {A B : Set E} (hB : IsRelWeaklyCompact B) (hAB : A ⊆ B) :
    IsRelWeaklyCompact A :=
  hB.of_isClosed_subset isClosed_closure (closure_mono (image_mono hAB))

theorem IsRelWeaklyCompact.smul {A : Set E} (hA : IsRelWeaklyCompact A) (c : ℝ) :
    IsRelWeaklyCompact (c • A) := by
  have hc : Continuous fun z : WeakSpace ℝ E => c • z := continuous_const_smul c
  have hK := hA.image hc
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨toWeakSpace ℝ E x, subset_closure ⟨x, hx, rfl⟩, by simp⟩

/-- **Thesis, Lemma 1.28**, with the thesis's proof through Theorem 1.27. -/
theorem IsGrothendieck.of_surjective_via_theorem_1_27 [CompleteSpace E] [CompleteSpace F]
    (hE : IsGrothendieck E) (T : E →L[ℝ] F) (hT : Function.Surjective T) : IsGrothendieck F := by
  have h127E := (thesis_theorem_1_27_via_gantmacher (E := E)).out 1 3
  have h127F := (thesis_theorem_1_27_via_gantmacher (E := F)).out 1 3
  refine h127F.2 fun S => ?_
  have hST : IsWeaklyCompactOperator (S.comp T) := h127E.1 hE (S.comp T)
  obtain ⟨C, hC, hpre⟩ := T.exists_preimage_norm_le hT
  refine (hST.smul C).mono ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, rfl, hx⟩ := hpre y
  rw [mem_closedBall_zero_iff] at hy
  refine ⟨S (T (C⁻¹ • x)), ⟨C⁻¹ • x, ?_, rfl⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hC.le,
      inv_mul_le_iff₀ hC, mul_one]
    exact hx.trans (by nlinarith)
  · show C • S (T (C⁻¹ • x)) = S (T x)
    rw [map_smul, map_smul, smul_smul, mul_inv_cancel₀ hC.ne', one_smul]

/-- **Thesis, Corollary 1.29 (complemented subspaces)**, via the thesis's Lemma 1.28. -/
theorem IsGrothendieck.of_retract_via_theorem_1_27 [CompleteSpace E] [CompleteSpace F]
    (hE : IsGrothendieck E) (P : E →L[ℝ] F) (i : F →L[ℝ] E) (hPi : ∀ y, P (i y) = y) :
    IsGrothendieck F :=
  hE.of_surjective_via_theorem_1_27 P fun y => ⟨i y, hPi y⟩

/-- **Thesis, Corollary 1.29 (quotients)**, via the thesis's Lemma 1.28. -/
theorem IsGrothendieck.quotient_via_theorem_1_27 [CompleteSpace E] (hE : IsGrothendieck E)
    (S : Submodule ℝ E) [IsClosed (S : Set E)] : IsGrothendieck (E ⧸ S) :=
  hE.of_surjective_via_theorem_1_27 S.mkQL (Submodule.mkQ_surjective S)

/-- **Thesis, Lemma 1.30**, with the thesis's proof through Theorem 1.27 (via Gantmacher). -/
theorem thesis_lemma_1_30_via_gantmacher [CompleteSpace E]
    (h : ∀ x : ℕ → E, ∃ F : Submodule ℝ E, IsClosed (F : Set E) ∧ IsGrothendieck F ∧
      ∀ n, x n ∈ F) : IsGrothendieck E := by
  refine ((thesis_theorem_1_27_via_gantmacher (E := E)).out 1 3).2 fun T => ?_
  refine (isWeaklyCompactOperator_iff T).2 fun x hx => ?_
  obtain ⟨F, hFc, hFG, hxF⟩ := h x
  have : CompleteSpace F := hFc.completeSpace_coe
  have h127 := (thesis_theorem_1_27_via_gantmacher (E := ↥F)).out 1 3
  have hTF : IsWeaklyCompactOperator (T.comp F.subtypeL) := h127.1 hFG (T.comp F.subtypeL)
  obtain ⟨C, hC⟩ := hx
  obtain ⟨φ, y, hφ, hy⟩ := (isWeaklyCompactOperator_iff _).1 hTF
    (fun n => ⟨x n, hxF n⟩) ⟨C, fun n => by simpa using hC n⟩
  exact ⟨φ, y, hφ, fun g => by simpa using hy g⟩

/-! ### Lemma 1.25, set form -/

/-- Relative weak* sequential compactness of a subset of the dual. -/
def IsRelWeakStarSeqCompact (C : Set (StrongDual ℝ E)) : Prop :=
  ∀ f : ℕ → StrongDual ℝ E, (∀ n, f n ∈ C) → ∃ (φ : ℕ → ℕ) (g : StrongDual ℝ E), StrictMono φ ∧
    ∀ x, Tendsto (fun k => f (φ k) x) atTop (𝓝 (g x))

/-- **Lemma 1.10 for the dual**: a weak* convergent sequence whose range is relatively weakly
compact converges weakly. -/
theorem tendsto_weak_of_isRelWeaklyCompact {f : ℕ → StrongDual ℝ E} {f₀ : StrongDual ℝ E}
    (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x))) (hK : IsRelWeaklyCompact (range f)) :
    ∀ Φ : StrongDual ℝ (StrongDual ℝ E), Tendsto (fun n => Φ (f n)) atTop (𝓝 (Φ f₀)) := by
  have hstar : Tendsto (fun n => StrongDual.toWeakDual (f n)) atTop
      (𝓝 (StrongDual.toWeakDual f₀)) :=
    tendsto_iff_forall_eval_tendsto_topDualPairing.2 fun x => hf x
  have huniq : ∀ b ∈ closure (toWeakSpace ℝ _ '' range f),
      MapClusterPt b atTop (fun n => toWeakSpace ℝ _ (f n)) → b = toWeakSpace ℝ _ f₀ := by
    intro b _ hb
    have hc := (thesis_lemma_1_14_weakStar_le_weak (E := E)).continuousAt.mapClusterPt hb
    have h0 := eq_of_mapClusterPt_of_tendsto hc hstar
    have := congrArg WeakDual.toStrongDual h0
    simp only [StrongDual.toStrongDual_toWeakDual] at this
    rw [← this]; rfl
  have hconv := hK.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n => subset_closure ⟨f n, ⟨n, rfl⟩, rfl⟩) huniq
  intro Φ
  have := ((continuous_weakSpace_eval Φ).tendsto _).comp hconv
  simpa [Function.comp_def] using this

/-- **Thesis, Lemma 1.25 (set form).** A Banach space is Grothendieck iff every relatively weak*
sequentially compact subset of the dual is relatively weakly (sequentially) compact. The proof is
the thesis's, through Eberlein–Šmulian and Lemma 1.10. -/
theorem thesis_lemma_1_25_sets :
    IsGrothendieck E ↔ ∀ C : Set (StrongDual ℝ E), IsRelWeakStarSeqCompact C →
      IsRelWeaklyCompact C := by
  constructor
  · intro hE C hC
    refine isRelWeaklyCompact_of_isRelWeaklySeqCompact fun f hf => ?_
    obtain ⟨φ, g, hφ, hg⟩ := hC f hf
    exact ⟨φ, g, hφ, (isGrothendieck_iff_convergent.1 hE) _ _ hg⟩
  · intro h
    refine isGrothendieck_iff_convergent.2 fun f f₀ hf => ?_
    refine tendsto_weak_of_isRelWeaklyCompact hf (h _ ?_)
    rintro u hu
    choose idx hidx using hu
    -- either some value of `f` is taken infinitely often (a constant subsequence), or the indices
    -- tend to infinity and the sequence converges weak* to `f₀`
    by_cases hc : ∃ m, ∃ᶠ n in atTop, idx n = m
    · obtain ⟨m, hm⟩ := hc
      obtain ⟨φ, hφ, hφm⟩ := Filter.extraction_of_frequently_atTop hm
      refine ⟨φ, f m, hφ, fun x => ?_⟩
      have : (fun k => u (φ k) x) = fun _ => f m x := funext fun k => by rw [← hidx, hφm]
      rw [this]; exact tendsto_const_nhds
    · simp only [not_exists, Filter.not_frequently] at hc
      have hge : ∀ M, ∀ᶠ n in atTop, M ≤ idx n := by
        intro M
        induction M with
        | zero => exact Eventually.of_forall fun n => Nat.zero_le _
        | succ M ih =>
          filter_upwards [ih, hc M] with n h1 h2
          omega
      have htend : Tendsto idx atTop atTop := tendsto_atTop.2 hge
      refine ⟨id, f₀, strictMono_id, fun x => ?_⟩
      have := (hf x).comp htend
      simpa [Function.comp_def, hidx] using this
  
end GM
