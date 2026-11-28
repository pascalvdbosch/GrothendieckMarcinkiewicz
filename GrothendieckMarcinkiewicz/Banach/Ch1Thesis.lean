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

end GM
