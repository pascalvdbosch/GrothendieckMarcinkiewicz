import GrothendieckMarcinkiewicz.Banach.EberleinSmulian
import GrothendieckMarcinkiewicz.Banach.Theorem127

/-!
# Adjoints, Lemma 1.20 and Gantmacher's theorem (Theorem 1.19)

* **Definition 1.18**: the adjoint `adj T : F' → E'`, `adj T g = g ∘ T`.
* **Lemma 1.20**: an operator `F' → E'` is weak*-to-weak* continuous iff it is an adjoint
  (`thesis_lemma_1_20`). The key step: a weak* continuous linear functional on `F'` is the
  evaluation at a point of `F` (`exists_eq_eval_of_continuous`; it vanishes on the common kernel
  of finitely many evaluations, so it is a combination of them).
* **Theorem 1.19 (Gantmacher)**: `T` is weakly compact iff `adj T` is weakly compact iff `adj T` is
  weak*-to-weak continuous (`thesis_theorem_1_19`). Weakly compact operators are those mapping the
  unit ball to a relatively weakly compact set (`IsWeaklyCompactOperator`); by Eberlein–Šmulian
  this agrees with the sequential notion `WeaklyCompactOp` (`isWeaklyCompactOperator_iff`).
  - `T` weakly compact ⇒ `T''` maps `E''` into `F` (Goldstine and weak* continuity of `T''`),
    so `adj T` is weak*-to-weak continuous;
  - then `adj T` maps the weak* compact dual ball (Alaoglu) to a weakly compact set;
  - `adj T` weakly compact ⇒ `T''` weakly compact; a weakly convergent subsequence of
    `T''(j xₙ) = j (T xₙ)` has its limit in the weakly closed subspace `j(F)` (Mazur), so `T xₙ`
    has a weakly convergent subsequence and `T` is weakly compact by Eberlein–Šmulian.
-/

open Filter Topology Set

namespace GM

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Thesis, Definition 1.18.** The adjoint of an operator. -/
noncomputable def adj (T : E →L[ℝ] F) : StrongDual ℝ F →L[ℝ] StrongDual ℝ E :=
  (ContinuousLinearMap.compL ℝ E F ℝ).flip T

@[simp] theorem adj_apply (T : E →L[ℝ] F) (g : StrongDual ℝ F) (x : E) : adj T g x = g (T x) :=
  rfl

/-- The second adjoint extends `T`. -/
theorem adj_adj_inclusion (T : E →L[ℝ] F) (x : E) :
    adj (adj T) (NormedSpace.inclusionInDoubleDual ℝ E x) =
      NormedSpace.inclusionInDoubleDual ℝ F (T x) := rfl

/-- Weak*-to-weak* continuity of an operator between duals. -/
def WeakStarContinuous (S : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) : Prop :=
  Continuous fun g : WeakDual ℝ F => StrongDual.toWeakDual (S (WeakDual.toStrongDual g))

/-- Weak*-to-weak continuity of an operator between duals. -/
def WeakStarWeakContinuous (S : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) : Prop :=
  Continuous fun g : WeakDual ℝ F => toWeakSpace ℝ (StrongDual ℝ E) (S (WeakDual.toStrongDual g))

/-- Adjoints are weak*-to-weak* continuous (thesis, after Definition 1.18). -/
theorem weakStarContinuous_adj (T : E →L[ℝ] F) : WeakStarContinuous (adj T) :=
  WeakDual.continuous_of_continuous_eval fun x => WeakDual.eval_continuous (T x)

theorem isEmbedding_weakDual_coe' :
    IsEmbedding (fun (g : WeakDual ℝ F) (y : F) => g y) :=
  WeakBilin.isEmbedding (B := topDualPairing ℝ F) ContinuousLinearMap.coe_injective

/-- A weak* continuous linear functional on `F'` is an evaluation. -/
theorem exists_eq_eval_of_continuous (ψ : StrongDual ℝ F →ₗ[ℝ] ℝ)
    (hψ : Continuous fun g : WeakDual ℝ F => ψ (WeakDual.toStrongDual g)) :
    ∃ y : F, ∀ g, ψ g = g y := by
  classical
  have hU : (fun g : WeakDual ℝ F => ψ (WeakDual.toStrongDual g)) ⁻¹' Metric.ball 0 1 ∈
      𝓝 (0 : WeakDual ℝ F) := by
    apply hψ.continuousAt.preimage_mem_nhds
    simpa using Metric.ball_mem_nhds (0 : ℝ) one_pos
  rw [isEmbedding_weakDual_coe'.isInducing.nhds_eq_comap, Filter.mem_comap] at hU
  obtain ⟨t, ht, htU⟩ := hU
  rw [nhds_pi, Filter.mem_pi] at ht
  obtain ⟨I, hI, W, hW, hWt⟩ := ht
  -- `ψ` vanishes on the common kernel of the evaluations at `I`
  have hker : ∀ g : StrongDual ℝ F, (∀ y ∈ I, g y = 0) → ψ g = 0 := by
    intro g hg
    have hsmall : ∀ c : ℝ, |c * ψ g| < 1 := by
      intro c
      have hmem : StrongDual.toWeakDual (c • g) ∈
          (fun g : WeakDual ℝ F => ψ (WeakDual.toStrongDual g)) ⁻¹' Metric.ball 0 1 := by
        refine htU (hWt fun y hy => ?_)
        show (c • g) y ∈ W y
        rw [smul_apply, hg y hy, smul_zero]
        exact mem_of_mem_nhds (hW y)
      simp only [mem_preimage, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
      have : WeakDual.toStrongDual (StrongDual.toWeakDual (c • g)) = c • g := rfl
      rwa [this, map_smul, smul_eq_mul] at hmem
    by_contra h
    have := hsmall (2 / ψ g)
    rw [div_mul_cancel₀ _ h] at this
    norm_num at this
  have : Finite I := hI.to_subtype
  letI : Fintype I := Fintype.ofFinite I
  set L : I → StrongDual ℝ F →ₗ[ℝ] ℝ := fun y => (ContinuousLinearMap.apply ℝ ℝ (y : F)).toLinearMap
  have hle : ⨅ i, LinearMap.ker (L i) ≤ LinearMap.ker ψ := by
    intro g hg
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hg
    exact hker g fun y hy => hg ⟨y, hy⟩
  have hspan := mem_span_of_iInf_ker_le_ker hle
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hspan
  refine ⟨∑ i, c i • (i : F), fun g => ?_⟩
  rw [← hc, map_sum]
  simp [L, map_smul]

/-- **Thesis, Lemma 1.20.** An operator `F' → E'` is weak*-to-weak* continuous iff it is the
adjoint of an operator `E → F`. -/
theorem thesis_lemma_1_20 (S : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) :
    WeakStarContinuous S ↔ ∃ T : E →L[ℝ] F, S = adj T := by
  constructor
  · intro hS
    have h : ∀ x : E, ∃ y : F, ∀ g, S g x = g y := fun x =>
      exists_eq_eval_of_continuous ((ContinuousLinearMap.apply ℝ ℝ x).toLinearMap ∘ₗ S.toLinearMap)
        ((WeakDual.eval_continuous x).comp hS)
    choose T hT using h
    have huniq : ∀ y y' : F, (∀ g : StrongDual ℝ F, g y = g y') → y = y' := fun y y' h =>
      SeparatingDual.eq_iff_forall_dual_eq.2 h
    have hadd : ∀ x x', T (x + x') = T x + T x' := fun x x' => huniq _ _ fun g => by
      rw [map_add g, ← hT, ← hT, ← hT, map_add]
    have hsmul : ∀ (c : ℝ) x, T (c • x) = c • T x := fun c x => huniq _ _ fun g => by
      rw [map_smul g, ← hT, ← hT, map_smul]
    have hbound : ∀ x, ‖T x‖ ≤ ‖S‖ * ‖x‖ := by
      intro x
      rcases eq_or_ne (T x) 0 with h0 | h0
      · rw [h0, norm_zero]; positivity
      obtain ⟨g, hg1, hgx⟩ := exists_dual_vector ℝ (T x) (norm_ne_zero_iff.2 h0)
      calc ‖T x‖ = g (T x) := by rw [hgx]; rfl
        _ = S g x := (hT x g).symm
        _ ≤ ‖S g x‖ := Real.le_norm_self _
        _ ≤ ‖S g‖ * ‖x‖ := (S g).le_opNorm x
        _ ≤ ‖S‖ * ‖g‖ * ‖x‖ := by gcongr; exact S.le_opNorm g
        _ = ‖S‖ * ‖x‖ := by rw [hg1, mul_one]
    refine ⟨LinearMap.mkContinuous ⟨⟨T, hadd⟩, hsmul⟩ ‖S‖ hbound, ?_⟩
    ext g x
    exact hT x g
  · rintro ⟨T, rfl⟩
    exact weakStarContinuous_adj T

/-! ### Weakly compact operators -/

/-- **Weakly compact operators** (thesis, before Theorem 1.19): the image of the unit ball is
relatively weakly compact. -/
def IsWeaklyCompactOperator (T : E →L[ℝ] F) : Prop :=
  IsRelWeaklyCompact (T '' Metric.closedBall (0 : E) 1)

/-- By Eberlein–Šmulian, weak compactness of an operator is the sequential notion. -/
theorem isWeaklyCompactOperator_iff (T : E →L[ℝ] F) :
    IsWeaklyCompactOperator T ↔ WeaklyCompactOp T := by
  constructor
  · intro hT x ⟨C, hC⟩
    have hs := isRelWeaklySeqCompact_of_isRelWeaklyCompact hT
    set c := max C 1
    have hc : 0 < c := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hu : ∀ n, T (c⁻¹ • x n) ∈ T '' Metric.closedBall (0 : E) 1 := fun n =>
      ⟨_, by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hc.le,
          inv_mul_le_iff₀ hc, mul_one]
        exact (hC n).trans (le_max_left _ _), rfl⟩
    obtain ⟨φ, y, hφ, hy⟩ := hs _ hu
    refine ⟨φ, c • y, hφ, fun g => ?_⟩
    have := (hy g).const_mul c
    simp only [map_smul, smul_eq_mul] at this ⊢
    convert this using 2 with k
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  · intro hT
    refine isRelWeaklyCompact_of_isRelWeaklySeqCompact fun z hz => ?_
    choose u hu hTu using hz
    obtain ⟨φ, y, hφ, hy⟩ := hT u ⟨1, fun n => by simpa using hu n⟩
    exact ⟨φ, y, hφ, fun g => by simpa [hTu] using hy g⟩

/-- A weakly compact operator maps `E''` into `F` under its second adjoint. -/
theorem exists_adj_adj_eq_of_isWeaklyCompactOperator {T : E →L[ℝ] F}
    (hT : IsWeaklyCompactOperator T) (Φ : StrongDual ℝ (StrongDual ℝ E)) :
    ∃ y : F, ∀ g : StrongDual ℝ F, Φ (adj T g) = g y := by
  -- first for `‖Φ‖ ≤ 1`
  have hball : ∀ Φ : StrongDual ℝ (StrongDual ℝ E), ‖Φ‖ ≤ 1 →
      ∃ y : F, ∀ g : StrongDual ℝ F, Φ (adj T g) = g y := by
    intro Φ hΦ
    set M : WeakDual ℝ (StrongDual ℝ E) → WeakDual ℝ (StrongDual ℝ F) := fun Θ =>
      StrongDual.toWeakDual (adj (adj T) (WeakDual.toStrongDual Θ))
    have hM : Continuous M := weakStarContinuous_adj (adj T)
    set K := closure (toWeakSpace ℝ F '' (T '' Metric.closedBall (0 : E) 1))
    have hK : IsCompact (evalWeak F '' K) := hT.image continuous_evalWeak
    have himg : M '' (StrongDual.toWeakDual ∘ NormedSpace.inclusionInDoubleDual ℝ E ''
        Metric.closedBall (0 : E) 1) ⊆ evalWeak F '' K := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨toWeakSpace ℝ F (T x), subset_closure ⟨T x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    have hmem : M (StrongDual.toWeakDual Φ) ∈ evalWeak F '' K :=
      closure_minimal himg hK.isClosed
        (image_closure_subset_closure_image hM (mem_image_of_mem M (thesis_theorem_1_22 hΦ)))
    obtain ⟨z, -, hz⟩ := hmem
    refine ⟨(toWeakSpace ℝ F).symm z, fun g => ?_⟩
    have := congrArg (fun Θ : WeakDual ℝ (StrongDual ℝ F) => Θ g) hz
    exact this.symm
  rcases eq_or_ne Φ 0 with rfl | hΦ
  · exact ⟨0, fun g => by simp⟩
  have hn : 0 < ‖Φ‖ := lt_of_le_of_ne (ContinuousLinearMap.opNorm_nonneg Φ)
    (fun h => hΦ ((ContinuousLinearMap.opNorm_zero_iff Φ).1 h.symm))
  obtain ⟨y, hy⟩ := hball (‖Φ‖⁻¹ • Φ) (by
    calc ‖‖Φ‖⁻¹ • Φ‖ ≤ ‖‖Φ‖⁻¹‖ * ‖Φ‖ := ContinuousLinearMap.opNorm_smul_le _ _
      _ = 1 := by
        rw [norm_inv, Real.norm_of_nonneg (ContinuousLinearMap.opNorm_nonneg Φ),
          inv_mul_cancel₀ hn.ne'])
  refine ⟨‖Φ‖ • y, fun g => ?_⟩
  have := hy g
  rw [smul_apply, smul_eq_mul] at this
  rw [map_smul, smul_eq_mul, ← this, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]

/-- **Theorem 1.19, (i) ⇒ (iii).** The adjoint of a weakly compact operator is weak*-to-weak
continuous. -/
theorem weakStarWeakContinuous_adj {T : E →L[ℝ] F} (hT : IsWeaklyCompactOperator T) :
    WeakStarWeakContinuous (adj T) := by
  refine WeakBilin.continuous_of_continuous_eval (B := (topDualPairing ℝ (StrongDual ℝ E)).flip)
    fun Φ => ?_
  obtain ⟨y, hy⟩ := exists_adj_adj_eq_of_isWeaklyCompactOperator hT Φ
  show Continuous fun g : WeakDual ℝ F => Φ (adj T (WeakDual.toStrongDual g))
  have : (fun g : WeakDual ℝ F => Φ (adj T (WeakDual.toStrongDual g))) = fun g => g y :=
    funext fun g => hy _
  rw [this]
  exact WeakDual.eval_continuous y

/-- **Theorem 1.19, (iii) ⇒ (ii).** A weak*-to-weak continuous operator between duals maps the
dual unit ball (weak* compact by Alaoglu) to a weakly compact set. -/
theorem isWeaklyCompactOperator_of_weakStarWeakContinuous {S : StrongDual ℝ F →L[ℝ] StrongDual ℝ E}
    (hS : WeakStarWeakContinuous S) : IsWeaklyCompactOperator S := by
  have hK := (WeakDual.isCompact_closedBall (𝕜 := ℝ) (0 : StrongDual ℝ F) 1).image hS
  have heq : toWeakSpace ℝ (StrongDual ℝ E) '' (S '' Metric.closedBall (0 : StrongDual ℝ F) 1) =
      (fun g : WeakDual ℝ F => toWeakSpace ℝ (StrongDual ℝ E) (S (WeakDual.toStrongDual g))) ''
        (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ F) 1) := by
    ext z
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; exact ⟨StrongDual.toWeakDual g, hg, rfl⟩
    · rintro ⟨g, hg, rfl⟩; exact ⟨_, ⟨WeakDual.toStrongDual g, hg, rfl⟩, rfl⟩
  unfold IsWeaklyCompactOperator IsRelWeaklyCompact
  rw [heq, hK.isClosed.closure_eq]
  exact hK

/-- **Theorem 1.19, (ii) ⇒ (i).** If the adjoint is weakly compact, so is the operator. -/
theorem isWeaklyCompactOperator_of_adj [CompleteSpace F] {T : E →L[ℝ] F}
    (hT : IsWeaklyCompactOperator (adj T)) : IsWeaklyCompactOperator T := by
  have hTT : IsWeaklyCompactOperator (adj (adj T)) :=
    isWeaklyCompactOperator_of_weakStarWeakContinuous (weakStarWeakContinuous_adj hT)
  have hs := isRelWeaklySeqCompact_of_isRelWeaklyCompact hTT
  refine isRelWeaklyCompact_of_isRelWeaklySeqCompact fun z hz => ?_
  choose u hu hTu using hz
  set jE := NormedSpace.inclusionInDoubleDual ℝ E
  set jF := NormedSpace.inclusionInDoubleDual ℝ F
  have hmem : ∀ n, adj (adj T) (jE (u n)) ∈
      adj (adj T) '' Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) 1 := fun n =>
    ⟨jE (u n), by
      rw [mem_closedBall_zero_iff]
      show ‖jE (u n)‖ ≤ 1
      rw [norm_inclusionInDoubleDual]; exact mem_closedBall_zero_iff.1 (hu n), rfl⟩
  obtain ⟨φ, Θ, hφ, hΘ⟩ := hs _ hmem
  -- the limit lies in `j(F)`, which is weakly closed (Mazur)
  have hrange : Θ ∈ range jF := by
    have hw := tendsto_toWeakSpace_iff' (u := fun k => adj (adj T) (jE (u (φ k)))) hΘ
    have hcl : toWeakSpace ℝ _ Θ ∈ closure (toWeakSpace ℝ _ '' range jF) :=
      mem_closure_of_tendsto hw (Eventually.of_forall fun k =>
        ⟨jF (T (u (φ k))), ⟨_, rfl⟩, rfl⟩)
    have hconv : Convex ℝ (range jF) := by
      have : range jF = (LinearMap.range jF.toLinearMap : Set _) := by ext; simp
      rw [this]; exact (LinearMap.range jF.toLinearMap).convex
    rw [← hconv.toWeakSpace_closure ℝ, isClosed_range_inclusionInDoubleDual.closure_eq] at hcl
    obtain ⟨Θ', hΘ', h⟩ := hcl
    rwa [(toWeakSpace ℝ _).injective h] at hΘ'
  obtain ⟨y, rfl⟩ := hrange
  refine ⟨φ, y, hφ, fun g => ?_⟩
  have := hΘ (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ F) g)
  simp only [← hTu]
  exact this


/-- **Thesis, Theorem 1.19 (Gantmacher).** An operator between Banach spaces is weakly compact iff
its adjoint is weakly compact iff its adjoint is weak*-to-weak continuous. -/
theorem thesis_theorem_1_19 [CompleteSpace F] (T : E →L[ℝ] F) :
    List.TFAE [IsWeaklyCompactOperator T, IsWeaklyCompactOperator (adj T),
      WeakStarWeakContinuous (adj T)] := by
  tfae_have 1 → 3 := weakStarWeakContinuous_adj
  tfae_have 3 → 2 := isWeaklyCompactOperator_of_weakStarWeakContinuous
  tfae_have 2 → 1 := isWeaklyCompactOperator_of_adj
  tfae_finish

end GM
