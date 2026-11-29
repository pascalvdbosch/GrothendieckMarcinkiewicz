import GrothendieckMarcinkiewicz.Banach.Ch1Thesis
import GrothendieckMarcinkiewicz.Lattice.CKMeasures
import GrothendieckMarcinkiewicz.Lattice.DunfordPettis
import GrothendieckMarcinkiewicz.Lattice.DualLattice

/-!
# Weak compactness in `C(K)'`: the converse of Dunford–Pettis

Tools for Grothendieck's weak compactness criterion (thesis Theorem 2.24).

* `isReflexive_of_inner`: Hilbert spaces are reflexive (Riesz representation); balls of reflexive
  spaces are relatively weakly compact (`isRelWeaklyCompact_closedBall`).
* `isRelWeaklyCompact_orderInterval`: for a positive `μ ∈ C(K)'`, the order interval
  `{ν : |ν(f)| ≤ μ(|f|)}` is relatively weakly compact. With `m` the Riesz measure of `μ` and
  `i : C(K) → L²(m)`, Cauchy–Schwarz gives `μ(|f|) ≤ ‖i 1‖ ‖i f‖`, so each such `ν` factors through
  `i` (Hahn–Banach on the range of `i`): the interval lies in `i'(‖i 1‖ · ball)`, and `i'` is weakly
  compact by Gantmacher's theorem since `i` maps into a reflexive space.
* `isRelWeaklyCompact_of_forall_approx` (**Grothendieck's lemma**): a set that lies within `ε` of a
  relatively weakly compact set for every `ε > 0` is relatively weakly compact (the weak* closure of
  its image in the bidual stays within `ε` of `E`, and `E` is closed in `E''`).
* `isRelWeaklyCompact_of_isAlmostOrderBounded`: the converse of the Dunford–Pettis theorem
  (Theorem 2.26) in `C(K)'`: almost order bounded sets are relatively weakly compact.
-/

open Filter Topology Set MeasureTheory Pointwise

namespace GM

/-! ### Reflexive and Hilbert spaces -/

section Reflexive

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem isRelWeaklyCompact_closedBall (hV : IsReflexive V) {r : ℝ} (hr : 0 ≤ r) :
    IsRelWeaklyCompact (Metric.closedBall (0 : V) r) := by
  have h1 : IsRelWeaklyCompact (Metric.closedBall (0 : V) 1) := by
    unfold IsRelWeaklyCompact
    have hK := isCompact_ball_of_isReflexive hV
    rw [hK.isClosed.closure_eq]; exact hK
  refine (h1.smul r).mono fun x hx => ?_
  rw [mem_closedBall_zero_iff] at hx
  rcases eq_or_lt_of_le hr with h0 | hpos
  · subst h0
    have : x = 0 := norm_le_zero_iff.1 hx
    subst this
    exact ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩
  · refine ⟨r⁻¹ • x, ?_, by
      show r • (r⁻¹ • x) = x; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]⟩
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr,
      inv_mul_le_iff₀ hpos, mul_one]
    exact hx

end Reflexive

/-- Hilbert spaces are reflexive. -/
theorem isReflexive_of_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : IsReflexive H := by
  intro Φ
  set T := InnerProductSpace.toDual ℝ H
  let g : StrongDual ℝ H := LinearMap.mkContinuous
    { toFun := fun y => Φ (T y)
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp } ‖Φ‖ fun y => by
        calc ‖Φ (T y)‖ ≤ ‖Φ‖ * ‖T y‖ := Φ.le_opNorm _
          _ = ‖Φ‖ * ‖y‖ := by rw [LinearIsometryEquiv.norm_map]
  refine ⟨T.symm g, ?_⟩
  ext f
  obtain ⟨y, rfl⟩ := T.surjective f
  show T y (T.symm g) = Φ (T y)
  rw [InnerProductSpace.toDual_apply_apply, real_inner_comm,
    ← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-! ### Grothendieck's lemma -/

section GLemma

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **Grothendieck's lemma.** A set within `ε` of a relatively weakly compact set, for every
`ε > 0`, is relatively weakly compact. -/
theorem isRelWeaklyCompact_of_forall_approx {A : Set V}
    (h : ∀ ε > 0, ∃ K : Set V, IsRelWeaklyCompact K ∧ ∀ a ∈ A, ∃ k ∈ K, ‖a - k‖ ≤ ε) :
    IsRelWeaklyCompact A := by
  set j := NormedSpace.inclusionInDoubleDual ℝ V
  obtain ⟨K₁, hK₁, hA₁⟩ := h 1 one_pos
  obtain ⟨R, hR⟩ :=
    bounded_of_isRelWeaklySeqCompact (isRelWeaklySeqCompact_of_isRelWeaklyCompact hK₁)
  have hbd : ∀ a ∈ A, ‖a‖ ≤ R + 1 := fun a ha => by
    obtain ⟨k, hk, hak⟩ := hA₁ a ha
    calc ‖a‖ = ‖k + (a - k)‖ := by rw [add_sub_cancel]
      _ ≤ ‖k‖ + ‖a - k‖ := norm_add_le _ _
      _ ≤ R + 1 := add_le_add (hR k hk) hak
  set C := closure (StrongDual.toWeakDual ∘ j '' A)
  have hball := WeakDual.isCompact_closedBall (𝕜 := ℝ) (0 : StrongDual ℝ (StrongDual ℝ V)) (R + 1)
  have hCcomp : IsCompact C := by
    refine hball.of_isClosed_subset isClosed_closure (closure_minimal ?_ hball.isClosed)
    rintro _ ⟨x, hx, rfl⟩
    simp only [mem_preimage, Function.comp_apply, Metric.mem_closedBall, dist_zero_right]
    show ‖j x‖ ≤ R + 1
    rw [norm_inclusionInDoubleDual]; exact hbd x hx
  have hCrange : C ⊆ range (evalWeak V) := by
    intro Ψ hΨ
    have hdist : ∀ ε > 0, ∃ y : V, ‖WeakDual.toStrongDual Ψ - j y‖ ≤ ε := by
      intro ε hε
      obtain ⟨K, hK, hAK⟩ := h ε hε
      set L := evalWeak V '' closure (toWeakSpace ℝ V '' K)
      have hL : IsCompact L := hK.image continuous_evalWeak
      have hB : IsCompact (WeakDual.toStrongDual ⁻¹'
          {Φ : StrongDual ℝ (StrongDual ℝ V) | ‖Φ‖ ≤ ε}) := by
        convert WeakDual.isCompact_closedBall (𝕜 := ℝ) (0 : StrongDual ℝ (StrongDual ℝ V)) ε
          using 1
        ext x
        simp only [mem_preimage, Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right]
      have hLB := hL.add hB
      have hsub : StrongDual.toWeakDual ∘ j '' A ⊆
          L + WeakDual.toStrongDual ⁻¹' {Φ : StrongDual ℝ (StrongDual ℝ V) | ‖Φ‖ ≤ ε} := by
        rintro _ ⟨a, ha, rfl⟩
        obtain ⟨k, hk, hak⟩ := hAK a ha
        refine ⟨evalWeak V (toWeakSpace ℝ V k), ⟨_, subset_closure ⟨k, hk, rfl⟩, rfl⟩,
          StrongDual.toWeakDual (j (a - k)), ?_, ?_⟩
        · show ‖j (a - k)‖ ≤ ε
          rw [norm_inclusionInDoubleDual]; exact hak
        · show StrongDual.toWeakDual (j k) + StrongDual.toWeakDual (j (a - k)) =
            StrongDual.toWeakDual (j a)
          rw [← map_add, ← map_add, add_sub_cancel]
      obtain ⟨_, ⟨z, -, rfl⟩, β, hβ, hsum⟩ := closure_minimal hsub hLB.isClosed hΨ
      refine ⟨(toWeakSpace ℝ V).symm z, ?_⟩
      have : WeakDual.toStrongDual Ψ - j ((toWeakSpace ℝ V).symm z) = WeakDual.toStrongDual β := by
        rw [← hsum, map_add]
        show j ((toWeakSpace ℝ V).symm z) + WeakDual.toStrongDual β -
          j ((toWeakSpace ℝ V).symm z) = _
        abel
      rw [this]
      exact hβ
    -- a Cauchy sequence in `V` whose image approaches `Ψ`
    choose y hy using fun n : ℕ => hdist (1 / (n + 1)) (by positivity)
    set Ψ' := WeakDual.toStrongDual Ψ
    have hyy : ∀ n m, ‖y n - y m‖ ≤ 1 / (n + 1) + 1 / (m + 1) := by
      intro n m
      rw [← norm_inclusionInDoubleDual]
      have : j (y n - y m) = (Ψ' - j (y m)) + -(Ψ' - j (y n)) := by rw [map_sub]; abel
      rw [this]
      calc ‖(Ψ' - j (y m)) + -(Ψ' - j (y n))‖ ≤ ‖Ψ' - j (y m)‖ + ‖-(Ψ' - j (y n))‖ :=
            ContinuousLinearMap.opNorm_add_le _ _
        _ = ‖Ψ' - j (y m)‖ + ‖Ψ' - j (y n)‖ := by rw [ContinuousLinearMap.opNorm_neg]
        _ ≤ 1 / (m + 1) + 1 / (n + 1) := add_le_add (hy m) (hy n)
        _ = _ := add_comm _ _
    have hcau : CauchySeq y := by
      refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm]
      have h1 := hyy n N
      have hNpos : (0 : ℝ) < N + 1 := by positivity
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / (N + 1) :=
        one_div_le_one_div_of_le hNpos (by exact_mod_cast Nat.add_le_add_right hn 1)
      have h3 : 2 / ((N : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hNpos]; rw [div_lt_iff₀ hε] at hN; nlinarith
      have h4 : 1 / ((N : ℝ) + 1) + 1 / (N + 1) = 2 / (N + 1) := by ring
      linarith
    obtain ⟨yL, hyL⟩ := cauchySeq_tendsto_of_complete hcau
    have hlim : ‖Ψ' - j yL‖ = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
        (ContinuousLinearMap.opNorm_nonneg _)
      obtain ⟨n, hn⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 hyL).eventually
        (gt_mem_nhds (half_pos hε))).and (eventually_gt_atTop ⌈2 / ε⌉₊) |>.exists
      have hsplit : Ψ' - j yL = (Ψ' - j (y n)) + j (y n - yL) := by rw [map_sub]; abel
      have h1 : 1 / ((n : ℝ) + 1) < ε / 2 := by
        have : 2 / ε < n := (Nat.le_ceil _).trans_lt (by exact_mod_cast hn.2)
        rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hε] at this; nlinarith
      calc ‖Ψ' - j yL‖ ≤ ‖Ψ' - j (y n)‖ + ‖j (y n - yL)‖ := by
            rw [hsplit]; exact ContinuousLinearMap.opNorm_add_le _ _
        _ ≤ 1 / (n + 1) + ‖y n - yL‖ := by rw [norm_inclusionInDoubleDual]; gcongr; exact hy n
        _ ≤ 0 + ε := by linarith [hn.1]
    have hyΨ : j yL = Ψ' := (sub_eq_zero.1 ((ContinuousLinearMap.opNorm_zero_iff _).1 hlim)).symm
    obtain ⟨y, hy⟩ : ∃ y, j y = Ψ' := ⟨yL, hyΨ⟩
    refine ⟨toWeakSpace ℝ V y, ?_⟩
    show StrongDual.toWeakDual (j ((toWeakSpace ℝ V).symm (toWeakSpace ℝ V y))) = Ψ
    rw [LinearEquiv.symm_apply_apply, hy]; rfl
  have hinj : Function.Injective (evalWeak V) := fun a b hab => by
    have h := congrArg WeakDual.toStrongDual hab
    simp only [evalWeak] at h
    exact (toWeakSpace ℝ V).symm.injective
      ((NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := V)).injective h)
  have hemb : IsEmbedding (evalWeak V) := ⟨isInducing_evalWeak, hinj⟩
  unfold IsRelWeaklyCompact
  rw [hemb.closure_eq_preimage_closure_image, image_image]
  exact (isInducing_evalWeak.isCompact_preimage_iff hCrange).2 hCcomp

end GLemma

/-! ### Order intervals in `C(K)'` -/

section CK

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X]

/-- Order intervals of `C(K)'` are relatively weakly compact. -/
theorem isRelWeaklyCompact_orderInterval (μ : StrongDual ℝ C(X, ℝ)) (hμ : IsPosFun μ) :
    IsRelWeaklyCompact {ν : StrongDual ℝ C(X, ℝ) | ∀ f, |ν f| ≤ μ |f|} := by
  obtain ⟨m, hmfin, -, hrep⟩ := exists_regular_rep μ hμ
  haveI := hmfin
  set i : C(X, ℝ) →L[ℝ] Lp ℝ 2 m := ContinuousMap.toLp (E := ℝ) 2 m ℝ
  have hinner : ∀ f g : C(X, ℝ), inner ℝ (i f) (i g) = μ (f * g) := by
    intro f g
    rw [hrep, ContinuousMap.inner_toLp]
    congr 1; funext x; simp [mul_comm]
  have hnormsq : ∀ f, ‖i f‖ ^ 2 = μ (f * f) := fun f => by
    rw [← real_inner_self_eq_norm_sq, hinner]
  have habs : ∀ f : C(X, ℝ), ‖i |f|‖ = ‖i f‖ := by
    intro f
    have h1 := hnormsq |f|
    have hff : |f| * |f| = f * f := by ext x; simp [abs_mul_abs_self]
    rw [hff, ← hnormsq f] at h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1
  set c := ‖i 1‖
  have hc : 0 ≤ c := norm_nonneg _
  have hCS : ∀ f, μ |f| ≤ c * ‖i f‖ := by
    intro f
    have := real_inner_le_norm (i 1) (i |f|)
    rwa [hinner, one_mul, habs] at this
  -- `i` and its adjoint are weakly compact
  have hi : IsWeaklyCompactOperator i := by
    refine (isRelWeaklyCompact_closedBall isReflexive_of_inner (norm_nonneg i)).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff] at hx ⊢
    calc ‖i x‖ ≤ ‖i‖ * ‖x‖ := i.le_opNorm x
      _ ≤ ‖i‖ * 1 := by gcongr
      _ = ‖i‖ := mul_one _
  have hadj : IsWeaklyCompactOperator (adj i) :=
    isWeaklyCompactOperator_of_weakStarWeakContinuous (weakStarWeakContinuous_adj hi)
  refine (hadj.smul c).mono fun ν hν => ?_
  have hb : ∀ f, |ν f| ≤ c * ‖i f‖ := fun f => (hν f).trans (hCS f)
  -- factor `ν` through `i`
  have hk : LinearMap.ker i.toLinearMap ≤ LinearMap.ker ν.toLinearMap := fun f hf => by
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf ⊢
    have := hb f
    rw [hf, norm_zero, mul_zero] at this
    exact abs_nonpos_iff.1 this
  set e := i.toLinearMap.quotKerEquivRange
  set ν₀ : LinearMap.range i.toLinearMap →ₗ[ℝ] ℝ :=
    ((LinearMap.ker i.toLinearMap).liftQ ν.toLinearMap hk).comp e.symm.toLinearMap
  have hν₀ : ∀ f (h : i f ∈ LinearMap.range i.toLinearMap), ν₀ ⟨i f, h⟩ = ν f := fun f h => by
    have he : e.symm ⟨i f, h⟩ = Submodule.Quotient.mk f := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [ν₀, LinearMap.comp_apply, LinearEquiv.coe_coe, he]
    rfl
  have hbound : ∀ z, ‖ν₀ z‖ ≤ c * ‖z‖ := by
    rintro ⟨z, hz⟩
    obtain ⟨f, rfl⟩ := LinearMap.mem_range.1 hz
    have h1 : ν₀ ⟨i.toLinearMap f, hz⟩ = ν f := hν₀ f hz
    rw [h1, Real.norm_eq_abs]
    exact hb f
  obtain ⟨g, hg, hgn⟩ :=
    exists_extension_norm_eq (LinearMap.range i.toLinearMap) (ν₀.mkContinuous c hbound)
  have hgc : ‖g‖ ≤ c := by rw [hgn]; exact LinearMap.mkContinuous_norm_le _ hc _
  have hνg : adj i g = ν := by
    ext f
    show g (i f) = ν f
    rw [show i f = ((⟨i f, LinearMap.mem_range_self _ f⟩ : LinearMap.range i.toLinearMap) :
      Lp ℝ 2 m) from rfl, hg]
    exact hν₀ f _
  rcases eq_or_lt_of_le hc with h0 | hpos
  · have hg0 : g = 0 := (ContinuousLinearMap.opNorm_zero_iff g).1
      (le_antisymm (hgc.trans h0.ge) (norm_nonneg _))
    refine ⟨0, ⟨0, Metric.mem_closedBall_self zero_le_one, map_zero _⟩, ?_⟩
    show c • (0 : StrongDual ℝ C(X, ℝ)) = ν
    rw [smul_zero, ← hνg, hg0, map_zero]
  · refine ⟨adj i (c⁻¹ • g), ⟨c⁻¹ • g, ?_, rfl⟩, ?_⟩
    · rw [mem_closedBall_zero_iff]
      calc ‖c⁻¹ • g‖ ≤ ‖c⁻¹‖ * ‖g‖ := ContinuousLinearMap.opNorm_smul_le _ _
        _ ≤ c⁻¹ * c := by
            rw [Real.norm_of_nonneg (inv_nonneg.2 hc)]; gcongr
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    · show c • adj i (c⁻¹ • g) = ν
      rw [map_smul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, hνg]

/-- A set of functionals approximated by order intervals is relatively weakly compact. -/
theorem isRelWeaklyCompact_of_orderInterval_approx {A : Set (StrongDual ℝ C(X, ℝ))}
    (h : ∀ ε > 0, ∃ μ, IsPosFun μ ∧ ∀ a ∈ A, ∃ b, (∀ f, |b f| ≤ μ |f|) ∧ ‖a - b‖ ≤ ε) :
    IsRelWeaklyCompact A :=
  isRelWeaklyCompact_of_forall_approx fun ε hε => by
    obtain ⟨μ, hμ, hA⟩ := h ε hε
    exact ⟨_, isRelWeaklyCompact_orderInterval μ hμ, fun a ha => hA a ha⟩

/-- **The converse of the Dunford–Pettis theorem in `C(K)'`**: almost order bounded sets of
functionals are relatively weakly compact. -/
theorem isRelWeaklyCompact_of_isAlmostOrderBounded {A : Set (LDual C(X, ℝ))}
    (hA : IsAlmostOrderBounded A) : IsRelWeaklyCompact (LDual.toDual '' A) := by
  refine isRelWeaklyCompact_of_orderInterval_approx fun ε hε => ?_
  obtain ⟨u, hu, hu'⟩ := hA ε hε
  refine ⟨LDual.toDual u, hu, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨b, c, rfl, hb, hc⟩ := hu' a ha
  refine ⟨LDual.toDual b, fun f => ?_, ?_⟩
  · calc |LDual.toDual b f| = |b f| := rfl
      _ ≤ |b| |f| := LDual.abs_apply_le b f
      _ ≤ u |f| := hb _ (abs_nonneg f)
  · show ‖(b + c) - b‖ ≤ ε
    rw [add_sub_cancel_left]; exact hc

end CK

end GM
