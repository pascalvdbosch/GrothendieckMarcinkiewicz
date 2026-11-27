import Mathlib

/-!
# Grothendieck spaces

Thesis, chapter 1. All spaces are real normed spaces.

* `IsGrothendieck E` (Definition 1.24): weak* null sequences in the dual are weakly null.
* `isGrothendieck_iff_convergent` (Lemma 1.25): equivalently, weak* convergent sequences in
  the dual are weakly convergent to the same limit.
* `IsReflexive.isGrothendieck`: reflexive spaces are Grothendieck.
* `IsGrothendieck.weaklySeqComplete_dual` (Lemma 1.26): the dual of a Grothendieck Banach
  space is weakly sequentially complete.
* `IsGrothendieck.of_surjective` (Lemma 1.28): the property passes to images under surjective
  bounded operators between Banach spaces.
* Corollary 1.29: complemented subspaces, quotients, isomorphic copies.
-/

open Filter Topology

namespace GM

section Defs

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Thesis, Definition 1.24.** A Banach space is *Grothendieck* if every weak* null sequence
in its dual is weakly null. -/
def IsGrothendieck : Prop :=
  ∀ f : ℕ → StrongDual ℝ E, (∀ x, Tendsto (fun n => f n x) atTop (𝓝 0)) →
    ∀ φ : StrongDual ℝ (StrongDual ℝ E), Tendsto (fun n => φ (f n)) atTop (𝓝 0)

/-- **Thesis, Definition 1.21.** Reflexivity: the canonical map into the bidual is onto. -/
def IsReflexive : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)

/-- Weak sequential completeness: weakly Cauchy sequences are weakly convergent. -/
def WeaklySeqComplete : Prop :=
  ∀ g : ℕ → E, (∀ φ : StrongDual ℝ E, CauchySeq fun n => φ (g n)) →
    ∃ x, ∀ φ : StrongDual ℝ E, Tendsto (fun n => φ (g n)) atTop (𝓝 (φ x))

end Defs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Thesis, Lemma 1.25.** A space is Grothendieck iff every weak* convergent sequence in the
dual converges weakly to its weak* limit. -/
theorem isGrothendieck_iff_convergent :
    IsGrothendieck E ↔ ∀ (f : ℕ → StrongDual ℝ E) (f₀ : StrongDual ℝ E),
      (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x))) →
      ∀ φ : StrongDual ℝ (StrongDual ℝ E), Tendsto (fun n => φ (f n)) atTop (𝓝 (φ f₀)) := by
  constructor
  · intro hG f f₀ hf φ
    have h := hG (fun n => f n - f₀) (fun x => by
      simpa using (hf x).sub_const (f₀ x)) φ
    simpa using h.add_const (φ f₀)
  · intro h f hf φ
    simpa using h f 0 (by simpa using hf) φ

/-- Reflexive spaces are Grothendieck (thesis, after Definition 1.24). -/
theorem IsReflexive.isGrothendieck (hE : IsReflexive E) : IsGrothendieck E := by
  intro f hf φ
  obtain ⟨x, rfl⟩ := hE φ
  simpa using hf x

/-- **Thesis, Lemma 1.26.** The dual of a Grothendieck Banach space is weakly sequentially
complete. The weak* limit exists by the uniform boundedness principle; the Grothendieck
property upgrades weak* convergence to weak convergence. -/
theorem IsGrothendieck.weaklySeqComplete_dual [CompleteSpace E] (hE : IsGrothendieck E) :
    WeaklySeqComplete (StrongDual ℝ E) := by
  intro g hg
  -- pointwise limits exist
  have hpt : ∀ x : E, ∃ l, Tendsto (fun n => g n x) atTop (𝓝 l) := fun x =>
    cauchySeq_tendsto_of_complete (by
      simpa using hg (NormedSpace.inclusionInDoubleDual ℝ E x))
  choose L hL using hpt
  have hT : Tendsto (fun n x => g n x) atTop (𝓝 L) := tendsto_pi_nhds.2 hL
  let g₀ : StrongDual ℝ E := continuousLinearMapOfTendsto g hT
  refine ⟨g₀, ?_⟩
  exact (isGrothendieck_iff_convergent.1 hE) g g₀ (fun x => hL x)

/-- The norm of `g` is controlled by the norm of `g ∘ T` for a surjective `T` between Banach
spaces (open mapping theorem). -/
theorem norm_le_norm_comp_of_surjective [CompleteSpace E] [CompleteSpace F] (T : E →L[ℝ] F)
    (hT : Function.Surjective T) : ∃ C > 0, ∀ g : StrongDual ℝ F, ‖g‖ ≤ C * ‖g.comp T‖ := by
  obtain ⟨C, hC, hpre⟩ := T.exists_preimage_norm_le hT
  refine ⟨C, hC, fun g => g.opNorm_le_bound (by positivity) fun y => ?_⟩
  obtain ⟨x, rfl, hx⟩ := hpre y
  calc ‖g (T x)‖ = ‖(g.comp T) x‖ := rfl
    _ ≤ ‖g.comp T‖ * ‖x‖ := (g.comp T).le_opNorm x
    _ ≤ ‖g.comp T‖ * (C * ‖T x‖) := by gcongr
    _ = C * ‖g.comp T‖ * ‖T x‖ := by ring

/-- Every functional on `F'` factors through the adjoint of a surjection `T : E → F` of Banach
spaces: it is the restriction of a functional on `E'` (Hahn–Banach). -/
theorem exists_bidual_lift [CompleteSpace E] [CompleteSpace F] (T : E →L[ℝ] F)
    (hT : Function.Surjective T) (φ : StrongDual ℝ (StrongDual ℝ F)) :
    ∃ Ψ : StrongDual ℝ (StrongDual ℝ E), ∀ g : StrongDual ℝ F, Ψ (g.comp T) = φ g := by
  obtain ⟨C, hC, hnorm⟩ := norm_le_norm_comp_of_surjective T hT
  -- the adjoint `g ↦ g ∘ T` as a linear map
  let A : StrongDual ℝ F →ₗ[ℝ] StrongDual ℝ E :=
    { toFun := fun g => g.comp T
      map_add' := fun g h => by ext; simp
      map_smul' := fun c g => by ext; simp }
  have hA : Function.Injective A := by
    intro g h hgh
    have : ‖g - h‖ ≤ C * ‖(g - h).comp T‖ := hnorm (g - h)
    have hz : (g - h).comp T = 0 := by
      ext x; have := congrArg (fun k : StrongDual ℝ E => k x) hgh; simp_all [A]
    rw [hz, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  let e := LinearEquiv.ofInjective A hA
  let ψ₀ : (LinearMap.range A) →ₗ[ℝ] ℝ := φ.toLinearMap.comp e.symm.toLinearMap
  have hbound : ∀ h : LinearMap.range A, ‖ψ₀ h‖ ≤ (‖φ‖ * C) * ‖h‖ := by
    intro h
    have hh : A (e.symm h) = h := by
      have := e.apply_symm_apply h
      exact congrArg Subtype.val this
    calc ‖ψ₀ h‖ = ‖φ (e.symm h)‖ := rfl
      _ ≤ ‖φ‖ * ‖e.symm h‖ := φ.le_opNorm _
      _ ≤ ‖φ‖ * (C * ‖A (e.symm h)‖) := by gcongr; exact hnorm _
      _ = (‖φ‖ * C) * ‖h‖ := by rw [hh]; simp [mul_assoc]
  let ψ₁ : StrongDual ℝ (LinearMap.range A) :=
    ⟨ψ₀, AddMonoidHomClass.continuous_of_bound ψ₀ _ hbound⟩
  obtain ⟨Ψ, hΨ, -⟩ := exists_extension_norm_eq (LinearMap.range A) ψ₁
  refine ⟨Ψ, fun g => ?_⟩
  have := hΨ ⟨A g, LinearMap.mem_range_self A g⟩
  rw [show (g.comp T) = A g from rfl, this]
  show φ (e.symm ⟨A g, _⟩) = φ g
  congr 1
  apply e.injective
  rw [e.apply_symm_apply]
  rfl

/-- **Thesis, Lemma 1.28.** If `E` is Grothendieck and `T : E → F` is a surjective bounded
operator onto a Banach space, then `F` is Grothendieck. The thesis argues via Theorem 1.27
(operators into `c₀`); here the proof is direct, through `exists_bidual_lift`. -/
theorem IsGrothendieck.of_surjective [CompleteSpace E] [CompleteSpace F] (hE : IsGrothendieck E)
    (T : E →L[ℝ] F) (hT : Function.Surjective T) : IsGrothendieck F := by
  intro f hf φ
  obtain ⟨Ψ, hΨ⟩ := exists_bidual_lift T hT φ
  have := hE (fun n => (f n).comp T) (fun x => hf (T x)) Ψ
  simpa [hΨ] using this

/-- The Grothendieck property is invariant under isomorphism. -/
theorem IsGrothendieck.of_equiv [CompleteSpace E] [CompleteSpace F] (hE : IsGrothendieck E)
    (e : E ≃L[ℝ] F) : IsGrothendieck F :=
  hE.of_surjective e.toContinuousLinearMap e.surjective

/-- **Thesis, Corollary 1.29 (complemented subspaces).** A closed subspace that is the range
of a bounded projection of a Grothendieck space is Grothendieck. More generally: any Banach
space that is a retract of a Grothendieck space. -/
theorem IsGrothendieck.of_retract [CompleteSpace E] [CompleteSpace F] (hE : IsGrothendieck E)
    (P : E →L[ℝ] F) (J : F →L[ℝ] E) (hPJ : ∀ y, P (J y) = y) : IsGrothendieck F :=
  hE.of_surjective P fun y => ⟨J y, hPJ y⟩

/-- **Thesis, Corollary 1.29 (quotients).** Quotients of Grothendieck spaces by closed
subspaces are Grothendieck. -/
theorem IsGrothendieck.quotient [CompleteSpace E] (hE : IsGrothendieck E)
    (S : Submodule ℝ E) [IsClosed (S : Set E)] : IsGrothendieck (E ⧸ S) :=
  hE.of_surjective S.mkQL (Submodule.Quotient.mk_surjective S)

/-- Finite products: if `E` and `F` are Grothendieck, so is `E × F`. -/
theorem IsGrothendieck.prod (hE : IsGrothendieck E) (hF : IsGrothendieck F) :
    IsGrothendieck (E × F) := by
  intro f hf φ
  -- split functionals on `E × F` into their two components
  let iE : StrongDual ℝ (E × F) →L[ℝ] StrongDual ℝ E :=
    (ContinuousLinearMap.inl ℝ E F).precomp ℝ
  let iF : StrongDual ℝ (E × F) →L[ℝ] StrongDual ℝ F :=
    (ContinuousLinearMap.inr ℝ E F).precomp ℝ
  let jE : StrongDual ℝ E →L[ℝ] StrongDual ℝ (E × F) :=
    (ContinuousLinearMap.fst ℝ E F).precomp ℝ
  let jF : StrongDual ℝ F →L[ℝ] StrongDual ℝ (E × F) :=
    (ContinuousLinearMap.snd ℝ E F).precomp ℝ
  have hsplit : ∀ g : StrongDual ℝ (E × F), g = jE (iE g) + jF (iF g) := by
    intro g; ext x
    · simp only [iE, jE, iF, jF, add_apply, ContinuousLinearMap.precomp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
      rw [← map_add]; simp
    · simp only [iE, jE, iF, jF, add_apply, ContinuousLinearMap.precomp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
      rw [← map_add]; simp
  have h1 := hE (fun n => iE (f n)) (fun x => by simpa [iE] using hf (x, 0)) (φ.comp jE)
  have h2 := hF (fun n => iF (f n)) (fun y => by simpa [iF] using hf (0, y)) (φ.comp jF)
  have := h1.add h2
  simp only [ContinuousLinearMap.comp_apply, add_zero] at this
  refine this.congr fun n => ?_
  conv_rhs => rw [hsplit (f n)]
  simp

end GM
