import Mathlib

/-!
# Measure-preserving isomorphisms modulo null sets

An `AEIso μ ν` (for measures on the same measurable space) is a pair of measurable maps that
push `μ` to `ν` and back and are mutually inverse almost everywhere. For restricted measures
`μ = vol|A`, `ν = vol|B` this is an isomorphism of the measure spaces `A` and `B` modulo null
sets, the notion used in thesis §4 (Definition 4.1, Lemma 4.2).

* `AEIso.symm`, `AEIso.refl`.
* `AEIso.measurePreserving`.
* `AEIso.glue`: countably many isomorphisms between the pieces of two disjoint families glue to
  an isomorphism of the unions.
-/

open MeasureTheory Set Filter

namespace GM

variable {α : Type*} [MeasurableSpace α]

/-- A measure-preserving isomorphism modulo null sets. -/
structure AEIso (μ ν : Measure α) where
  toFun : α → α
  invFun : α → α
  meas_to : Measurable toFun
  meas_inv : Measurable invFun
  map_to : Measure.map toFun μ = ν
  map_inv : Measure.map invFun ν = μ
  left_inv : ∀ᵐ x ∂μ, invFun (toFun x) = x
  right_inv : ∀ᵐ y ∂ν, toFun (invFun y) = y

namespace AEIso

variable {μ ν : Measure α}

/-- The inverse isomorphism. -/
def symm (e : AEIso μ ν) : AEIso ν μ :=
  ⟨e.invFun, e.toFun, e.meas_inv, e.meas_to, e.map_inv, e.map_to, e.right_inv, e.left_inv⟩

/-- The identity. -/
def refl (μ : Measure α) : AEIso μ μ :=
  ⟨id, id, measurable_id, measurable_id, Measure.map_id, Measure.map_id,
    Eventually.of_forall fun _ => rfl, Eventually.of_forall fun _ => rfl⟩

theorem measurePreserving (e : AEIso μ ν) : MeasurePreserving e.toFun μ ν :=
  ⟨e.meas_to, e.map_to⟩

theorem measurePreserving_inv (e : AEIso μ ν) : MeasurePreserving e.invFun ν μ :=
  ⟨e.meas_inv, e.map_inv⟩

/-- For restricted measures, the forward map sends the source set into the target set
almost everywhere. -/
theorem ae_mem {A B : Set α} (hB : MeasurableSet B)
    (e : AEIso (μ.restrict A) (μ.restrict B)) : ∀ᵐ x ∂(μ.restrict A), e.toFun x ∈ B := by
  have h := e.map_to
  have : (μ.restrict A) (e.toFun ⁻¹' Bᶜ) = 0 := by
    rw [← Measure.map_apply e.meas_to hB.compl, h, Measure.restrict_apply hB.compl]
    simp
  rw [ae_iff]
  exact this

/-- **Gluing.** Isomorphisms `Aᵢ ≅ Bᵢ` for disjoint countable families glue to `⋃ Aᵢ ≅ ⋃ Bᵢ`,
agreeing with each `eᵢ` on `Aᵢ`. -/
theorem exists_glue {ι : Type*} [Countable ι] [Nonempty ι] (A B : ι → Set α)
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    (hAd : Pairwise (Function.onFun Disjoint A)) (hBd : Pairwise (Function.onFun Disjoint B))
    (e : ∀ i, AEIso (μ.restrict (A i)) (μ.restrict (B i))) :
    ∃ E : AEIso (μ.restrict (⋃ i, A i)) (μ.restrict (⋃ i, B i)),
      ∀ i, E.toFun =ᵐ[μ.restrict (A i)] (e i).toFun := by
  classical
  -- index of the piece containing a point (arbitrary outside the union)
  let iA : α → ι := fun x => if h : ∃ i, x ∈ A i then h.choose else Classical.arbitrary ι
  let iB : α → ι := fun y => if h : ∃ i, y ∈ B i then h.choose else Classical.arbitrary ι
  have hiA : ∀ i, ∀ x ∈ A i, iA x = i := by
    intro i x hx
    have h : ∃ j, x ∈ A j := ⟨i, hx⟩
    simp only [iA, dite_eq_left h]
    by_contra hne
    exact (hAd hne).le_bot ⟨h.choose_spec, hx⟩
  have hiB : ∀ i, ∀ y ∈ B i, iB y = i := by
    intro i y hy
    have h : ∃ j, y ∈ B j := ⟨i, hy⟩
    simp only [iB, dite_eq_left h]
    by_contra hne
    exact (hBd hne).le_bot ⟨h.choose_spec, hy⟩
  let Φ : α → α := fun x => (e (iA x)).toFun x
  let Ψ : α → α := fun y => (e (iB y)).invFun y
  -- the index maps are measurable (their fibres are the pieces, plus the complement)
  have hiAm : ∀ i, iA ⁻¹' {i} = A i ∪ ((⋃ j, A j)ᶜ ∩ {x | Classical.arbitrary ι = i}) := by
    intro i
    ext x
    by_cases h : ∃ j, x ∈ A j
    · obtain ⟨j, hj⟩ := h
      simp only [mem_preimage, mem_singleton_iff, hiA j x hj, mem_union, mem_inter_iff,
        mem_compl_iff, mem_iUnion, not_exists, mem_ofPred_eq]
      constructor
      · rintro rfl; exact Or.inl hj
      · rintro (h | ⟨h, -⟩)
        · by_contra hne; exact (hAd hne).le_bot ⟨hj, h⟩
        · exact absurd hj (h j)
    · push Not at h
      simp [iA, h]
  have hiBm : ∀ i, iB ⁻¹' {i} = B i ∪ ((⋃ j, B j)ᶜ ∩ {y | Classical.arbitrary ι = i}) := by
    intro i
    ext y
    by_cases h : ∃ j, y ∈ B j
    · obtain ⟨j, hj⟩ := h
      simp only [mem_preimage, mem_singleton_iff, hiB j y hj, mem_union, mem_inter_iff,
        mem_compl_iff, mem_iUnion, not_exists, mem_ofPred_eq]
      constructor
      · rintro rfl; exact Or.inl hj
      · rintro (h | ⟨h, -⟩)
        · by_contra hne; exact (hBd hne).le_bot ⟨hj, h⟩
        · exact absurd hj (h j)
    · push Not at h
      simp [iB, h]
  have hfib : ∀ (f : α → ι) (P : ι → Set α), (∀ i, MeasurableSet (P i)) →
      (∀ i, f ⁻¹' {i} = P i ∪ ((⋃ j, P j)ᶜ ∩ {x | Classical.arbitrary ι = i})) →
      ∀ i, MeasurableSet (f ⁻¹' {i}) := by
    intro f P hP hf i
    rw [hf]
    refine (hP i).union ((MeasurableSet.iUnion hP).compl.inter ?_)
    by_cases h : Classical.arbitrary ι = i
    · simp [h]
    · simp [h]
  have hpiece : ∀ (f : α → ι) (g : ι → α → α), (∀ i, MeasurableSet (f ⁻¹' {i})) →
      (∀ i, Measurable (g i)) → Measurable fun x => g (f x) x := by
    intro f g hf hg U hU
    have : (fun x => g (f x) x) ⁻¹' U = ⋃ i, (f ⁻¹' {i} ∩ g i ⁻¹' U) := by
      ext x; simp
    rw [this]
    exact MeasurableSet.iUnion fun i => (hf i).inter (hg i hU)
  have hΦm : Measurable Φ := hpiece iA (fun i => (e i).toFun)
    (hfib iA A hA hiAm) fun i => (e i).meas_to
  have hΨm : Measurable Ψ := hpiece iB (fun i => (e i).invFun)
    (hfib iB B hB hiBm) fun i => (e i).meas_inv
  have hΦeq : ∀ i, Φ =ᵐ[μ.restrict (A i)] (e i).toFun := fun i =>
    (ae_restrict_mem (hA i)).mono fun x hx => by simp only [Φ]; rw [hiA i x hx]
  have hΨeq : ∀ i, Ψ =ᵐ[μ.restrict (B i)] (e i).invFun := fun i =>
    (ae_restrict_mem (hB i)).mono fun y hy => by simp only [Ψ]; rw [hiB i y hy]
  refine ⟨⟨Φ, Ψ, hΦm, hΨm, ?_, ?_, ?_, ?_⟩, hΦeq⟩
  · rw [Measure.restrict_iUnion hAd hA, Measure.restrict_iUnion hBd hB,
      Measure.map_sum hΦm.aemeasurable]
    congr 1; ext1 i
    rw [Measure.map_congr (hΦeq i), (e i).map_to]
  · rw [Measure.restrict_iUnion hAd hA, Measure.restrict_iUnion hBd hB,
      Measure.map_sum hΨm.aemeasurable]
    congr 1; ext1 i
    rw [Measure.map_congr (hΨeq i), (e i).map_inv]
  · rw [Measure.restrict_iUnion hAd hA, Measure.ae_sum_iff]
    intro i
    filter_upwards [hΦeq i, (e i).left_inv, ae_mem (hB i) (e i)] with x h1 h2 h3
    simp only [Ψ, h1]; rw [hiB i _ h3, h2]
  · rw [Measure.restrict_iUnion hBd hB, Measure.ae_sum_iff]
    intro i
    filter_upwards [hΨeq i, (e i).right_inv, ae_mem (hA i) (e i).symm] with y h1 h2 h3
    simp only [symm] at h3
    simp only [Φ, h1]; rw [hiA i _ h3, h2]

/-- Transport along equalities of measures. -/
def congr {μ' ν' : Measure α} (e : AEIso μ ν) (h1 : μ = μ') (h2 : ν = ν') : AEIso μ' ν' :=
  h1 ▸ h2 ▸ e

@[simp] theorem congr_toFun {μ' ν' : Measure α} (e : AEIso μ ν) (h1 : μ = μ') (h2 : ν = ν') :
    (e.congr h1 h2).toFun = e.toFun := by
  subst h1; subst h2; rfl

end AEIso

end GM
