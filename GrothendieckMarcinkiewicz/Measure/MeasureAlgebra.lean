import GrothendieckMarcinkiewicz.Measure.IsoStd
import GrothendieckMarcinkiewicz.Measure.Sierpinski
import GrothendieckMarcinkiewicz.Measure.Separable

/-!
# Measure algebras (Definition 6.3, Theorem 6.4)

* The **measure algebra** `Σ/μ` is the quotient of the measurable sets by `μ(A ∆ B) = 0`: the
  separation quotient of Mathlib's `MeasuredSets μ` (Fréchet–Nikodym distance, Definition 6.1).
  It carries `∪`, `∩`, `\` and the measure.
* **Definition 6.3.** A *Boolean isomorphism* `Σ/μ ≃ T/ν` is a bijection commuting with `∪`, `∩`,
  `\` and preserving the measure (`BoolIso`).
* **Theorem 6.4.** A σ-finite non-atomic separable measure space has measure algebra isomorphic
  to that of `(0, μ(X))` with Lebesgue measure (`thesis_theorem_6_4`).

Proof of Theorem 6.4. A countable measure-dense family `Dₙ` (including spanning sets) gives a
measurable `H : X → (ℕ → ℝ)`, `H(x) = (1_{Dₙ}(x))ₙ`, such that every measurable set is a.e. a
preimage `H⁻¹(B)` (Borel–Cantelli on fast approximations). Then `B ↦ H⁻¹(B)` induces a Boolean
isomorphism from the measure algebra of `ν = H₊μ` onto `Σ/μ` (`BoolIso.ofPullback`); `ν` is
σ-finite and has null singletons (non-atomicity), so the point isomorphism theorem
(`isoTheoremStd`) on the standard Borel space `ℕ → ℝ` gives a second Boolean isomorphism to
Lebesgue measure on `(0, μ(X))`.
-/

open MeasureTheory Set Filter Topology
open scoped symmDiff ENNReal

namespace GM

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- **Thesis, Definitions 6.1/6.3**: the measure algebra `Σ/μ`. -/
abbrev MAlg (μ : Measure X) := SeparationQuotient (MeasuredSets μ)

namespace MAlg

variable {μ : Measure X}

/-- A measurable set as an element of `MeasuredSets μ`. -/
def mset (s : Set X) (hs : MeasurableSet s) : MeasuredSets μ := ⟨s, hs⟩

/-- The class of a measurable set. -/
noncomputable def mk (s : Set X) (hs : MeasurableSet s) : MAlg μ :=
  SeparationQuotient.mk (mset s hs)

theorem inseparable_iff {s t : MeasuredSets μ} : Inseparable s t ↔ (s : Set X) =ᵐ[μ] t := by
  rw [EMetric.inseparable_iff, MeasuredSets.edist_def, measure_symmDiff_eq_zero_iff]

theorem mk_eq_mk {s t : Set X} {hs : MeasurableSet s} {ht : MeasurableSet t} :
    (mk s hs : MAlg μ) = mk t ht ↔ s =ᵐ[μ] t := by
  show SeparationQuotient.mk (mset s hs) = SeparationQuotient.mk (mset t ht) ↔ _
  rw [SeparationQuotient.mk_eq_mk, inseparable_iff]; rfl

theorem exists_mk (a : MAlg μ) : ∃ s, ∃ hs : MeasurableSet s, a = mk s hs := by
  obtain ⟨⟨s, hs⟩, rfl⟩ := SeparationQuotient.surjective_mk a
  exact ⟨s, hs, rfl⟩

theorem ind {p : MAlg μ → Prop} (h : ∀ s (hs : MeasurableSet s), p (mk s hs)) (a : MAlg μ) :
    p a := by
  obtain ⟨s, hs, rfl⟩ := exists_mk a; exact h s hs

/-- The measure on `Σ/μ`. -/
noncomputable def meas (a : MAlg μ) : ℝ≥0∞ :=
  SeparationQuotient.lift (fun s : MeasuredSets μ => μ s) (fun s t h =>
    measure_congr (inseparable_iff.1 h)) a

@[simp] theorem meas_mk (s : Set X) (hs : MeasurableSet s) : meas (mk s hs : MAlg μ) = μ s := rfl

/-- A binary set operation respecting null sets, on `Σ/μ`. -/
noncomputable def lift₂ (op : Set X → Set X → Set X)
    (hop : ∀ s t, MeasurableSet s → MeasurableSet t → MeasurableSet (op s t))
    (hcongr : ∀ s s' t t' : Set X, s =ᵐ[μ] s' → t =ᵐ[μ] t' → op s t =ᵐ[μ] op s' t')
    (a b : MAlg μ) : MAlg μ :=
  SeparationQuotient.lift₂ (fun s t : MeasuredSets μ => mk (op s t) (hop s t s.2 t.2))
    (fun s t s' t' h1 h2 => mk_eq_mk.2 (hcongr _ _ _ _ (inseparable_iff.1 h1)
      (inseparable_iff.1 h2))) a b

/-- `∪` on `Σ/μ`. -/
noncomputable def union : MAlg μ → MAlg μ → MAlg μ :=
  lift₂ (· ∪ ·) (fun _ _ hs ht => hs.union ht) fun _ _ _ _ h1 h2 => h1.union h2
/-- `∩` on `Σ/μ`. -/
noncomputable def inter : MAlg μ → MAlg μ → MAlg μ :=
  lift₂ (· ∩ ·) (fun _ _ hs ht => hs.inter ht) fun _ _ _ _ h1 h2 => h1.inter h2
/-- `\` on `Σ/μ`. -/
noncomputable def sdiff : MAlg μ → MAlg μ → MAlg μ :=
  lift₂ (· \ ·) (fun _ _ hs ht => hs.diff ht) fun _ _ _ _ h1 h2 => h1.diff h2

@[simp] theorem union_mk {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    union (mk s hs : MAlg μ) (mk t ht) = mk (s ∪ t) (hs.union ht) := rfl
@[simp] theorem inter_mk {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    inter (mk s hs : MAlg μ) (mk t ht) = mk (s ∩ t) (hs.inter ht) := rfl
@[simp] theorem sdiff_mk {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    sdiff (mk s hs : MAlg μ) (mk t ht) = mk (s \ t) (hs.diff ht) := rfl

end MAlg

/-- **Thesis, Definition 6.3**: a Boolean isomorphism of measure algebras. -/
structure BoolIso (μ : Measure X) (ν : Measure Y) extends MAlg μ ≃ MAlg ν where
  map_union : ∀ a b, toFun (MAlg.union a b) = MAlg.union (toFun a) (toFun b)
  map_inter : ∀ a b, toFun (MAlg.inter a b) = MAlg.inter (toFun a) (toFun b)
  map_sdiff : ∀ a b, toFun (MAlg.sdiff a b) = MAlg.sdiff (toFun a) (toFun b)
  meas_map : ∀ a, MAlg.meas (toFun a) = MAlg.meas a

namespace BoolIso

variable {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}

/-- The inverse Boolean isomorphism. -/
def symm (e : BoolIso μ ν) : BoolIso ν μ where
  toEquiv := e.toEquiv.symm
  map_union a b := e.toEquiv.injective (by
    show e.toFun (e.invFun _) = e.toFun (MAlg.union (e.invFun a) (e.invFun b))
    rw [e.map_union, e.right_inv, e.right_inv, e.right_inv])
  map_inter a b := e.toEquiv.injective (by
    show e.toFun (e.invFun _) = e.toFun (MAlg.inter (e.invFun a) (e.invFun b))
    rw [e.map_inter, e.right_inv, e.right_inv, e.right_inv])
  map_sdiff a b := e.toEquiv.injective (by
    show e.toFun (e.invFun _) = e.toFun (MAlg.sdiff (e.invFun a) (e.invFun b))
    rw [e.map_sdiff, e.right_inv, e.right_inv, e.right_inv])
  meas_map a := by
    show MAlg.meas (e.invFun a) = MAlg.meas a
    rw [← e.meas_map (e.invFun a), e.right_inv]

/-- Composition of Boolean isomorphisms. -/
def trans (e₁ : BoolIso μ ν) (e₂ : BoolIso ν ρ) : BoolIso μ ρ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_union a b := by
    show e₂.toFun (e₁.toFun _) = _
    rw [e₁.map_union, e₂.map_union]; rfl
  map_inter a b := by
    show e₂.toFun (e₁.toFun _) = _
    rw [e₁.map_inter, e₂.map_inter]; rfl
  map_sdiff a b := by
    show e₂.toFun (e₁.toFun _) = _
    rw [e₁.map_sdiff, e₂.map_sdiff]; rfl
  meas_map a := by
    show MAlg.meas (e₂.toFun (e₁.toFun a)) = _
    rw [e₂.meas_map, e₁.meas_map]

/-- The Boolean isomorphism `[B] ↦ [H⁻¹ B]` induced by a measure-preserving map along which every
measurable set is a.e. a preimage. -/
noncomputable def ofPullback {H : X → Y} (hH : MeasurePreserving H μ ν)
    (hsurj : ∀ A, MeasurableSet A → ∃ B, MeasurableSet B ∧ A =ᵐ[μ] H ⁻¹' B) : BoolIso ν μ := by
  set F : MAlg ν → MAlg μ := SeparationQuotient.lift
    (fun B : MeasuredSets ν => MAlg.mk (H ⁻¹' (B : Set Y)) (hH.measurable B.2))
    (fun B B' h => MAlg.mk_eq_mk.2
      (hH.quasiMeasurePreserving.preimage_ae_eq (MAlg.inseparable_iff.1 h)))
  have hF : ∀ (B : Set Y) (hB : MeasurableSet B), F (MAlg.mk B hB) =
      MAlg.mk (H ⁻¹' B) (hH.measurable hB) := fun B hB => rfl
  have hinj : Function.Injective F := by
    intro a b hab
    induction a using MAlg.ind with
    | h B hB =>
    induction b using MAlg.ind with
    | h B' hB' =>
    rw [hF, hF, MAlg.mk_eq_mk, ← measure_symmDiff_eq_zero_iff, ← preimage_symmDiff,
      hH.measure_preimage (hB.symmDiff hB').nullMeasurableSet] at hab
    exact MAlg.mk_eq_mk.2 (measure_symmDiff_eq_zero_iff.1 hab)
  have hsur : Function.Surjective F := by
    intro a
    induction a using MAlg.ind with
    | h A hA =>
    obtain ⟨B, hB, hAB⟩ := hsurj A hA
    exact ⟨MAlg.mk B hB, by rw [hF]; exact MAlg.mk_eq_mk.2 hAB.symm⟩
  exact
    { toEquiv := Equiv.ofBijective F ⟨hinj, hsur⟩
      map_union := fun a b => by
        induction a using MAlg.ind with
        | h B hB =>
        induction b using MAlg.ind with
        | h B' hB' => rfl
      map_inter := fun a b => by
        induction a using MAlg.ind with
        | h B hB =>
        induction b using MAlg.ind with
        | h B' hB' => rfl
      map_sdiff := fun a b => by
        induction a using MAlg.ind with
        | h B hB =>
        induction b using MAlg.ind with
        | h B' hB' => rfl
      meas_map := fun a => by
        induction a using MAlg.ind with
        | h B hB =>
          show MAlg.meas (F (MAlg.mk B hB)) = _
          rw [hF, MAlg.meas_mk, MAlg.meas_mk, hH.measure_preimage hB.nullMeasurableSet] }

end BoolIso

/-! ### Theorem 6.4 -/

section Thm64

variable (μ : Measure X)

/-- A countable measure-dense family containing the spanning sets. -/
theorem exists_dense_seq [SigmaFinite μ] [IsSeparable μ] :
    ∃ D : ℕ → Set X, (∀ n, MeasurableSet (D n)) ∧
      (∀ A, MeasurableSet A → μ A ≠ ∞ → ∀ ε : ℝ, 0 < ε → ∃ n, μ (A ∆ D n) < ENNReal.ofReal ε) ∧
      ∀ m, ∃ n, D n = spanningSets μ m := by
  obtain ⟨𝒜, hc, hd⟩ := exists_countable_measureDense μ
  set 𝒞 := 𝒜 ∪ range (spanningSets μ)
  have hc' : 𝒞.Countable := hc.union (countable_range _)
  obtain ⟨D, hD⟩ := hc'.exists_eq_range ⟨spanningSets μ 0, Or.inr ⟨0, rfl⟩⟩
  refine ⟨D, fun n => ?_, fun A hA hfin ε hε => ?_, fun m => ?_⟩
  · have : D n ∈ 𝒞 := hD ▸ mem_range_self n
    rcases this with h | ⟨k, hk⟩
    · exact hd.measurable _ h
    · rw [← hk]; exact measurableSet_spanningSets μ k
  · obtain ⟨t, ht, hlt⟩ := hd.approx A hA hfin ε hε
    obtain ⟨n, hn⟩ : t ∈ range D := hD ▸ Or.inl ht
    exact ⟨n, hn ▸ hlt⟩
  · obtain ⟨n, hn⟩ : spanningSets μ m ∈ range D := hD ▸ Or.inr ⟨m, rfl⟩
    exact ⟨n, hn⟩

/-- Every measurable set is a.e. a preimage under the indicator map of a measure-dense family. -/
theorem ae_eq_preimage_of_dense [SigmaFinite μ] {D : ℕ → Set X} (hDm : ∀ n, MeasurableSet (D n))
    (hdense : ∀ A, MeasurableSet A → μ A ≠ ∞ → ∀ ε : ℝ, 0 < ε → ∃ n,
      μ (A ∆ D n) < ENNReal.ofReal ε)
    (hspan : ∀ m, ∃ n, D n = spanningSets μ m) {H : X → ℕ → ℝ}
    (hH : ∀ n, H ⁻¹' {z | z n = 1} = D n) (A : Set X) (hA : MeasurableSet A) :
    ∃ B, MeasurableSet B ∧ A =ᵐ[μ] H ⁻¹' B := by
  set P : Set X → Prop := fun A => ∃ B, MeasurableSet B ∧ A =ᵐ[μ] H ⁻¹' B
  have hPD : ∀ n, P (D n) := fun n =>
    ⟨{z | z n = 1}, measurableSet_eq_fun (measurable_pi_apply n) measurable_const,
      by rw [hH n]⟩
  have hPU : ∀ {ι : Type} [Countable ι] (f : ι → Set X), (∀ i, P (f i)) → P (⋃ i, f i) := by
    intro ι _ f hf
    choose B hB hfB using hf
    exact ⟨⋃ i, B i, MeasurableSet.iUnion hB, by
      rw [preimage_iUnion]; exact EventuallyEq.countable_iUnion hfB⟩
  have hPUp : ∀ {ι : Prop} (f : ι → Set X), (∀ i, P (f i)) → P (⋃ i, f i) := by
    intro ι f hf
    choose B hB hfB using hf
    exact ⟨⋃ i, B i, MeasurableSet.iUnion hB, by
      rw [preimage_iUnion]; exact EventuallyEqSet.countable_iUnion hfB⟩
  have hPI : ∀ {ι : Type} [Countable ι] (f : ι → Set X), (∀ i, P (f i)) → P (⋂ i, f i) := by
    intro ι _ f hf
    choose B hB hfB using hf
    exact ⟨⋂ i, B i, MeasurableSet.iInter hB, by
      rw [preimage_iInter]; exact EventuallyEq.countable_iInter hfB⟩
  -- sets of finite measure
  have hfin : ∀ A, MeasurableSet A → μ A ≠ ∞ → P A := by
    intro A hA hAfin
    have hk : ∀ k : ℕ, ∃ n, μ (A ∆ D n) < ENNReal.ofReal ((1 / 2) ^ k) := fun k =>
      hdense A hA hAfin _ (by positivity)
    choose nk hnk using hk
    set s : ℕ → Set X := fun k => A ∆ D (nk k)
    have hsum : ∑' k, μ (s k) ≠ ∞ := by
      refine ne_top_of_le_ne_top (b := ∑' k : ℕ, ENNReal.ofReal ((1 / 2) ^ k)) ?_
        (ENNReal.tsum_le_tsum fun k => (hnk k).le)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
      exact ENNReal.ofReal_ne_top
    have hnull := measure_limsup_atTop_eq_zero hsum
    set L := limsup (fun k => D (nk k)) atTop
    have hAL : A =ᵐ[μ] L := by
      rw [← measure_symmDiff_eq_zero_iff]
      refine measure_mono_null (fun x hx => ?_) hnull
      rw [mem_limsup_iff_frequently_mem]
      by_contra hfr
      rw [not_frequently] at hfr
      have hiff : ∀ᶠ k in atTop, (x ∈ A ↔ x ∈ D (nk k)) := hfr.mono fun k hk => by
        simp only [s, mem_symmDiff] at hk; tauto
      rcases hx with ⟨hxA, hxL⟩ | ⟨hxL, hxA⟩
      · exact hxL (mem_limsup_iff_frequently_mem.2 (hiff.mono fun k hk => hk.1 hxA).frequently)
      · rw [mem_limsup_iff_frequently_mem] at hxL
        obtain ⟨k, hk1, hk2⟩ := (hxL.and_eventually hiff).exists
        exact hxA (hk2.2 hk1)
    have hPL : P L := by
      rw [show L = ⋂ N, ⋃ k ≥ N, D (nk k) from limsup_eq_iInf_iSup_of_nat]
      have hk : ∀ N k : ℕ, P (⋃ (_ : k ≥ N), D (nk k)) := fun N k => hPUp _ fun _ => hPD _
      have hN : ∀ N : ℕ, P (⋃ k ≥ N, D (nk k)) := fun N => hPU _ (hk N)
      exact hPI _ hN
    obtain ⟨B, hB, hLB⟩ := hPL
    exact ⟨B, hB, hAL.trans hLB⟩
  -- general sets, through the spanning sets
  have : A = ⋃ m, A ∩ spanningSets μ m := by
    rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
  rw [this]
  have hparts : ∀ m : ℕ, P (A ∩ spanningSets μ m) := fun m =>
    hfin (A ∩ spanningSets μ m) (hA.inter (measurableSet_spanningSets μ m))
      (ne_top_of_le_ne_top (measure_spanningSets_lt_top μ m).ne (measure_mono inter_subset_right))
  exact hPU _ hparts

/-- **Thesis, Theorem 6.4.** The measure algebra of a σ-finite, non-atomic, separable measure
space is isomorphic to that of `(0, μ(X))` with Lebesgue measure. -/
theorem thesis_theorem_6_4 [SigmaFinite μ] [IsSeparable μ] (hna : IsNonAtomic μ) :
    Nonempty (BoolIso μ (μγ (μ univ))) := by
  obtain ⟨D, hDm, hdense, hspan⟩ := exists_dense_seq μ
  set H : X → ℕ → ℝ := fun x n => (D n).indicator 1 x
  have hHm : Measurable H := measurable_pi_iff.2 fun n => measurable_one.indicator (hDm n)
  have hH : ∀ n, H ⁻¹' {z | z n = 1} = D n := fun n => by
    ext x
    simp only [H, mem_preimage, mem_ofPred_eq]
    by_cases hx : x ∈ D n <;> simp [hx]
  have hsurj := ae_eq_preimage_of_dense μ hDm hdense hspan hH
  set ν := μ.map H
  have hHmp : MeasurePreserving H μ ν := ⟨hHm, rfl⟩
  have hνuniv : ν univ = μ univ := by rw [Measure.map_apply hHm MeasurableSet.univ, preimage_univ]
  choose j hj using hspan
  have hB : ∀ n, MeasurableSet {z : ℕ → ℝ | z n = 1} := fun n =>
    measurableSet_eq_fun (measurable_pi_apply n) measurable_const
  set C := ⋃ k, {z : ℕ → ℝ | z (j k) = 1}
  have hC : MeasurableSet C := MeasurableSet.iUnion fun k => hB _
  have hνC : ν Cᶜ = 0 := by
    rw [Measure.map_apply hHm hC.compl, preimage_compl, preimage_iUnion]
    simp_rw [hH, hj]
    rw [iUnion_spanningSets, compl_univ, measure_empty]
  haveI : SigmaFinite ν := Measure.FiniteSpanningSetsIn.sigmaFinite (C := univ)
    { set := fun m => Cᶜ ∪ {z | z (j m) = 1}
      set_mem := fun _ => mem_univ _
      finite := fun m => by
        refine lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.2 ⟨by rw [hνC]; simp, ?_⟩)
        rw [Measure.map_apply hHm (hB _), hH, hj]
        exact measure_spanningSets_lt_top μ m
      spanning := by
        ext z
        simp only [mem_iUnion, mem_union, mem_univ, iff_true]
        by_cases hz : z ∈ C
        · obtain ⟨k, hk⟩ := mem_iUnion.1 hz; exact ⟨k, Or.inr hk⟩
        · exact ⟨0, Or.inl hz⟩ }
  -- singletons are null (non-atomicity)
  haveI : NullSingletonClass ν := ⟨fun z => by
    rw [Measure.map_apply hHm (measurableSet_singleton z)]
    set P := H ⁻¹' {z}
    have hP : MeasurableSet P := hHm (measurableSet_singleton z)
    by_contra hne
    obtain ⟨m, hm⟩ : ∃ m, μ (P ∩ spanningSets μ m) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      have : P = ⋃ m, P ∩ spanningSets μ m := by
        rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
      rw [this]; exact measure_iUnion_null hall
    set Q := P ∩ spanningSets μ m
    have hQ : MeasurableSet Q := hP.inter (measurableSet_spanningSets μ m)
    obtain ⟨C', hC'Q, hC', hC'pos, hC'lt⟩ := hna Q hQ (pos_iff_ne_zero.2 hm)
    obtain ⟨B, -, hCB⟩ := hsurj C' hC'
    have hC'P : C' ⊆ P := hC'Q.trans inter_subset_left
    have h1 : μ C' = μ (H ⁻¹' B ∩ P) := measure_congr (by
      have := hCB.inter (EventuallyEqSet.rfl (s := P))
      rwa [inter_eq_left.2 hC'P] at this)
    by_cases hzB : z ∈ B
    · have : H ⁻¹' B ∩ P = P := inter_eq_right.2 fun x hx => by
        simp only [P, mem_preimage, mem_singleton_iff] at hx
        simp [hx, hzB]
      rw [this] at h1
      have := measure_mono (μ := μ) (inter_subset_left : Q ⊆ P)
      exact absurd (h1 ▸ hC'lt) (not_lt.2 this)
    · have : H ⁻¹' B ∩ P = ∅ := by
        ext x
        simp only [P, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
          iff_false, not_and]
        intro hxB hxz
        exact hzB (hxz ▸ hxB)
      rw [this, measure_empty] at h1
      exact absurd h1 hC'pos.ne'⟩
  obtain ⟨φ, χ, hφ, hχ, -, hinv'⟩ := isoTheoremStd (Z := ℕ → ℝ) ν
  rw [hνuniv] at hφ hχ hinv'
  have hsurj' : ∀ C, MeasurableSet C → ∃ B, MeasurableSet B ∧ C =ᵐ[μγ (μ univ)] χ ⁻¹' B :=
    fun C hC => ⟨φ ⁻¹' C, hφ.measurable hC, hinv'.mono fun t ht => by
      rw [mem_preimage, mem_preimage, ht]⟩
  exact ⟨(BoolIso.ofPullback hHmp hsurj).symm.trans (BoolIso.ofPullback hχ hsurj')⟩

end Thm64

end GM
