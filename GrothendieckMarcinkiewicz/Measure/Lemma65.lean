import GrothendieckMarcinkiewicz.Measure.MeasureAlgebra
import GrothendieckMarcinkiewicz.Rearrangement.Basic

/-!
# Lemma 6.5: functions transported along a Boolean isomorphism

**Thesis, Lemma 6.5.** A Boolean isomorphism `φ` of measure algebras induces a bijective lattice
isomorphism `T_φ : M₀(μ) → M₀(ν)` with `φ[{T_φ f > a}] = [{f > a}]` (the level-set form of
Equation (24)); consequently `d_{T_φ f} = d_f` and `(T_φ f)* = f*`.

The construction goes through level sets instead of simple functions:

* Boolean isomorphisms preserve the order, `∅`, the whole space, and countable unions and
  intersections (`BoolIso.map_iUnion`, `BoolIso.map_iInter`);
* a measurable function is determined a.e. by the classes of its rational level sets, and every
  family of classes `c_q` that is right-continuous in `q` and exhausts the space comes from a
  function (`exists_of_levels`);
* `T_φ f` is the function with level classes `φ⁻¹[{f > q}]`. Linearity and monotonicity follow
  from the level-set identities `{f + g > q} = ⋃_r {f > r} ∩ {g > q - r}` and so on.
-/

open MeasureTheory Set Filter Topology
open scoped symmDiff ENNReal

namespace GM

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

namespace MAlg

/-- The order of the measure algebra: `a ≤ b` iff `a \ b = 0`. -/
def le (a b : MAlg μ) : Prop := sdiff a b = mk ∅ MeasurableSet.empty

theorem mk_le_mk {s t : Set X} {hs : MeasurableSet s} {ht : MeasurableSet t} :
    le (mk s hs : MAlg μ) (mk t ht) ↔ μ (s \ t) = 0 := by
  rw [le, sdiff_mk, mk_eq_mk, ae_eq_empty]

theorem le_antisymm' {a b : MAlg μ} (h1 : le a b) (h2 : le b a) : a = b := by
  induction a using ind with
  | h s hs =>
  induction b using ind with
  | h t ht =>
  rw [mk_le_mk] at h1 h2
  exact mk_eq_mk.2 (measure_symmDiff_eq_zero_iff.1 (by
    rw [symmDiff_def, measure_union_null_iff]; exact ⟨h1, h2⟩))

theorem le_trans' {a b c : MAlg μ} (h1 : le a b) (h2 : le b c) : le a c := by
  induction a using ind with
  | h s hs =>
  induction b using ind with
  | h t ht =>
  induction c using ind with
  | h u hu =>
  rw [mk_le_mk] at *
  exact measure_mono_null (fun x hx => by
    by_cases hxt : x ∈ t
    · exact Or.inr ⟨hxt, hx.2⟩
    · exact Or.inl ⟨hx.1, hxt⟩) (measure_union_null h1 h2)

theorem le_iUnion_iff {ι : Type*} [Countable ι] {s : ι → Set X} (hs : ∀ n, MeasurableSet (s n)) {t : Set X}
    (ht : MeasurableSet t) :
    le (mk (⋃ n, s n) (MeasurableSet.iUnion hs) : MAlg μ) (mk t ht) ↔
      ∀ n, le (mk (s n) (hs n) : MAlg μ) (mk t ht) := by
  simp only [mk_le_mk, iUnion_diff, measure_iUnion_null_iff]

end MAlg

namespace BoolIso

variable (e : BoolIso μ ν)

theorem map_sdiff_self (a : MAlg μ) : e.toFun (MAlg.sdiff a a) = MAlg.sdiff (e.toFun a) (e.toFun a) :=
  e.map_sdiff a a

theorem sdiff_self_eq (a : MAlg μ) : MAlg.sdiff a a = MAlg.mk ∅ MeasurableSet.empty := by
  induction a using MAlg.ind with
  | h s hs => rw [MAlg.sdiff_mk]; exact MAlg.mk_eq_mk.2 (by rw [diff_self])

theorem map_empty : e.toFun (MAlg.mk ∅ MeasurableSet.empty) = MAlg.mk ∅ MeasurableSet.empty := by
  rw [← sdiff_self_eq (MAlg.mk ∅ MeasurableSet.empty), e.map_sdiff, sdiff_self_eq]

theorem map_le_iff {a b : MAlg μ} : MAlg.le (e.toFun a) (e.toFun b) ↔ MAlg.le a b := by
  rw [MAlg.le, MAlg.le, ← e.map_sdiff, ← map_empty e]
  exact e.toEquiv.injective.eq_iff

theorem map_univ : e.toFun (MAlg.mk univ MeasurableSet.univ) = MAlg.mk univ MeasurableSet.univ := by
  obtain ⟨W, hW, hWe⟩ := MAlg.exists_mk (e.toFun (MAlg.mk univ MeasurableSet.univ))
  rw [hWe]
  refine MAlg.le_antisymm' ((MAlg.mk_le_mk).2 (by simp)) ?_
  obtain ⟨a, ha⟩ := e.toEquiv.surjective (MAlg.mk univ MeasurableSet.univ)
  have : MAlg.le (e.toFun a) (e.toFun (MAlg.mk univ MeasurableSet.univ)) := by
    rw [map_le_iff]
    induction a using MAlg.ind with
    | h s hs => exact (MAlg.mk_le_mk).2 (by simp)
  rw [show e.toFun a = MAlg.mk univ MeasurableSet.univ from ha, hWe] at this
  exact this

/-- Boolean isomorphisms preserve countable unions. -/
theorem map_iUnion {ι : Type*} [Countable ι] {s : ι → Set X} (hs : ∀ n, MeasurableSet (s n))
    {R : ι → Set Y}
    (hR : ∀ n, MeasurableSet (R n)) (he : ∀ n, e.toFun (MAlg.mk (s n) (hs n)) = MAlg.mk (R n) (hR n)) :
    e.toFun (MAlg.mk (⋃ n, s n) (MeasurableSet.iUnion hs)) =
      MAlg.mk (⋃ n, R n) (MeasurableSet.iUnion hR) := by
  obtain ⟨W, hW, hWe⟩ := MAlg.exists_mk (e.toFun (MAlg.mk (⋃ n, s n) (MeasurableSet.iUnion hs)))
  rw [hWe]
  refine MAlg.le_antisymm' ?_ ?_
  · -- `e⁻¹ [⋃ R] ≥ [⋃ s]`
    obtain ⟨V, hV, hVe⟩ := MAlg.exists_mk (e.invFun (MAlg.mk (⋃ n, R n) (MeasurableSet.iUnion hR)))
    have h1 : MAlg.le (MAlg.mk (⋃ n, s n) (MeasurableSet.iUnion hs) : MAlg μ) (MAlg.mk V hV) := by
      rw [MAlg.le_iUnion_iff hs hV]
      intro n
      rw [← map_le_iff e, he n, ← hVe, e.right_inv]
      exact (MAlg.le_iUnion_iff hR _).1 ((MAlg.mk_le_mk).2 (by simp)) n
    rw [← map_le_iff e, hWe, ← hVe, e.right_inv] at h1
    exact h1
  · rw [MAlg.le_iUnion_iff hR hW]
    intro n
    rw [← he n, ← hWe, map_le_iff]
    exact (MAlg.le_iUnion_iff hs _).1 ((MAlg.mk_le_mk).2 (by simp)) n

theorem map_mk_iff {s : Set X} {hs : MeasurableSet s} {t : Set Y} {ht : MeasurableSet t} :
    e.toFun (MAlg.mk s hs) = MAlg.mk t ht ↔ e.invFun (MAlg.mk t ht) = MAlg.mk s hs := by
  constructor
  · intro h; rw [← h, e.left_inv]
  · intro h; rw [← h, e.right_inv]

end BoolIso

/-! ### Functions from level sets -/

/-- A family of measurable sets indexed by `ℚ`, right-continuous, with null intersection and
conull union, is a.e. the family of level sets `{g > q}` of a measurable `g`. -/
theorem exists_of_levels (R : ℚ → Set Y) (hR : ∀ q, MeasurableSet (R q))
    (h1 : ∀ q, R q =ᵐ[ν] ⋃ r : {r : ℚ // q < r}, R r) (h2 : ν (⋂ q, R q) = 0)
    (h3 : ν (⋃ q, R q)ᶜ = 0) :
    ∃ g : Y → ℝ, Measurable g ∧ ∀ q : ℚ, {y | (q : ℝ) < g y} =ᵐ[ν] R q := by
  classical
  set E : ℚ → Set Y := fun q => R q ∆ ⋃ r : {r : ℚ // q < r}, R r
  have hE : ∀ q, ν (E q) = 0 := fun q => measure_symmDiff_eq_zero_iff.2 (h1 q)
  set Bad := (⋃ q, E q) ∪ (⋂ q, R q) ∪ (⋃ q, R q)ᶜ
  have hBadm : MeasurableSet Bad :=
    ((MeasurableSet.iUnion fun q => (hR q).symmDiff
      (MeasurableSet.iUnion fun r : {r : ℚ // q < r} => hR r.1)).union
      (MeasurableSet.iInter hR)).union (MeasurableSet.iUnion hR).compl
  have hBad : ν Bad = 0 :=
    measure_union_null (measure_union_null (measure_iUnion_null hE) h2) h3
  -- properties on the good set
  have hright : ∀ y ∉ Bad, ∀ q, y ∈ R q ↔ ∃ r : ℚ, q < r ∧ y ∈ R r := by
    intro y hy q
    have : y ∉ E q := fun h => hy (Or.inl (Or.inl (mem_iUnion.2 ⟨q, h⟩)))
    simp only [E, mem_symmDiff, mem_iUnion, Subtype.exists, exists_prop, not_or, not_and,
      not_not] at this
    constructor
    · intro h; exact this.1 h
    · rintro ⟨r, hqr, hr⟩; exact this.2 ⟨r, hqr, hr⟩
  have hdown : ∀ y ∉ Bad, ∀ q r : ℚ, q < r → y ∈ R r → y ∈ R q := fun y hy q r hqr hr =>
    (hright y hy q).2 ⟨r, hqr, hr⟩
  have hnot : ∀ y ∉ Bad, ∃ q, y ∉ R q := by
    intro y hy
    by_contra h
    push Not at h
    exact hy (Or.inl (Or.inr (mem_iInter.2 h)))
  have hin : ∀ y ∉ Bad, ∃ q, y ∈ R q := by
    intro y hy
    by_contra h
    push Not at h
    exact hy (Or.inr (by simpa using h))
  set S : Y → Set ℝ := fun y => (fun r : ℚ => (r : ℝ)) '' {r | y ∈ R r}
  have hSne : ∀ y ∉ Bad, (S y).Nonempty := fun y hy =>
    let ⟨q, hq⟩ := hin y hy; ⟨q, q, hq, rfl⟩
  have hSbdd : ∀ y ∉ Bad, BddAbove (S y) := by
    intro y hy
    obtain ⟨q₀, hq₀⟩ := hnot y hy
    refine ⟨q₀, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    by_contra hlt
    push Not at hlt
    exact hq₀ (hdown y hy q₀ r (by exact_mod_cast hlt) hr)
  set g : Y → ℝ := fun y => if y ∈ Bad then 0 else sSup (S y)
  have hkey : ∀ y ∉ Bad, ∀ q : ℚ, (q : ℝ) < g y ↔ y ∈ R q := by
    intro y hy q
    simp only [g, hy, if_false]
    constructor
    · intro h
      obtain ⟨_, ⟨r, hr, rfl⟩, hqr⟩ := exists_lt_of_lt_csSup (hSne y hy) h
      exact hdown y hy q r (by exact_mod_cast (show (q : ℝ) < r from hqr)) hr
    · intro h
      obtain ⟨r, hqr, hr⟩ := (hright y hy q).1 h
      have h1 : (q : ℝ) < r := by exact_mod_cast hqr
      have h2 : (r : ℝ) ≤ sSup (S y) := le_csSup (hSbdd y hy) ⟨r, hr, rfl⟩
      exact lt_of_lt_of_le h1 h2
  refine ⟨g, measurable_of_Ioi fun a => ?_, fun q => ?_⟩
  · have : g ⁻¹' Ioi a = (Badᶜ ∩ ⋃ q : {q : ℚ // a < q}, R q) ∪ (Bad ∩ {_y | a < 0}) := by
      ext y
      simp only [mem_preimage, mem_Ioi, mem_union, mem_inter_iff, mem_compl_iff, mem_iUnion,
        Subtype.exists, exists_prop, mem_ofPred_eq]
      by_cases hy : y ∈ Bad
      · simp [g, hy]
      · simp only [hy, not_false_eq_true, true_and, false_and, or_false]
        constructor
        · intro h
          obtain ⟨q, haq, hqg⟩ := exists_rat_btwn h
          exact ⟨q, haq, (hkey y hy q).1 hqg⟩
        · rintro ⟨q, haq, hq⟩
          exact haq.trans ((hkey y hy q).2 hq)
    rw [this]
    exact (hBadm.compl.inter (MeasurableSet.iUnion fun q : {q : ℚ // a < q} => hR q.1)).union
      (hBadm.inter (MeasurableSet.const (a < 0)))
  · refine (measure_symmDiff_eq_zero_iff.1 (measure_mono_null (fun y hy => ?_) hBad))
    by_contra hyB
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 ((hkey y hyB q).1 h1)
    · exact h2 ((hkey y hyB q).2 h1)

end GM
