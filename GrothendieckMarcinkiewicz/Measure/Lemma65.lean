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

theorem mk_congr {s t : Set X} (h : s = t) {hs : MeasurableSet s} {ht : MeasurableSet t} :
    (mk s hs : MAlg μ) = mk t ht := by subst h; rfl

theorem le_iInter_iff {ι : Type*} [Countable ι] {s : ι → Set X} (hs : ∀ n, MeasurableSet (s n))
    {t : Set X} (ht : MeasurableSet t) :
    le (mk t ht : MAlg μ) (mk (⋂ n, s n) (MeasurableSet.iInter hs)) ↔
      ∀ n, le (mk t ht : MAlg μ) (mk (s n) (hs n)) := by
  simp only [mk_le_mk, diff_iInter, measure_iUnion_null_iff]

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

/-! ### The transport `T_φ` -/

theorem measurableSet_level (f : X →ₘ[μ] ℝ) (a : ℝ) : MeasurableSet {x | a < f x} :=
  measurableSet_lt measurable_const f.measurable

/-- The class of the level set `{f > a}`. -/
noncomputable def levC (f : X →ₘ[μ] ℝ) (a : ℝ) : MAlg μ := MAlg.mk _ (measurableSet_level f a)

theorem lev_congr {f : X →ₘ[μ] ℝ} {u : X → ℝ} (hfu : ⇑f =ᵐ[μ] u) (a : ℝ)
    (hu : MeasurableSet {x | a < u x}) : levC f a = MAlg.mk {x | a < u x} hu :=
  MAlg.mk_eq_mk.2 (Eventually.set_eq (hfu.mono fun x hx => by simp only [mem_ofPred_eq, hx]))

/-- A class is determined by its rational level sets. -/
theorem eq_of_lev {g₁ g₂ : Y →ₘ[ν] ℝ} (h : ∀ q : ℚ, levC g₁ q = levC g₂ q) : g₁ = g₂ := by
  apply AEEqFun.ext
  have hall : ∀ᵐ y ∂ν, ∀ q : ℚ, ((q : ℝ) < g₁ y ↔ (q : ℝ) < g₂ y) :=
    ae_all_iff.2 fun q => (MAlg.mk_eq_mk.1 (h q)).mem_iff
  filter_upwards [hall] with y hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
    exact absurd ((hy q).2 h2) (not_lt.2 h1.le)
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
    exact absurd ((hy q).1 h2) (not_lt.2 h1.le)

theorem level_eq_iUnion (u : X → ℝ) (a : ℝ) :
    {x | a < u x} = ⋃ r : {r : ℚ // a < r}, {x | ((r : ℚ) : ℝ) < u x} := by
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists, exists_prop]
  constructor
  · intro h; obtain ⟨r, h1, h2⟩ := exists_rat_btwn h; exact ⟨r, h1, h2⟩
  · rintro ⟨r, hr, h⟩; exact hr.trans h

variable (e : BoolIso μ ν)

/-- Rational level sets determine real ones. -/
theorem map_lev_of_rat {f : X →ₘ[μ] ℝ} {g : Y →ₘ[ν] ℝ}
    (h : ∀ q : ℚ, e.toFun (levC f q) = levC g q) (a : ℝ) : e.toFun (levC f a) = levC g a := by
  have h1 : levC f a = MAlg.mk (⋃ r : {r : ℚ // a < r}, {x | ((r : ℚ) : ℝ) < f x})
      (MeasurableSet.iUnion fun r => measurableSet_level f r) :=
    MAlg.mk_congr (level_eq_iUnion _ a)
  have h2 : levC g a = MAlg.mk (⋃ r : {r : ℚ // a < r}, {y | ((r : ℚ) : ℝ) < g y})
      (MeasurableSet.iUnion fun r => measurableSet_level g r) :=
    MAlg.mk_congr (level_eq_iUnion _ a)
  rw [h1, h2]
  exact e.map_iUnion _ _ fun r => h r.1

theorem exists_transport (f : X →ₘ[μ] ℝ) :
    ∃ g : Y →ₘ[ν] ℝ, ∀ q : ℚ, e.toFun (levC f q) = levC g q := by
  classical
  have hR := fun q : ℚ => MAlg.exists_mk (e.toFun (levC f q))
  choose R hRm hRe using hR
  have hLm : ∀ a : ℝ, MeasurableSet {x | a < f x} := measurableSet_level f
  -- right continuity
  have h1 : ∀ q : ℚ, R q =ᵐ[ν] ⋃ r : {r : ℚ // q < r}, R r := by
    intro q
    have hU := e.map_iUnion (fun r : {r : ℚ // q < r} => hLm r) (fun r => hRm r) fun r => hRe r
    have h' : levC f q = MAlg.mk (⋃ r : {r : ℚ // q < r}, {x | ((r : ℚ) : ℝ) < f x})
        (MeasurableSet.iUnion fun r => hLm r) := by
      unfold levC
      exact MAlg.mk_congr (by
        rw [level_eq_iUnion]
        ext x; simp only [mem_iUnion, Subtype.exists, exists_prop, Rat.cast_lt])
    rw [← h', hRe q] at hU
    exact MAlg.mk_eq_mk.1 hU
  -- null intersection
  have h2 : ν (⋂ q, R q) = 0 := by
    obtain ⟨V, hV, hVe⟩ := MAlg.exists_mk (e.invFun (MAlg.mk (⋂ q, R q) (MeasurableSet.iInter hRm)))
    have hle : ∀ q : ℚ, MAlg.le (MAlg.mk V hV : MAlg μ) (levC f q) := by
      intro q
      rw [← e.map_le_iff, ← hVe, e.right_inv, hRe q]
      exact (MAlg.le_iInter_iff hRm _).1 ((MAlg.mk_le_mk).2 (by simp)) q
    have hle' : MAlg.le (MAlg.mk V hV : MAlg μ)
        (MAlg.mk (⋂ q : ℚ, {x | (q : ℝ) < f x}) (MeasurableSet.iInter fun q => hLm q)) :=
      (MAlg.le_iInter_iff (fun q : ℚ => hLm q) hV).2 hle
    have hempty : (⋂ q : ℚ, {x | (q : ℝ) < f x}) = ∅ := by
      ext x
      simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
      obtain ⟨q, hq⟩ := exists_rat_gt (f x)
      exact ⟨q, hq.le⟩
    rw [MAlg.mk_le_mk, hempty, diff_empty] at hle'
    have hV0 : (MAlg.mk V hV : MAlg μ) = MAlg.mk ∅ MeasurableSet.empty :=
      MAlg.mk_eq_mk.2 (ae_eq_empty.2 hle')
    have := congrArg e.toFun hV0
    rw [← hVe, e.right_inv, BoolIso.map_empty] at this
    exact ae_eq_empty.1 (MAlg.mk_eq_mk.1 this)
  -- conull union
  have h3 : ν (⋃ q, R q)ᶜ = 0 := by
    have hU := e.map_iUnion (fun q : ℚ => hLm q) hRm fun q => hRe q
    have hall : (MAlg.mk (⋃ q : ℚ, {x | (q : ℝ) < f x}) (MeasurableSet.iUnion fun q => hLm q) :
        MAlg μ) = MAlg.mk univ MeasurableSet.univ := MAlg.mk_congr (by
      ext x
      simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
      obtain ⟨q, hq⟩ := exists_rat_lt (f x)
      exact ⟨q, hq⟩)
    rw [hall, BoolIso.map_univ] at hU
    exact ae_eq_univ.1 (MAlg.mk_eq_mk.1 hU.symm)
  obtain ⟨g, hg, hlev⟩ := exists_of_levels R hRm h1 h2 h3
  refine ⟨AEEqFun.mk g hg.aestronglyMeasurable, fun q => ?_⟩
  rw [hRe q, lev_congr (AEEqFun.coeFn_mk _ _) q (measurableSet_lt measurable_const hg)]
  exact MAlg.mk_eq_mk.2 (hlev q).symm

/-- `T_φ f`, the function with level classes `φ[{f > q}]`. -/
noncomputable def transport (f : X →ₘ[μ] ℝ) : Y →ₘ[ν] ℝ := (exists_transport e f).choose

theorem map_lev_transport (f : X →ₘ[μ] ℝ) (a : ℝ) : e.toFun (levC f a) = levC (transport e f) a :=
  map_lev_of_rat e (exists_transport e f).choose_spec a

theorem transport_symm_transport (f : X →ₘ[μ] ℝ) : transport e.symm (transport e f) = f := by
  refine eq_of_lev fun q => ?_
  rw [← map_lev_transport e.symm, ← map_lev_transport e]
  exact e.left_inv _

theorem transport_transport_symm (g : Y →ₘ[ν] ℝ) : transport e (transport e.symm g) = g := by
  refine eq_of_lev fun q => ?_
  rw [← map_lev_transport e, ← map_lev_transport e.symm]
  exact e.right_inv _

theorem transport_mono {f g : X →ₘ[μ] ℝ} (h : f ≤ g) : transport e f ≤ transport e g := by
  rw [← AEEqFun.coeFn_le] at h ⊢
  have hle : ∀ q : ℚ, MAlg.le (levC (transport e f) q) (levC (transport e g) q) := by
    intro q
    rw [← map_lev_transport, ← map_lev_transport, BoolIso.map_le_iff, levC, levC, MAlg.mk_le_mk]
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h)
    simp only [mem_diff, mem_ofPred_eq] at hx ⊢
    exact fun hfg => hx.2 (lt_of_lt_of_le hx.1 hfg)
  have hall : ∀ᵐ y ∂ν, ∀ q : ℚ, (q : ℝ) < transport e f y → (q : ℝ) < transport e g y := by
    refine ae_all_iff.2 fun q => ?_
    have := hle q
    rw [levC, levC, MAlg.mk_le_mk] at this
    rw [ae_iff]
    refine measure_mono_null (fun y hy => ?_) this
    simp only [mem_ofPred_eq, Classical.not_imp] at hy
    exact hy
  filter_upwards [hall] with y hy
  by_contra hlt
  push Not at hlt
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
  exact absurd (hy q h2) (not_lt.2 h1.le)

/-! ### Linearity -/

theorem levC_add (f g : X →ₘ[μ] ℝ) (q : ℚ) : levC (f + g) q =
    MAlg.mk (⋃ r : ℚ, {x | (r : ℝ) < f x} ∩ {x | ((q - r : ℚ) : ℝ) < g x})
      (MeasurableSet.iUnion fun r => (measurableSet_level f r).inter (measurableSet_level g _)) := by
  rw [lev_congr (AEEqFun.coeFn_add f g) q
    (measurableSet_lt measurable_const (f.measurable.add g.measurable))]
  refine MAlg.mk_congr ?_
  ext x
  simp only [Pi.add_apply, mem_ofPred_eq, mem_iUnion, mem_inter_iff, Rat.cast_sub]
  constructor
  · intro h
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show (q : ℝ) - g x < f x by linarith)
    exact ⟨r, h2, by linarith⟩
  · rintro ⟨r, h1, h2⟩; linarith

theorem transport_add (f g : X →ₘ[μ] ℝ) :
    transport e (f + g) = transport e f + transport e g := by
  refine eq_of_lev fun q => ?_
  rw [← map_lev_transport, levC_add f g q, levC_add (transport e f) (transport e g) q]
  refine e.map_iUnion (fun r : ℚ => (measurableSet_level f r).inter (measurableSet_level g _))
    (fun r : ℚ => (measurableSet_level _ r).inter (measurableSet_level _ _)) fun r => ?_
  have := e.map_inter (levC f r) (levC g ((q - r : ℚ) : ℝ))
  rw [map_lev_transport, map_lev_transport] at this
  exact this

theorem levC_zero (a : ℝ) : levC (0 : X →ₘ[μ] ℝ) a =
    MAlg.mk {_x : X | a < 0} (MeasurableSet.const _) :=
  lev_congr AEEqFun.coeFn_zero a (MeasurableSet.const _)

theorem transport_zero : transport e (0 : X →ₘ[μ] ℝ) = 0 := by
  refine eq_of_lev fun q => ?_
  rw [← map_lev_transport, levC_zero, levC_zero]
  by_cases h : (q : ℝ) < 0
  · rw [MAlg.mk_congr (ht := MeasurableSet.univ) (show {_x : X | (q : ℝ) < 0} = univ by simp [h]),
      MAlg.mk_congr (ht := MeasurableSet.univ) (show {_y : Y | (q : ℝ) < 0} = univ by simp [h]),
      BoolIso.map_univ]
  · rw [MAlg.mk_congr (ht := MeasurableSet.empty) (show {_x : X | (q : ℝ) < 0} = ∅ by simp [h]),
      MAlg.mk_congr (ht := MeasurableSet.empty) (show {_y : Y | (q : ℝ) < 0} = ∅ by simp [h]),
      BoolIso.map_empty]

theorem transport_neg (f : X →ₘ[μ] ℝ) : transport e (-f) = -transport e f := by
  have h := transport_add e f (-f)
  rw [add_neg_cancel, transport_zero] at h
  exact (eq_neg_of_add_eq_zero_right h.symm)

theorem levC_smul_pos {c : ℝ} (hc : 0 < c) (f : X →ₘ[μ] ℝ) (a : ℝ) :
    levC (c • f) a = levC f (a / c) := by
  rw [lev_congr (AEEqFun.coeFn_smul c f) a
    (measurableSet_lt measurable_const (f.measurable.const_smul c))]
  refine MAlg.mk_congr ?_
  ext x
  simp only [Pi.smul_apply, smul_eq_mul, mem_ofPred_eq]
  rw [div_lt_iff₀' hc]

theorem transport_smul (c : ℝ) (f : X →ₘ[μ] ℝ) : transport e (c • f) = c • transport e f := by
  have hpos : ∀ c : ℝ, 0 < c → transport e (c • f) = c • transport e f := by
    intro c hc
    refine eq_of_lev fun q => ?_
    rw [← map_lev_transport, levC_smul_pos hc, levC_smul_pos hc, map_lev_transport]
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have : c • f = -((-c) • f) := by rw [neg_smul, neg_neg]
    rw [this, transport_neg, hpos (-c) (neg_pos.2 hc), neg_smul, neg_neg]
  · rw [zero_smul, zero_smul, transport_zero]
  · exact hpos c hc

/-! ### Distribution -/

theorem measure_enorm_gt {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} (u : Z →ₘ[ρ] ℝ)
    {s : ℝ≥0∞} (hs : s ≠ ∞) :
    ρ {z | s < ‖u z‖ₑ} = MAlg.meas (MAlg.union (levC u s.toReal) (levC (-u) s.toReal)) := by
  show _ = ρ ({z | s.toReal < u z} ∪ {z | s.toReal < (-u) z})
  refine measure_congr (Eventually.set_eq ((AEEqFun.coeFn_neg u).mono fun z hz => ?_))
  simp only [mem_ofPred_eq, mem_union, hz, Pi.neg_apply, Real.eNorm_eq_ofReal_abs,
    ENNReal.lt_ofReal_iff_toReal_lt hs, lt_abs]

theorem distrib_transport (f : X →ₘ[μ] ℝ) (s : ℝ≥0∞) :
    distrib ν (fun y => ‖transport e f y‖ₑ) s = distrib μ (fun x => ‖f x‖ₑ) s := by
  rcases eq_or_ne s ∞ with rfl | hs
  · rw [distrib_top, distrib_top]
  unfold distrib
  rw [measure_enorm_gt _ hs, measure_enorm_gt _ hs, ← transport_neg, ← map_lev_transport,
    ← map_lev_transport, ← e.map_union, e.meas_map]

/-- **Thesis, Lemma 6.5.** A Boolean isomorphism `e : Σ/μ ≃ Ξ/ν` induces a linear bijection
`T : M₀(μ) → M₀(ν)` that is an order isomorphism (a lattice isomorphism), carries the level
classes `[{f > a}]` to `[{T f > a}]` (Equation (24)), and preserves distribution functions and
decreasing rearrangements. -/
theorem thesis_lemma_6_5 (e : BoolIso μ ν) :
    ∃ T : (X →ₘ[μ] ℝ) ≃ₗ[ℝ] (Y →ₘ[ν] ℝ), (∀ f g, T f ≤ T g ↔ f ≤ g) ∧
      (∀ f (a : ℝ), e.toFun (levC f a) = levC (T f) a) ∧
      (∀ f s, distrib ν (fun y => ‖T f y‖ₑ) s = distrib μ (fun x => ‖f x‖ₑ) s) ∧
      ∀ f, rearr ν (fun y => ‖T f y‖ₑ) = rearr μ (fun x => ‖f x‖ₑ) := by
  set T : (X →ₘ[μ] ℝ) ≃ₗ[ℝ] (Y →ₘ[ν] ℝ) :=
    { toFun := transport e
      invFun := transport e.symm
      map_add' := transport_add e
      map_smul' := transport_smul e
      left_inv := transport_symm_transport e
      right_inv := transport_transport_symm e }
  refine ⟨T, fun f g => ⟨fun h => ?_, transport_mono e⟩, map_lev_transport e,
    distrib_transport e, fun f => ?_⟩
  · have := transport_mono e.symm h
    rwa [show transport e.symm (T f) = f from transport_symm_transport e f,
      show transport e.symm (T g) = g from transport_symm_transport e g] at this
  · show rearr ν (fun y => ‖transport e f y‖ₑ) = _
    ext t; unfold rearr; simp_rw [distrib_transport e f]

end GM
