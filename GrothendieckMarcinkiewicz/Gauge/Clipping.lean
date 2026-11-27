import GrothendieckMarcinkiewicz.Gauge.Packing

/-!
# Clipping the trace at a scale

`research/atomic-packing.md`, inequality (3). For a finite set `F` of atoms with total mass
`d > s > 0`, the clipped mass `d_s = ∑_{i ∈ F} min(wᵢ, s)` satisfies

  `d_s / s ≤ 3 A^q (Φ(d) / Φ(s))^q`

whenever the power-packing condition (2) holds with constants `q`, `A`.

The proof is the note's greedy grouping (`exists_grouping`): atoms of mass `≥ s` form singleton
groups, the others are collected into groups of mass in `[s, 2s)`, leaving a remainder of mass
`< s`; each group contributes at most `2s` to `d_s`.
-/

open Finset

namespace GM.AtomicPacking

variable {ι : Type*} {w : ι → ℝ} {Φ : ℝ → ℝ}

/-- The clipped mass `∑ min(wᵢ, s)`. -/
noncomputable def clip (w : ι → ℝ) (s : ℝ) (F : Finset ι) : ℝ := ∑ i ∈ F, min (w i) s

theorem clip_le_mass (s : ℝ) (F : Finset ι) : clip w s F ≤ mass w F :=
  sum_le_sum fun _ _ => min_le_left _ _

theorem min_mass_le_clip (hw : ∀ i, 0 < w i) {s : ℝ} (hs : 0 < s) (F : Finset ι) :
    min (mass w F) s ≤ clip w s F := by
  by_cases h : ∃ i ∈ F, s ≤ w i
  · obtain ⟨i, hi, hsi⟩ := h
    refine (min_le_right _ _).trans ?_
    calc s = min (w i) s := (min_eq_right hsi).symm
      _ ≤ clip w s F := single_le_sum (fun j _ => le_min (hw j).le hs.le) hi
  · push Not at h
    refine (min_le_left _ _).trans (le_of_eq ?_)
    exact sum_congr rfl fun i hi => (min_eq_left (h i hi).le).symm

/-- **Greedy grouping.** -/
theorem exists_grouping [DecidableEq ι] {s : ℝ} (hs : 0 < s) :
    ∀ F : Finset ι, ∃ (G : Finset (Finset ι)) (R : Finset ι),
      (∀ g ∈ G, g ⊆ F ∧ g.Nonempty ∧ s ≤ mass w g ∧ clip w s g ≤ 2 * s) ∧
      (G : Set (Finset ι)).PairwiseDisjoint id ∧ (∀ g ∈ G, Disjoint g R) ∧ R ⊆ F ∧
      mass w R < s ∧ clip w s F = ∑ g ∈ G, clip w s g + clip w s R := by
  intro F
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, ∅, by simp, by simp, by simp, by simp, by simp [mass, hs], by simp [clip]⟩
  | insert a F ha ih =>
    obtain ⟨G, R, hG, hGd, hGR, hRF, hRm, hsum⟩ := ih
    have haR : a ∉ R := fun h => ha (hRF h)
    have hag : ∀ g ∈ G, a ∉ g := fun g hg h => ha ((hG g hg).1 h)
    have hclip_ins : clip w s (insert a F) = min (w a) s + clip w s F := by
      simp [clip, sum_insert ha]
    by_cases hbig : s ≤ w a
    · -- `{a}` is a group of its own
      have hnot : ({a} : Finset ι) ∉ G := fun h => hag _ h (mem_singleton_self a)
      refine ⟨insert {a} G, R, ?_, ?_, ?_, hRF.trans (subset_insert a F), hRm, ?_⟩
      · intro g hg
        rcases mem_insert.1 hg with rfl | hg
        · refine ⟨by simp, singleton_nonempty a, by simpa [mass] using hbig, ?_⟩
          simp [clip, min_eq_right hbig]; linarith
        · obtain ⟨h1, h2, h3, h4⟩ := hG g hg
          exact ⟨h1.trans (subset_insert a F), h2, h3, h4⟩
      · rw [coe_insert]
        refine hGd.insert fun g hg _ => ?_
        exact disjoint_singleton_left.2 (hag g hg)
      · intro g hg
        rcases mem_insert.1 hg with rfl | hg
        · exact disjoint_singleton_left.2 haR
        · exact hGR g hg
      · rw [hclip_ins, sum_insert hnot, hsum]
        simp [clip]; ring
    · push Not at hbig
      have hR1 : clip w s (insert a R) = min (w a) s + clip w s R := by
        simp [clip, sum_insert haR]
      by_cases hsmall : mass w (insert a R) < s
      · -- `a` joins the remainder
        refine ⟨G, insert a R, fun g hg => ?_, hGd, fun g hg => ?_, insert_subset_insert a hRF,
          hsmall, ?_⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hG g hg
          exact ⟨h1.trans (subset_insert a F), h2, h3, h4⟩
        · exact disjoint_insert_right.2 ⟨hag g hg, hGR g hg⟩
        · rw [hclip_ins, hsum, hR1]; ring
      · -- the remainder with `a` becomes a new group
        push Not at hsmall
        have hnot : insert a R ∉ G := fun h => hag _ h (mem_insert_self a R)
        refine ⟨insert (insert a R) G, ∅, ?_, ?_, by simp, empty_subset _, by simp [mass, hs], ?_⟩
        · intro g hg
          rcases mem_insert.1 hg with rfl | hg
          · refine ⟨insert_subset_insert a hRF, insert_nonempty a R, hsmall, ?_⟩
            calc clip w s (insert a R) ≤ mass w (insert a R) := clip_le_mass s _
              _ = w a + mass w R := by simp [mass, sum_insert haR]
              _ ≤ 2 * s := by linarith
          · obtain ⟨h1, h2, h3, h4⟩ := hG g hg
            exact ⟨h1.trans (subset_insert a F), h2, h3, h4⟩
        · rw [coe_insert]
          refine hGd.insert fun g hg _ => ?_
          exact disjoint_insert_left.2 ⟨hag g hg, (hGR g hg).symm⟩
        · rw [hclip_ins, sum_insert hnot, hsum, hR1]
          simp [clip]; ring

/-- **`atomic-packing.md`, inequality (3)** (in the form `d_s ≤ 3 A^q (Φ(d)/Φ(s))^q s`). -/
theorem clip_le (hw : ∀ i, 0 < w i) (hmono : MonotoneOn Φ (Set.Ioi 0))
    (hΦ0 : ∀ t, 0 < t → 0 ≤ Φ t) {q A : ℝ} (hq : 0 < q) (hA : 0 < A)
    (hP : PowerPacking w Φ q A) {s : ℝ} (hs : 0 < s) (hΦs : 0 < Φ s) (F : Finset ι)
    (hd : s < mass w F) :
    clip w s F ≤ 3 * A ^ q * (Φ (mass w F) / Φ s) ^ q * s := by
  classical
  obtain ⟨G, R, hG, hGd, hGR, hRF, hRm, hsum⟩ := exists_grouping hs F
  set h := G.card
  -- at least one group
  have hh : 1 ≤ h := by
    by_contra h0
    have hG0 : G = ∅ := card_eq_zero.1 (by omega)
    have h1 := min_mass_le_clip hw hs F
    rw [hsum, hG0, sum_empty, zero_add, min_eq_right hd.le] at h1
    exact absurd (h1.trans (clip_le_mass s R)) (not_le.2 hRm)
  -- `d_s ≤ 3 h s`
  have hclip : clip w s F ≤ 3 * h * s := by
    rw [hsum]
    have h1 : ∑ g ∈ G, clip w s g ≤ h * (2 * s) := by
      calc ∑ g ∈ G, clip w s g ≤ ∑ _g ∈ G, 2 * s := sum_le_sum fun g hg => (hG g hg).2.2.2
        _ = h * (2 * s) := by simp [h]
    have h2 : clip w s R < s := lt_of_le_of_lt (clip_le_mass s R) hRm
    have : (1 : ℝ) ≤ h := by exact_mod_cast hh
    nlinarith
  -- `h Φ(s)^q ≤ (A Φ(d))^q` by the power packing condition
  set e := G.equivFin
  set Fam : Fin h → Finset ι := fun j => (e.symm j : Finset ι)
  have hadm : Admissible univ Fam := by
    refine ⟨fun i _ j _ hij => ?_, fun j _ => (hG _ (e.symm j).2).2.1⟩
    exact hGd (e.symm i).2 (e.symm j).2 (fun h => hij (e.symm.injective (Subtype.ext h)))
  have hpack := hP h (by omega) Fam hadm
  have hsumG : ∑ j, mass w (Fam j) ≤ mass w F := by
    have : ∑ j, mass w (Fam j) = ∑ g ∈ G, mass w g := by
      rw [← sum_coe_sort G]
      exact Fintype.sum_equiv e.symm _ _ fun j => rfl
    have hU : ∑ g ∈ G, mass w g = ∑ i ∈ G.biUnion id, w i := (sum_biUnion hGd).symm
    rw [this, hU]
    exact sum_le_sum_of_subset_of_nonneg (biUnion_subset.2 fun g hg => (hG g hg).1)
      fun i _ _ => (hw i).le
  have hpos : 0 < ∑ j, mass w (Fam j) := sum_mass_pos hw hadm ⟨⟨0, by omega⟩, mem_univ _⟩
  have hlow : (h : ℝ) * Φ s ^ q ≤ ∑ j, Φ (mass w (Fam j)) ^ q := by
    calc (h : ℝ) * Φ s ^ q = ∑ _j : Fin h, Φ s ^ q := by simp
      _ ≤ ∑ j, Φ (mass w (Fam j)) ^ q := sum_le_sum fun j _ => by
          have hm := (hG _ (e.symm j).2).2.2.1
          exact Real.rpow_le_rpow hΦs.le (hmono hs (lt_of_lt_of_le hs hm) hm) hq.le
  have hup : (A * Φ (∑ j, mass w (Fam j))) ^ q ≤ (A * Φ (mass w F)) ^ q := by
    apply Real.rpow_le_rpow (mul_nonneg hA.le (hΦ0 _ hpos)) _ hq.le
    exact mul_le_mul_of_nonneg_left (hmono hpos (lt_of_lt_of_le hpos hsumG) hsumG) hA.le
  have hhle : (h : ℝ) ≤ A ^ q * (Φ (mass w F) / Φ s) ^ q := by
    have hΦsq : 0 < Φ s ^ q := Real.rpow_pos_of_pos hΦs q
    have := (hlow.trans hpack).trans hup
    rw [Real.mul_rpow hA.le (hΦ0 _ (hs.trans hd))] at this
    rw [Real.div_rpow (hΦ0 _ (hs.trans hd)) hΦs.le, ← mul_div_assoc, le_div_iff₀ hΦsq]
    exact this
  calc clip w s F ≤ 3 * h * s := hclip
    _ ≤ 3 * (A ^ q * (Φ (mass w F) / Φ s) ^ q) * s := by gcongr
    _ = 3 * A ^ q * (Φ (mass w F) / Φ s) ^ q * s := by ring

end GM.AtomicPacking
