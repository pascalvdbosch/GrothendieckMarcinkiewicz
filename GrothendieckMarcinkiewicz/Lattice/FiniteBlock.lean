import GrothendieckMarcinkiewicz.Lattice.Theorem27

/-!
# Finite blocks of disjoint functionals

For pairwise disjoint positive functionals `h_1, …, h_N` (`FDisjoint`) and `w ≥ 0` there are
pairwise disjoint `v_i ∈ [0, w]` with `h_i(v_i) ≥ h_i(w) - η` (`exists_disjoint_block`).

From `FDisjoint (h i) (h j)` take `x_{ij} ∈ [0, w]` with `h_i(x_{ij}) + h_j(w - x_{ij})` small;
`z_j = (w - Σ_{i≠j} (w - x_{ij}))⁺` lies below every `x_{ij}` and has `h_j(w - z_j)` small; and
`v_j = (z_j - Σ_{k≠j} z_k)⁺` are disjoint since `(a - b)⁺ ⊓ (b - a)⁺ = 0`.

This is the elementary half of Proposition 2.33 (finitely many disjoint pieces).
-/

open Filter Topology Finset

namespace GM

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

/-- **Finite block lemma.** -/
theorem exists_disjoint_block {N : ℕ} (h : Fin N → StrongDual ℝ E) (hpos : ∀ i, IsPosFun (h i))
    (hdis : ∀ i j, i ≠ j → FDisjoint (h i) (h j)) {w : E} (hw : 0 ≤ w) {η : ℝ} (hη : 0 < η) :
    ∃ v : Fin N → E, (∀ i, 0 ≤ v i ∧ v i ≤ w) ∧ (∀ i j, i ≠ j → v i ⊓ v j = 0) ∧
      ∀ i, h i w - η ≤ h i (v i) := by
  set η' := η / (2 * (N + 1))
  have hη' : 0 < η' := by positivity
  have hx : ∀ i j : Fin N, ∃ x : E, 0 ≤ x ∧ x ≤ w ∧ (i ≠ j → h i x + h j (w - x) < η') := by
    intro i j
    by_cases hij : i = j
    · exact ⟨w, hw, le_rfl, fun h' => absurd hij h'⟩
    · obtain ⟨x, hx0, hxw, hlt⟩ := hdis i j hij w hw η' hη'
      exact ⟨x, hx0, hxw, fun _ => hlt⟩
  choose x hx0 hxw hxlt using hx
  -- the pieces `z j`
  set z : Fin N → E := fun j => (w - ∑ i ∈ univ.erase j, (w - x i j))⁺
  have hz0 : ∀ j, 0 ≤ z j := fun j => posPart_nonneg _
  have hzw : ∀ j, z j ≤ w := fun j => by
    refine sup_le ?_ hw
    exact sub_le_self _ (sum_nonneg fun i _ => sub_nonneg.2 (hxw i j))
  have hzx : ∀ i j, i ≠ j → z j ≤ x i j := by
    intro i j hij
    have hle : w - x i j ≤ ∑ k ∈ univ.erase j, (w - x k j) :=
      single_le_sum (f := fun k => w - x k j) (fun k _ => sub_nonneg.2 (hxw k j))
        (mem_erase.2 ⟨hij, mem_univ i⟩)
    calc z j ≤ (w - (w - x i j))⁺ := posPart_mono (sub_le_sub_left hle w)
      _ = x i j := by rw [sub_sub_cancel, posPart_of_nonneg (hx0 i j)]
  have hzbound : ∀ j, w - z j ≤ ∑ i ∈ univ.erase j, (w - x i j) := fun j => by
    rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
    exact le_posPart _
  -- estimates
  have hhw : ∀ j, h j w - (N : ℝ) * η' ≤ h j (z j) := by
    intro j
    have h1 := (hpos j).mono_apply (hzbound j)
    rw [map_sub, map_sum] at h1
    have h2 : ∑ i ∈ univ.erase j, h j (w - x i j) ≤ ∑ _i ∈ univ.erase j, η' :=
      sum_le_sum fun i hi => by
        have := hxlt i j (mem_erase.1 hi).1
        have := (hpos i) _ (hx0 i j)
        linarith
    have h3 : (∑ _i ∈ univ.erase j, η') ≤ N * η' := by
      rw [sum_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, nsmul_eq_mul]
      gcongr
      exact Nat.sub_le N 1
    linarith
  have hsmall : ∀ i j, i ≠ j → h i (z j) ≤ η' := by
    intro i j hij
    have := hxlt i j hij
    have := (hpos j) _ (sub_nonneg.2 (hxw i j))
    have := (hpos i).mono_apply (hzx i j hij)
    linarith
  -- disjointification
  set v : Fin N → E := fun j => (z j - ∑ k ∈ univ.erase j, z k)⁺
  refine ⟨v, fun j => ⟨posPart_nonneg _, ?_⟩, fun i j hij => ?_, fun j => ?_⟩
  · exact (posPart_mono (sub_le_self _ (sum_nonneg fun k _ => hz0 k))).trans
      ((posPart_of_nonneg (hz0 j)).le.trans (hzw j))
  · have hvi : v i ≤ (z i - z j)⁺ := posPart_mono (sub_le_sub_left
      (single_le_sum (f := z) (fun k _ => hz0 k) (mem_erase.2 ⟨hij.symm, mem_univ j⟩)) _)
    have hvj : v j ≤ (z j - z i)⁺ := posPart_mono (sub_le_sub_left
      (single_le_sum (f := z) (fun k _ => hz0 k) (mem_erase.2 ⟨hij, mem_univ i⟩)) _)
    have h0 := posPart_inf_posPart_eq_zero (a := z j) (b := z i) (hz0 i) zero_le_one
      (by norm_num : (1 : ℝ) ≤ 1 * 1)
    rw [one_smul, one_smul] at h0
    refine le_antisymm ?_ (le_inf (posPart_nonneg _) (posPart_nonneg _))
    rw [← h0]
    exact inf_le_inf hvi hvj
  · have h1 := (hpos j).mono_apply (le_posPart (z j - ∑ k ∈ univ.erase j, z k))
    rw [map_sub, map_sum] at h1
    have h2 : ∑ k ∈ univ.erase j, h j (z k) ≤ ∑ _k ∈ univ.erase j, η' :=
      sum_le_sum fun k hk => hsmall j k (mem_erase.1 hk).1.symm
    have h3 : (∑ _k ∈ univ.erase j, η') ≤ N * η' := by
      rw [sum_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, nsmul_eq_mul]
      gcongr
      exact Nat.sub_le N 1
    have h4 := hhw j
    have h5 : 2 * (N : ℝ) * η' ≤ η := by
      simp only [η']
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    show h j w - η ≤ h j (v j)
    linarith

end GM
