import GrothendieckMarcinkiewicz.Imported.Lattice

/-!
# Lotz's sufficient condition for the Grothendieck property

**Thesis, Theorem 2.34** (Lotz, *Weak* convergence in the dual of weak Lᵖ*, Theorem 1).

The proof follows the thesis with one simplification: instead of passing to an `ℓ¹`-basic
subsequence (Lemma 2.31) and applying Lemma 2.32 to it, we keep a functional `Ψ` on the dual
with `Ψ (gₙ) ≥ ε` and use `exists_norming`, which needs no lattice structure on the dual.
The blocks `F_N` of the thesis are the intervals `[N², (N+1)²)`.

The adjoints of the operators in `G` are only required to preserve disjointness of positive
functionals, which is weaker than being lattice homomorphisms. The first condition is used in
the normalized form `‖u‖ ≤ 1 ⇒ |u| ≤ T u₀` (the thesis states `|u| ≤ ‖u‖ T u₀`, which implies
it when the order is compatible with scalars).
-/

open Filter Topology Finset

namespace GM

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

omit [HasSolidNorm E] in
/-- The adjoint of a positive operator with a positive inverse preserves disjointness of
functionals (Riesz–Kantorovich form). -/
theorem fDisjoint_comp_of_inverse (T S : E →L[ℝ] E) (hTpos : ∀ x, 0 ≤ x → 0 ≤ T x)
    (hSpos : ∀ x, 0 ≤ x → 0 ≤ S x) (hST : ∀ x, S (T x) = x) (hTS : ∀ x, T (S x) = x)
    {f g : StrongDual ℝ E} (h : FDisjoint f g) : FDisjoint (f.comp T) (g.comp T) := by
  intro u hu ε hε
  obtain ⟨y, hy0, hyu, hlt⟩ := h (T u) (hTpos u hu) ε hε
  refine ⟨S y, hSpos y hy0, ?_, ?_⟩
  · have := hSpos _ (sub_nonneg.2 hyu)
    rw [map_sub, hST] at this
    exact sub_nonneg.1 this
  · simp only [ContinuousLinearMap.comp_apply, map_sub, hTS]
    rwa [map_sub] at hlt

omit [HasSolidNorm E] in
/-- The core of Lotz's argument (thesis, proof of Theorem 2.34, after the norming vectors
have been found): a weak* null disjoint sequence of positive functionals with uniform norming
vectors on finite sets contradicts the two conditions on `G`. -/
theorem lotz_core (h233 : Imported.Prop233 E)
    (G : Set (E →L[ℝ] E)) (hGpos : ∀ T ∈ G, ∀ x, 0 ≤ x → 0 ≤ T x)
    (hGdis : ∀ T ∈ G, ∀ f g : StrongDual ℝ E, IsPosFun f → IsPosFun g → FDisjoint f g →
      FDisjoint (f.comp T) (g.comp T))
    (u₀ : E) (hu₀ : 0 ≤ u₀)
    (h1 : ∀ u : E, ‖u‖ ≤ 1 → ∃ T ∈ G, |u| ≤ T u₀)
    (h2 : ∀ (u : ℕ → E) (T : ℕ → E →L[ℝ] E), (∀ n, 0 ≤ u n ∧ u n ≤ u₀) →
      Pairwise (fun i j => LDisjoint (u i) (u j)) → (∀ n, T n ∈ G) →
      ∃ v, 0 ≤ v ∧ ∀ n, T n (u n) ≤ v)
    (g : ℕ → StrongDual ℝ E) (hgpos : ∀ k, IsPosFun (g k))
    (hgdis : Pairwise fun i j => FDisjoint (g i) (g j))
    (hgw : ∀ x, Tendsto (fun k => g k x) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ)
    (hnorm : ∀ A : Finset ℕ, ∃ x : E, ‖x‖ ≤ 1 ∧ ∀ n ∈ A, δ < g n x) : False := by
  -- norming vectors for the blocks `[N², (N+1)²)`
  set B : ℕ → Finset ℕ := fun N => Ico (N ^ 2) ((N + 1) ^ 2) with hB
  choose x hx1 hx2 using fun N => hnorm (B N)
  choose S hSG hSu using fun N => h1 (x N) (hx1 N)
  have hmemB : ∀ n, n ∈ B (Nat.sqrt n) := by
    intro n
    simp only [hB, mem_Ico]
    exact ⟨Nat.sqrt_le' n, Nat.lt_succ_sqrt' n⟩
  have hsqrtB : ∀ N n, n ∈ B N → Nat.sqrt n = N := by
    intro N n hn
    simp only [hB, mem_Ico] at hn
    exact (Nat.eq_sqrt'.2 hn).symm
  set T : ℕ → E →L[ℝ] E := fun n => S (Nat.sqrt n) with hT
  set h : ℕ → StrongDual ℝ E := fun n => (g n).comp (T n) with hh
  have hhpos : ∀ n, IsPosFun (h n) := fun n y hy =>
    hgpos n _ (hGpos _ (hSG _) y hy)
  have hhu : ∀ n, δ ≤ h n u₀ := by
    intro n
    have h3 := hx2 (Nat.sqrt n) n (hmemB n)
    have h4 : g n (x (Nat.sqrt n)) ≤ g n |x (Nat.sqrt n)| :=
      (hgpos n).mono_apply (le_abs_self _)
    have h5 : g n |x (Nat.sqrt n)| ≤ g n (S (Nat.sqrt n) u₀) :=
      (hgpos n).mono_apply (hSu _)
    show δ ≤ g n (S (Nat.sqrt n) u₀)
    linarith
  have hhfin : FinitelyDisjoint h := by
    intro M
    have hcard : M ≤ (B M).card := by
      simp only [hB, Nat.card_Ico]
      have : M ^ 2 ≤ (M + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ M) 2
      zify [this]
      nlinarith
    obtain ⟨Sb, hSbB, hSbc⟩ := exists_subset_card_eq hcard
    refine ⟨Sb, hSbc, fun i hi j hj hij => ?_⟩
    have hi' := hsqrtB M i (hSbB hi)
    have hj' := hsqrtB M j (hSbB hj)
    show FDisjoint ((g i).comp (S (Nat.sqrt i))) ((g j).comp (S (Nat.sqrt j)))
    rw [hi', hj']
    exact hGdis _ (hSG M) _ _ (hgpos i) (hgpos j) (hgdis hij)
  obtain ⟨ν, v, ε', hε', hν, hv, hvdis, hvlarge⟩ := h233 h u₀ δ hδ hu₀ hhpos hhfin hhu
  obtain ⟨w, -, hw'⟩ := h2 v (fun m => T (ν m)) hv hvdis (fun m => hSG _)
  have hlow : ∀ m, ε' ≤ g (ν m) w := by
    intro m
    calc ε' ≤ h (ν m) (v m) := hvlarge m
      _ = g (ν m) (T (ν m) (v m)) := rfl
      _ ≤ g (ν m) w := (hgpos _).mono_apply (hw' m)
  have hto : Tendsto (fun m => g (ν m) w) atTop (𝓝 0) := (hgw w).comp hν.tendsto_atTop
  obtain ⟨m, hm⟩ := (hto.eventually (gt_mem_nhds hε')).exists
  exact absurd (hlow m) (not_le.2 hm)

omit [HasSolidNorm E] in
/-- **Thesis, Theorem 2.34.** The solid-norm axiom is not used in this step (it enters through
the imported theorems, which are stated per space). -/
theorem thesis_theorem_2_34 (hK : Imported.KuehnSufficiency E) (h233 : Imported.Prop233 E)
    (hCI : CountableInterpolation E) (hOC : DualOrderContinuous E)
    (G : Set (E →L[ℝ] E)) (hGpos : ∀ T ∈ G, ∀ x, 0 ≤ x → 0 ≤ T x)
    (hGdis : ∀ T ∈ G, ∀ f g : StrongDual ℝ E, IsPosFun f → IsPosFun g → FDisjoint f g →
      FDisjoint (f.comp T) (g.comp T))
    (u₀ : E) (hu₀ : 0 ≤ u₀)
    (h1 : ∀ u : E, ‖u‖ ≤ 1 → ∃ T ∈ G, |u| ≤ T u₀)
    (h2 : ∀ (u : ℕ → E) (T : ℕ → E →L[ℝ] E), (∀ n, 0 ≤ u n ∧ u n ≤ u₀) →
      Pairwise (fun i j => LDisjoint (u i) (u j)) → (∀ n, T n ∈ G) →
      ∃ v, 0 ≤ v ∧ ∀ n, T n (u n) ≤ v) :
    IsGrothendieck E := by
  apply hK hCI hOC
  intro f hpos hdis hw Φ
  by_contra hnot
  -- a subsequence on which `±Φ` stays above `ε`
  obtain ⟨ε, hε, Ψ, ψ, hψ, hΨ⟩ : ∃ ε > 0, ∃ Ψ : StrongDual ℝ (StrongDual ℝ E), ∃ ψ : ℕ → ℕ,
      StrictMono ψ ∧ ∀ k, ε ≤ Ψ (f (ψ k)) := by
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hfr : ∃ᶠ n in atTop, ε ≤ Φ (f n) ∨ Φ (f n) ≤ -ε := by
      rw [frequently_atTop]
      intro N
      obtain ⟨n, hn, hdist⟩ := hfreq N
      refine ⟨n, hn, ?_⟩
      rw [Real.dist_eq, sub_zero] at hdist
      rcases le_abs'.1 hdist with h | h
      · exact Or.inr h
      · exact Or.inl h
    rcases frequently_or_distrib.1 hfr with h | h
    · obtain ⟨ψ, hψ, hψ'⟩ := extraction_of_frequently_atTop h
      exact ⟨ε, hε, Φ, ψ, hψ, hψ'⟩
    · obtain ⟨ψ, hψ, hψ'⟩ := extraction_of_frequently_atTop h
      exact ⟨ε, hε, -Φ, ψ, hψ, fun k => by simp only [neg_apply]; linarith [hψ' k]⟩
  set g : ℕ → StrongDual ℝ E := fun k => f (ψ k) with hg
  have hgpos : ∀ k, IsPosFun (g k) := fun k => hpos _
  have hgdis : Pairwise fun i j => FDisjoint (g i) (g j) := fun i j hij =>
    hdis (hψ.injective.ne hij)
  have hgw : ∀ x, Tendsto (fun k => g k x) atTop (𝓝 0) := fun x =>
    (hw x).comp hψ.tendsto_atTop
  obtain ⟨δ, hδ, hnorm⟩ := exists_norming g Ψ hε hΨ
  exact lotz_core h233 G hGpos hGdis u₀ hu₀ h1 h2 g hgpos hgdis hgw hδ hnorm

end GM
