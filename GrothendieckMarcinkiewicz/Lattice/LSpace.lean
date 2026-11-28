import GrothendieckMarcinkiewicz.Lattice.Theorem27

/-!
# L-spaces, M-spaces, Lemmas 2.27 and 2.31

* Definitions 2.9 and 2.10: `IsMSpace`, `IsLSpace`.
* Disjoint sums: `|x + y| = |x| + |y|` for disjoint `x`, `y`; `|c x| = c |x|` for `c ≥ 0`.
* **Lemma 2.27**: in an L-space, at most `‖u‖/(1 - ε)` mutually disjoint norm one elements lie in
  `[-u, u] + ε ball`.
* **Lemma 2.31**: a bounded disjoint sequence is weakly convergent or has an `ℓ¹`-basic
  subsequence (Definition 2.30, `IsL1Basic`).
-/

open Filter Topology Finset

namespace GM

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

variable (E) in
/-- **Definition 2.9.** An M-space: `‖u ∨ v‖ = max(‖u‖, ‖v‖)` on the positive cone. -/
def IsMSpace : Prop := ∀ u v : E, 0 ≤ u → 0 ≤ v → ‖u ⊔ v‖ = max ‖u‖ ‖v‖

variable (E) in
/-- **Definition 2.10.** An L-space: the norm is additive on the positive cone. -/
def IsLSpace : Prop := ∀ u v : E, 0 ≤ u → 0 ≤ v → ‖u + v‖ = ‖u‖ + ‖v‖

/-! ### Disjoint sums -/

omit [HasSolidNorm E] [NormedSpace ℝ E] in
theorem abs_sub_of_inf_eq_zero {p q : E} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p ⊓ q = 0) :
    |p - q| = p + q := by
  have hsup : p ⊔ q = p + q := by
    have := inf_add_sup p q; rw [h, zero_add] at this; exact this
  have hpos : (p - q)⁺ = p := by
    rw [posPart_def, show (0 : E) = q - q from (sub_self q).symm, ← sup_sub, hsup,
      add_sub_cancel_right]
  have hneg : (p - q)⁻ = q := by
    have := posPart_sub_negPart (p - q)
    rw [hpos] at this
    exact sub_right_inj.1 this
  rw [← posPart_add_negPart, hpos, hneg]

omit [HasSolidNorm E] [NormedSpace ℝ E] in
/-- For disjoint `x`, `y`: `|x + y| = |x| + |y|`. -/
theorem abs_add_of_disjoint {x y : E} (h : |x| ⊓ |y| = 0) : |x + y| = |x| + |y| := by
  have hle : ∀ {a b : E}, 0 ≤ a → 0 ≤ b → a ≤ |x| → b ≤ |y| → a ⊓ b = 0 := fun ha hb hax hby =>
    le_antisymm ((inf_le_inf hax hby).trans h.le) (le_inf ha hb)
  have hpp := hle (posPart_nonneg x) (posPart_nonneg y) (posPart_le_abs' x) (posPart_le_abs' y)
  have hpn := hle (posPart_nonneg x) (negPart_nonneg y) (posPart_le_abs' x) (negPart_le_abs' y)
  have hnp := hle (negPart_nonneg x) (posPart_nonneg y) (negPart_le_abs' x) (posPart_le_abs' y)
  have hnn := hle (negPart_nonneg x) (negPart_nonneg y) (negPart_le_abs' x) (negPart_le_abs' y)
  have hxx : x⁺ ⊓ x⁻ = 0 := posPart_inf_negPart_eq_zero x
  have hyy : y⁺ ⊓ y⁻ = 0 := posPart_inf_negPart_eq_zero y
  -- `(x⁺ + y⁺) ⊓ (x⁻ + y⁻) = 0`
  have hP : 0 ≤ x⁺ + y⁺ := add_nonneg (posPart_nonneg x) (posPart_nonneg y)
  have hN : 0 ≤ x⁻ + y⁻ := add_nonneg (negPart_nonneg x) (negPart_nonneg y)
  have hPN : (x⁺ + y⁺) ⊓ (x⁻ + y⁻) = 0 := by
    refine le_antisymm ?_ (le_inf hP hN)
    calc (x⁺ + y⁺) ⊓ (x⁻ + y⁻) ≤ x⁺ ⊓ (x⁻ + y⁻) + y⁺ ⊓ (x⁻ + y⁻) :=
          add_inf_le_of_nonneg (posPart_nonneg x) (posPart_nonneg y) hN
      _ ≤ (x⁺ ⊓ x⁻ + x⁺ ⊓ y⁻) + (y⁺ ⊓ x⁻ + y⁺ ⊓ y⁻) := by
          gcongr
          · rw [inf_comm, inf_comm x⁺ x⁻, inf_comm x⁺ y⁻]
            exact add_inf_le_of_nonneg (negPart_nonneg x) (negPart_nonneg y) (posPart_nonneg x)
          · rw [inf_comm, inf_comm y⁺ x⁻, inf_comm y⁺ y⁻]
            exact add_inf_le_of_nonneg (negPart_nonneg x) (negPart_nonneg y) (posPart_nonneg y)
      _ = 0 := by rw [hxx, hpn, inf_comm, hnp, hyy]; simp
  have hxy : x + y = (x⁺ + y⁺) - (x⁻ + y⁻) := by
    rw [show x + y = (x⁺ - x⁻) + (y⁺ - y⁻) by rw [posPart_sub_negPart, posPart_sub_negPart]]
    abel
  rw [hxy, abs_sub_of_inf_eq_zero hP hN hPN, ← posPart_add_negPart x, ← posPart_add_negPart y]
  abel

omit [IsOrderedAddMonoid E] in
theorem smul_sup_of_nonneg [IsOrderedAddMonoid E] {c : ℝ} (hc : 0 ≤ c) (a b : E) :
    c • (a ⊔ b) = c • a ⊔ c • b := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  refine le_antisymm ?_ (sup_le (smul_le_smul_of_nonneg' le_sup_left hc.le)
    (smul_le_smul_of_nonneg' le_sup_right hc.le))
  have h1 : a ⊔ b ≤ c⁻¹ • (c • a ⊔ c • b) := sup_le
    (by
      have := smul_le_smul_of_nonneg' (le_sup_left : c • a ≤ c • a ⊔ c • b) (inv_nonneg.2 hc.le)
      rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this)
    (by
      have := smul_le_smul_of_nonneg' (le_sup_right : c • b ≤ c • a ⊔ c • b) (inv_nonneg.2 hc.le)
      rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this)
  have := smul_le_smul_of_nonneg' h1 hc.le
  rwa [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at this

/-- `|c x| = |c| |x|`. -/
theorem abs_smul' (c : ℝ) (x : E) : |c • x| = |c| • |x| := by
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]
    show c • x ⊔ -(c • x) = c • (x ⊔ -x)
    rw [smul_sup_of_nonneg hc, smul_neg]
  · rw [abs_of_nonpos hc]
    have h := smul_sup_of_nonneg (neg_nonneg.2 hc) x (-x)
    show c • x ⊔ -(c • x) = (-c) • (x ⊔ -x)
    rw [h, neg_smul, smul_neg, neg_smul, neg_neg, sup_comm]

/-- For pairwise disjoint `v`, `|∑ αₙ vₙ| = ∑ |αₙ| |vₙ|`. -/
theorem abs_sum_smul_of_disjoint (v : ℕ → E) (hdis : Pairwise fun i j => LDisjoint (v i) (v j))
    (α : ℕ → ℝ) (N : ℕ) : |∑ n ∈ range N, α n • v n| = ∑ n ∈ range N, |α n| • |v n| := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h0 : 0 ≤ ∑ n ∈ range N, |α n| • |v n| :=
      sum_nonneg fun n _ => smul_nonneg_of_nonneg (abs_nonneg _) (abs_nonneg _)
    have hd : |∑ n ∈ range N, α n • v n| ⊓ |α N • v N| = 0 := by
      rw [ih, abs_smul']
      refine le_antisymm ?_ (le_inf h0 (smul_nonneg_of_nonneg (abs_nonneg _) (abs_nonneg _)))
      calc (∑ n ∈ range N, |α n| • |v n|) ⊓ (|α N| • |v N|)
          ≤ ∑ n ∈ range N, (|α n| • |v n|) ⊓ (|α N| • |v N|) :=
            sum_inf_le _ _ (fun n => smul_nonneg_of_nonneg (abs_nonneg _) (abs_nonneg _))
              (smul_nonneg_of_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = 0 := sum_eq_zero fun n hn => by
            have hne : n ≠ N := (mem_range.1 hn).ne
            have hdd : |v n| ⊓ |v N| = 0 := hdis hne
            set a := |α n|; set b := |α N|
            have ha := abs_nonneg (α n); have hb := abs_nonneg (α N)
            refine le_antisymm ?_ (le_inf (smul_nonneg_of_nonneg (abs_nonneg _) ha)
              (smul_nonneg_of_nonneg (abs_nonneg _) hb))
            calc a • |v n| ⊓ b • |v N| ≤ (a + b) • |v n| ⊓ (a + b) • |v N| :=
                  inf_le_inf (smul_le_smul_of_le' (abs_nonneg _) (by linarith))
                    (smul_le_smul_of_le' (abs_nonneg _) (by linarith))
              _ = (a + b) • (|v n| ⊓ |v N|) := by
                  rw [← neg_neg ((a + b) • |v n| ⊓ (a + b) • |v N|), neg_inf, ← smul_neg,
                    ← smul_neg, ← smul_sup_of_nonneg (by linarith), ← smul_neg, neg_sup, neg_neg,
                    neg_neg]
              _ = 0 := by rw [hdd, smul_zero]
    rw [sum_range_succ, sum_range_succ, abs_add_of_disjoint hd, ih, abs_smul']

/-! ### Lemma 2.27 -/

omit [HasSolidNorm E] [NormedSpace ℝ E] in
theorem norm_sum_of_lSpace (hL : IsLSpace E) {ι : Type*} (s : Finset ι) (w : ι → E)
    (hw : ∀ i, 0 ≤ w i) : ‖∑ i ∈ s, w i‖ = ∑ i ∈ s, ‖w i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, hL _ _ (hw a) (sum_nonneg fun i _ => hw i), ih]

omit [IsOrderedAddMonoid E] [HasSolidNorm E] [NormedSpace ℝ E] in
theorem inf_add_posPart_sub [IsOrderedAddMonoid E] (x u : E) : u ⊓ x + (x - u)⁺ = x := by
  rw [posPart_def, show (0 : E) = u - u from (sub_self u).symm, ← sup_sub, inf_comm,
    ← add_sub_assoc, inf_add_sup, add_sub_cancel_right]

omit [NormedSpace ℝ E] in
/-- **Thesis, Lemma 2.27.** In an L-space, a set `G` of mutually disjoint norm one elements in
`[-u, u] + ε ball` (`0 ≤ ε < 1`) has at most `‖u‖ / (1 - ε)` elements. -/
theorem thesis_lemma_2_27 (hL : IsLSpace E) {u : E} (hu : 0 ≤ u) {ε : ℝ} (G : Finset E)
    (hdis : ∀ v ∈ G, ∀ w ∈ G, v ≠ w → |v| ⊓ |w| = 0) (hnorm : ∀ v ∈ G, ‖v‖ = 1)
    (hF : ∀ v ∈ G, ∃ a b, v = a + b ∧ |a| ≤ u ∧ ‖b‖ ≤ ε) :
    (G.card : ℝ) * (1 - ε) ≤ ‖u‖ := by
  -- each `v` splits as `u ⊓ |v| + (|v| - u)⁺` with the second part of norm at most `ε`
  have hsplit : ∀ v ∈ G, ‖v‖ ≤ ‖u ⊓ |v|‖ + ε := by
    intro v hv
    obtain ⟨a, b, rfl, ha, hb⟩ := hF v hv
    have h1 : (|a + b| - u)⁺ ≤ |b| := by
      rw [posPart_def]
      refine sup_le ?_ (abs_nonneg b)
      have := abs_add_le a b
      rw [sub_le_iff_le_add]
      calc |a + b| ≤ |a| + |b| := this
        _ ≤ u + |b| := add_le_add ha le_rfl
        _ = |b| + u := add_comm _ _
    have h2 : ‖(|a + b| - u)⁺‖ ≤ ε :=
      (norm_le_of_nonneg_le (posPart_nonneg _) h1).trans (by rw [norm_abs_eq_norm]; exact hb)
    calc ‖a + b‖ = ‖|a + b|‖ := (norm_abs_eq_norm _).symm
      _ = ‖u ⊓ |a + b| + (|a + b| - u)⁺‖ := by rw [inf_add_posPart_sub]
      _ ≤ ‖u ⊓ |a + b|‖ + ‖(|a + b| - u)⁺‖ := norm_add_le _ _
      _ ≤ ‖u ⊓ |a + b|‖ + ε := by linarith
  -- the parts `u ⊓ |v|` are disjoint and below `u`
  have hsum : ∑ v ∈ G, ‖u ⊓ |v|‖ ≤ ‖u‖ := by
    rw [← norm_sum_of_lSpace hL G (fun v => u ⊓ |v|) fun v => le_inf hu (abs_nonneg v)]
    refine norm_le_of_nonneg_le (sum_nonneg fun v _ => le_inf hu (abs_nonneg v)) ?_
    refine sum_le_of_disjoint G _ (fun v => le_inf hu (abs_nonneg v)) (fun v hv w hw hvw => ?_)
      (fun v _ => inf_le_left) hu
    refine le_antisymm ?_ (le_inf (le_inf hu (abs_nonneg v)) (le_inf hu (abs_nonneg w)))
    exact (inf_le_inf inf_le_right inf_le_right).trans (hdis v hv w hw hvw).le
  have : (G.card : ℝ) ≤ ‖u‖ + G.card * ε := by
    calc (G.card : ℝ) = ∑ v ∈ G, ‖v‖ := by rw [sum_congr rfl hnorm]; simp
      _ ≤ ∑ v ∈ G, (‖u ⊓ |v|‖ + ε) := sum_le_sum hsplit
      _ = ∑ v ∈ G, ‖u ⊓ |v|‖ + G.card * ε := by rw [sum_add_distrib]; simp
      _ ≤ ‖u‖ + G.card * ε := by linarith
  linarith

/-! ### Lemma 2.31 -/

/-- **Definition 2.30.** An `ℓ¹`-basic sequence. -/
def IsL1Basic (v : ℕ → E) : Prop :=
  ∃ c > 0, ∃ C, ∀ (N : ℕ) (α : ℕ → ℝ),
    c * ∑ n ∈ range N, |α n| ≤ ‖∑ n ∈ range N, α n • v n‖ ∧
      ‖∑ n ∈ range N, α n • v n‖ ≤ C * ∑ n ∈ range N, |α n|

/-- **Thesis, Lemma 2.31.** A norm bounded disjoint sequence in a Banach lattice is weakly
convergent or has an `ℓ¹`-basic subsequence. -/
theorem thesis_lemma_2_31 (u : ℕ → E) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C)
    (hdis : Pairwise fun i j => LDisjoint (u i) (u j)) :
    (∃ y : E, ∀ φ : StrongDual ℝ E, Tendsto (fun n => φ (u n)) atTop (𝓝 (φ y))) ∨
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ IsL1Basic (u ∘ σ) := by
  by_cases hw : ∀ φ : StrongDual ℝ E, Tendsto (fun n => φ (u n)) atTop (𝓝 0)
  · exact Or.inl ⟨0, fun φ => by simpa using hw φ⟩
  right
  push Not at hw
  obtain ⟨φ, hφ⟩ := hw
  obtain ⟨ε, hε, Ψ, -, σ, hσ, hge⟩ := exists_subseq_ge φ u hφ
  obtain ⟨g, h, hg, hh, rfl⟩ := exists_pos_sub Ψ
  set G := g + h
  have hG : IsPosFun G := fun x hx => add_nonneg (hg x hx) (hh x hx)
  -- `ε ≤ G |u (σ k)|`
  have hGu : ∀ k, ε ≤ G |u (σ k)| := by
    intro k
    have h1 := hge k
    simp only [sub_apply] at h1
    have h2 := (hg.le_abs (u (σ k)))
    have h3 := (hh.le_abs (u (σ k)))
    rw [abs_le] at h2 h3
    show ε ≤ g |u (σ k)| + h |u (σ k)|
    linarith [h2.2, h3.1]
  have hdis' : Pairwise fun i j => LDisjoint ((u ∘ σ) i) ((u ∘ σ) j) :=
    fun i j hij => hdis (hσ.injective.ne hij)
  refine ⟨σ, hσ, ε / (‖G‖ + 1), by positivity, max C 0, fun N α => ⟨?_, ?_⟩⟩
  · -- lower estimate through the positive functional `G`
    set x := ∑ n ∈ range N, α n • (u ∘ σ) n
    have habs := abs_sum_smul_of_disjoint (u ∘ σ) hdis' α N
    have hGx : ε * ∑ n ∈ range N, |α n| ≤ G |x| := by
      rw [habs, map_sum, mul_sum]
      refine sum_le_sum fun n _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hGu n) (abs_nonneg _)
    have hGn : G |x| ≤ ‖G‖ * ‖x‖ := by
      calc G |x| ≤ ‖G |x|‖ := Real.le_norm_self _
        _ ≤ ‖G‖ * ‖|x|‖ := G.le_opNorm _
        _ = ‖G‖ * ‖x‖ := by rw [norm_abs_eq_norm]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg x, norm_nonneg G]
  · calc ‖∑ n ∈ range N, α n • (u ∘ σ) n‖ ≤ ∑ n ∈ range N, ‖α n • (u ∘ σ) n‖ := norm_sum_le _ _
      _ = ∑ n ∈ range N, |α n| * ‖u (σ n)‖ := by
          refine sum_congr rfl fun n _ => ?_
          rw [norm_smul, Real.norm_eq_abs]; rfl
      _ ≤ ∑ n ∈ range N, |α n| * max C 0 :=
          sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ((hC _).trans (le_max_left _ _))
            (abs_nonneg _)
      _ = max C 0 * ∑ n ∈ range N, |α n| := by rw [← sum_mul, mul_comm]

end GM
