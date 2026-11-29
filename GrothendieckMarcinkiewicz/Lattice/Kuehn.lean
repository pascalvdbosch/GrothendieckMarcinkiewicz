import GrothendieckMarcinkiewicz.Lattice.KuehnLemmas
import GrothendieckMarcinkiewicz.Lattice.BandProj
import GrothendieckMarcinkiewicz.Imported.Lattice

/-!
# Kühn's theorem (thesis Theorem 2.21)

**Thesis, Theorem 2.21** (Kühn, *Schwache Konvergenz in Banachverbänden*, Arch. Math. 35 (1980),
Proposition 1; Meyer-Nieberg, Theorem 5.3.13). A Banach lattice `E` with the countable
interpolation property whose dual has order continuous norm is Grothendieck as soon as weak* null
sequences of positive pairwise disjoint functionals are weakly null.

The thesis gives no proof. The proof here works in the bidual `E'' = (E')'`, a Banach lattice
(`LDual (LDual E)`), with `j x ∈ E''` the evaluation at `x ∈ E`. Let `fₙ → 0` weak* and
`0 ≤ Ψ ∈ E''`.

1. **Order density** (`exists_posPart_sub_jj_lt`, from order continuity of `E'`): for `G ≥ 0`
   in `E'`, `(Ψ - j x)⁺ (G)` is arbitrarily small for suitable `x ≥ 0`. Otherwise one builds a
   decreasing sequence `p_k ≤ G` with `p_{k+1}` small on a norming vector of `p_k` while all
   `(Ψ - j x)⁺ (p_k)` stay large; order continuity forces `‖p_k‖ → 0`, a contradiction. The step
   uses `n • ((Ψ - n j y)⁺ ⊓ j y) ≤ Ψ` and the Riesz–Kantorovich formula in `E''`.
2. **Uniform tails** (`exists_uniform_tail`): for some `x ≥ 0`, `(Ψ - j x)⁺ (|fₙ|) ≤ ε` for all
   `n`. Otherwise there are `g_k ∈ [0, |f_{n_k}|]` with `Ψ(g_k) > ε`, almost disjoint from the
   previous ones for `Ψ` (by step 1), and the Dunford–Pettis disjointification
   `d_k = (g_k - 4ᵏ Σ_{j<k} g_j - Σ_{j>k} 4⁻ʲ g_j)⁺` gives disjoint positive `d_k ≤ |f_{n_k}|` with
   `Ψ(d_k) ≥ ε/2`. They are weak* null (`tendsto_zero_of_disjoint_le_abs`), hence weakly null by
   the hypothesis: a contradiction.
3. **Conclusion**: `Ψ = Ψ ⊓ j x + (Ψ - j x)⁺`; the first part is dominated by `|·|(x)`, so it is
   null along `fₙ` by Dodds' theorem (`tendsto_of_le_mul_abs_apply`), and the second is `≤ ε`
   on `fₙ`.
-/

open Filter Topology Set

namespace GM

/-! ### Lattice facts -/

section LatticeFacts

variable {L : Type*} [NormedAddCommGroup L] [Lattice L] [IsOrderedAddMonoid L] [HasSolidNorm L]
  [NormedSpace ℝ L]

omit [HasSolidNorm L] [NormedSpace ℝ L] in
theorem inf_nsmul_eq_zero {a b : L} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ⊓ b = 0) (n : ℕ) :
    a ⊓ (n • b) = 0 := by
  induction n with
  | zero => rw [zero_nsmul]; exact inf_eq_right.2 ha
  | succ n ih =>
    refine le_antisymm ?_ (le_inf ha (nsmul_nonneg hb _))
    rw [succ_nsmul, inf_comm]
    calc (n • b + b) ⊓ a ≤ (n • b) ⊓ a + b ⊓ a :=
          add_inf_le_of_nonneg (nsmul_nonneg hb _) hb ha
      _ = 0 := by rw [inf_comm, ih, inf_comm, h, add_zero]

omit [HasSolidNorm L] [NormedSpace ℝ L] in
/-- `n • ((A - n • B)⁺ ⊓ B) ≤ A` for `A, B ≥ 0`. -/
theorem nsmul_posPart_inf_le {A B : L} (hA : 0 ≤ A) (hB : 0 ≤ B) (n : ℕ) :
    n • ((A - n • B)⁺ ⊓ B) ≤ A := by
  set t := A - n • B
  set D := t⁺ ⊓ B
  have hD0 : 0 ≤ D := le_inf (posPart_nonneg _) hB
  have hDt : D ⊓ t⁻ = 0 :=
    le_antisymm ((inf_le_inf_right _ inf_le_left).trans (posPart_inf_negPart_eq_zero t).le)
      (le_inf hD0 (negPart_nonneg _))
  have hnD : t⁻ ⊓ (n • D) = 0 := inf_nsmul_eq_zero (negPart_nonneg _) hD0 (by rw [inf_comm]; exact hDt) n
  have hnB : n • D ≤ n • B := nsmul_le_nsmul_right inf_le_right n
  have htneg : t⁻ ≤ n • B := by
    rw [show t⁻ = (n • B - A)⁺ by rw [← posPart_neg, neg_sub]]
    exact sup_le (sub_le_self _ hA) (nsmul_nonneg hB _)
  have hsum : n • D + t⁻ ≤ n • B + t⁺ := by
    have := add_le_of_inf_eq_zero (by rw [inf_comm]; exact hnD)
      (hnB.trans (le_add_of_nonneg_right (posPart_nonneg t)))
      (htneg.trans (le_add_of_nonneg_right (posPart_nonneg t)))
    exact this
  have : n • D ≤ n • B + (t⁺ - t⁻) := by
    rw [add_sub_assoc'] ; exact le_sub_iff_add_le.2 hsum
  rwa [posPart_sub_negPart, add_sub_cancel] at this

omit [HasSolidNorm L] [NormedSpace ℝ L] in
theorem posPart_sub_le_posPart_sub {z T : L} (hT : 0 ≤ T) : z⁺ - T ≤ (z - T)⁺ := by
  rw [sub_le_iff_le_add]
  refine sup_le ?_ ?_
  · calc z = z - T + T := (sub_add_cancel z T).symm
      _ ≤ (z - T)⁺ + T := add_le_add_left (le_posPart _) T
  · exact add_nonneg (posPart_nonneg _) hT

end LatticeFacts

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

/-! ### Positive parts of functionals -/

namespace LDual

variable {F : Type*} [NormedAddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]
  [NormedSpace ℝ F]

theorem posPart_eq_pos (φ : LDual F) : φ⁺ = pos φ := by
  rw [posPart_def, sup_def, sub_zero, zero_add]

theorem posPart_apply_le (φ : LDual F) {x : F} (hx : 0 ≤ x) {B : ℝ}
    (h : ∀ y, 0 ≤ y → y ≤ x → φ y ≤ B) : φ⁺ x ≤ B := by
  rw [posPart_eq_pos]; exact pos_apply_le φ hx h

theorem le_posPart_apply (φ : LDual F) {x y : F} (hy : 0 ≤ y) (hyx : y ≤ x) : φ y ≤ φ⁺ x := by
  rw [posPart_eq_pos]; exact le_pos_apply φ hy hyx

theorem exists_lt_posPart_apply (φ : LDual F) {x : F} (hx : 0 ≤ x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y, 0 ≤ y ∧ y ≤ x ∧ φ⁺ x - δ < φ y := by
  by_contra h
  push Not at h
  have := posPart_apply_le φ hx (B := φ⁺ x - δ) h
  linarith

theorem posPart_smul {c : ℝ} (hc : 0 ≤ c) (φ : LDual F) : (c • φ)⁺ = c • φ⁺ := by
  refine ext_of_nonneg fun x hx => le_antisymm ?_ ?_
  · refine posPart_apply_le _ hx fun y hy hyx => ?_
    rw [smul_apply, smul_apply]
    exact mul_le_mul_of_nonneg_left (le_posPart_apply φ hy hyx) hc
  · rw [smul_apply]
    rcases hc.lt_or_eq with hc | rfl
    · rw [← le_div_iff₀' hc]
      refine posPart_apply_le _ hx fun y hy hyx => ?_
      rw [le_div_iff₀' hc]
      have := le_posPart_apply (c • φ) hy hyx
      rwa [smul_apply] at this
    · rw [zero_mul]
      exact apply_nonneg (posPart_nonneg _) hx

theorem posPart_inf_smul_negPart {c : ℝ} (hc : 0 ≤ c) (X : LDual F) : X⁺ ⊓ (c • X⁻) = 0 := by
  have hn : c • X⁻ ≤ (⌈c⌉₊ : ℕ) • X⁻ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact smul_le_smul_of_le' (negPart_nonneg X) (Nat.le_ceil c)
  refine le_antisymm ?_ (le_inf (posPart_nonneg _) (smul_nonneg_of_nonneg (negPart_nonneg X) hc))
  calc X⁺ ⊓ (c • X⁻) ≤ X⁺ ⊓ ((⌈c⌉₊ : ℕ) • X⁻) := inf_le_inf_left _ hn
    _ = 0 := inf_nsmul_eq_zero (posPart_nonneg _) (negPart_nonneg _)
        (posPart_inf_negPart_eq_zero X) _

end LDual

/-! ### The canonical embedding into the bidual lattice -/

/-- Evaluation at `x`, as an element of the bidual Banach lattice. -/
noncomputable def jj (x : E) : LDual (LDual E) :=
  LDual.ofDual (LinearMap.mkContinuous
    { toFun := fun g : LDual E => g x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } ‖x‖ fun g => by
        show ‖g x‖ ≤ ‖x‖ * ‖g‖
        rw [mul_comm]; exact (LDual.toDual g).le_opNorm x)

@[simp] theorem jj_apply (x : E) (g : LDual E) : jj x g = g x := rfl

theorem jj_nonneg {x : E} (hx : 0 ≤ x) : 0 ≤ jj x :=
  LDual.le_def.2 fun g hg => by
    rw [LDual.zero_apply, jj_apply]; exact LDual.apply_nonneg hg hx

theorem jj_nsmul (n : ℕ) (x : E) : jj (n • x) = n • jj x :=
  LDual.ext fun g => by
    rw [jj_apply, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ n (jj x), LDual.smul_apply, jj_apply,
      nsmul_eq_mul]

theorem posPart_sub_jj_anti {Ψ : LDual (LDual E)} {x x' : E} (h : x ≤ x') {p : LDual E}
    (hp : 0 ≤ p) : (Ψ - jj x')⁺ p ≤ (Ψ - jj x)⁺ p :=
  LDual.posPart_apply_le _ hp fun y hy hyp => by
    refine le_trans ?_ (LDual.le_posPart_apply _ hy hyp)
    simp only [LDual.sub_apply, jj_apply]
    linarith [LDual.apply_mono hy h]

/-! ### Step 1: order density of `E` in `E''` -/

/-- Every `(Ψ - j x)⁺` is at least `θ` at `p`. -/
def BigAt (Ψ : LDual (LDual E)) (p : LDual E) (θ : ℝ) : Prop :=
  ∀ x : E, 0 ≤ x → θ ≤ (Ψ - jj x)⁺ p

theorem bigAt_step {Ψ : LDual (LDual E)} (hΨ : 0 ≤ Ψ) {p : LDual E} (hp : 0 ≤ p) {θ : ℝ}
    (hbig : BigAt Ψ p θ) {y : E} (hy : 0 ≤ y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q, 0 ≤ q ∧ q ≤ p ∧ q y ≤ δ ∧ BigAt Ψ q (θ - δ) := by
  have hΨp : 0 ≤ Ψ p := LDual.apply_nonneg hΨ hp
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 * Ψ p / δ < n := exists_nat_gt _
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  set s := (Ψ - jj (n • y))⁺
  set U := s ⊓ jj y
  have hU : (n : ℝ) * U p ≤ Ψ p := by
    have h1 := nsmul_posPart_inf_le hΨ (jj_nonneg hy) n
    rw [← jj_nsmul] at h1
    have := (LDual.le_def.1 h1) p hp
    rwa [← Nat.cast_smul_eq_nsmul ℝ, LDual.smul_apply] at this
  have hUp : U p < δ / 2 := by
    have h2 : 2 * Ψ p < n * δ := by rwa [div_lt_iff₀ hδ] at hn
    nlinarith
  have hUdef : U p = s p - (s - jj y)⁺ p := by
    rw [show U = s - (s - jj y)⁺ from inf_eq_sub_posPart_sub s (jj y), LDual.sub_apply]
  obtain ⟨r, hr0, hrp, hr⟩ := LDual.exists_lt_posPart_apply (s - jj y) hp (half_pos hδ)
  simp only [LDual.sub_apply, jj_apply] at hr
  have hsr : s r ≤ s p := LDual.apply_mono (posPart_nonneg _) hrp
  have hsr' : 0 ≤ s (p - r) := LDual.apply_nonneg (posPart_nonneg _) (sub_nonneg.2 hrp)
  have hry : 0 ≤ r y := LDual.apply_nonneg hr0 hy
  rw [map_sub] at hsr'
  refine ⟨r, hr0, hrp, by linarith, fun x hx => ?_⟩
  have h1 := hbig (x + n • y) (add_nonneg hx (nsmul_nonneg hy n))
  have h2 : (Ψ - jj (x + n • y))⁺ (p - r) ≤ s (p - r) :=
    posPart_sub_jj_anti (le_add_of_nonneg_left hx) (sub_nonneg.2 hrp)
  have h4 : (Ψ - jj (x + n • y))⁺ r ≤ (Ψ - jj x)⁺ r :=
    posPart_sub_jj_anti (le_add_of_nonneg_right (nsmul_nonneg hy n)) hr0
  rw [map_sub, map_sub] at h2
  linarith

/-- **Order density.** If the dual has order continuous norm, then for `0 ≤ Ψ ∈ E''` and
`0 ≤ G ∈ E'`, `(Ψ - j x)⁺ (G)` is arbitrarily small for suitable `x ≥ 0`. -/
theorem exists_posPart_sub_jj_lt [CompleteSpace E] (hOC : DualOrderContinuous E)
    {Ψ : LDual (LDual E)} (hΨ : 0 ≤ Ψ) {G : LDual E} (hG : 0 ≤ G) {η : ℝ} (hη : 0 < η) :
    ∃ x : E, 0 ≤ x ∧ (Ψ - jj x)⁺ G < η := by
  by_contra hcon
  push Not at hcon
  -- norming vectors
  have hnorming : ∀ p : LDual E, ∃ y : E, 0 ≤ y ∧ ‖y‖ ≤ 1 ∧ (0 ≤ p → ‖p‖ ≤ 2 * p y) := by
    intro p
    by_cases hp0 : p = 0
    · exact ⟨0, le_rfl, by simp, fun _ => by simp [hp0]⟩
    have hpn : 0 < ‖p‖ := norm_pos_iff.2 hp0
    obtain ⟨z, hz1, hz⟩ : ∃ z : E, ‖z‖ ≤ 1 ∧ ‖p‖ / 2 < |p z| := by
      by_contra h
      push Not at h
      have : ‖LDual.toDual p‖ ≤ ‖p‖ / 2 :=
        (LDual.toDual p).opNorm_le_of_unit_norm (by positivity) fun z hz => by
          rw [Real.norm_eq_abs]; exact h z hz.le
      rw [LDual.norm_toDual] at this
      linarith
    refine ⟨|z|, abs_nonneg _, by rwa [norm_abs_eq_norm], fun hp => ?_⟩
    have := (show IsPosFun (LDual.toDual p) from hp).le_abs z
    simp only [LDual.toDual_apply] at this
    linarith
  choose yv hyv0 hyv1 hyvn using hnorming
  set θ : ℕ → ℝ := fun k => η / 2 + η / 2 ^ (k + 1)
  set δ : ℕ → ℝ := fun k => η / 2 ^ (k + 2)
  have hδ : ∀ k, 0 < δ k := fun k => by positivity
  have hθ : ∀ k, θ k - δ k = θ (k + 1) := fun k => by
    simp only [θ, δ, pow_succ]; field_simp; ring
  have hθ2 : ∀ k, η / 2 ≤ θ k := fun k => le_add_of_nonneg_right (by positivity)
  have hstep : ∀ (k : ℕ) (p : LDual E), ∃ q : LDual E, 0 ≤ p → BigAt Ψ p (θ k) →
      0 ≤ q ∧ q ≤ p ∧ q (yv p) ≤ δ k ∧ BigAt Ψ q (θ (k + 1)) := by
    intro k p
    by_cases h : 0 ≤ p ∧ BigAt Ψ p (θ k)
    · obtain ⟨q, hq0, hqp, hqy, hqb⟩ := bigAt_step hΨ h.1 h.2 (hyv0 p) (hδ k)
      exact ⟨q, fun _ _ => ⟨hq0, hqp, hqy, by rw [← hθ k]; exact hqb⟩⟩
    · exact ⟨p, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Q hQ using hstep
  set p : ℕ → LDual E := fun k => Nat.rec G (fun k pk => Q k pk) k
  have hps : ∀ k, p (k + 1) = Q k (p k) := fun k => rfl
  have hinv : ∀ k, 0 ≤ p k ∧ BigAt Ψ (p k) (θ k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨hG, fun x hx => ?_⟩
      have : θ 0 = η := by simp only [θ]; ring
      rw [this]; exact hcon x hx
    | succ k ih =>
      obtain ⟨h0, -, -, hb⟩ := hQ k (p k) ih.1 ih.2
      rw [hps]; exact ⟨h0, hb⟩
  have hprop : ∀ k, p (k + 1) ≤ p k ∧ p (k + 1) (yv (p k)) ≤ δ k := fun k => by
    obtain ⟨-, h1, h2, -⟩ := hQ k (p k) (hinv k).1 (hinv k).2
    rw [hps]; exact ⟨h1, h2⟩
  -- the pointwise limit
  have hanti : ∀ x, 0 ≤ x → Antitone fun k => p k x := fun x hx =>
    antitone_nat_of_succ_le fun k => (LDual.le_def.1 (hprop k).1) x hx
  have hconv : ∀ x, 0 ≤ x → Tendsto (fun k => p k x) atTop (𝓝 (⨅ k, p k x)) := fun x hx =>
    tendsto_atTop_ciInf (hanti x hx) ⟨0, by
      rintro _ ⟨k, rfl⟩; exact LDual.apply_nonneg (hinv k).1 hx⟩
  set lim : E → ℝ := fun x => (⨅ k, p k x⁺) - ⨅ k, p k x⁻
  have hlim : ∀ x, Tendsto (fun k => p k x) atTop (𝓝 (lim x)) := fun x => by
    have := (hconv _ (posPart_nonneg x)).sub (hconv _ (negPart_nonneg x))
    simpa [← map_sub, posPart_sub_negPart] using this
  set P : StrongDual ℝ E := continuousLinearMapOfTendsto (fun k => LDual.toDual (p k))
    (tendsto_pi_nhds.2 hlim)
  have hP : ∀ x, P x = lim x := fun x => rfl
  have hPle : ∀ k x, 0 ≤ x → P x ≤ p k x := fun k x hx => by
    rw [hP]; exact (hanti x hx).le_of_tendsto (hlim x) k
  set D : ℕ → StrongDual ℝ E := fun k => LDual.toDual (p k) - P
  have hD : Tendsto (fun k => ‖D k‖) atTop (𝓝 0) := by
    refine hOC D (fun k x hx => ?_) (fun k x hx => ?_) (fun x hx => ?_)
    · simp only [D, sub_apply, LDual.toDual_apply, sub_nonneg]
      exact hPle k x hx
    · simp only [D, sub_apply, LDual.toDual_apply]
      linarith [(LDual.le_def.1 (hprop k).1) x hx]
    · simp only [D, sub_apply, LDual.toDual_apply]
      have := (hlim x).sub_const (P x)
      rwa [hP, sub_self] at this
  -- `‖p k‖ → 0`
  have hpk : ∀ k, ‖p k‖ ≤ 2 * (δ k + ‖D k‖) := fun k => by
    have h1 := hyvn (p k) (hinv k).1
    have h2 : p k (yv (p k)) = P (yv (p k)) + D k (yv (p k)) := by
      simp only [D, sub_apply, LDual.toDual_apply]; ring
    have h3 : P (yv (p k)) ≤ δ k := (hPle (k + 1) _ (hyv0 _)).trans (hprop k).2
    have h4 : D k (yv (p k)) ≤ ‖D k‖ := by
      calc D k (yv (p k)) ≤ ‖D k (yv (p k))‖ := Real.le_norm_self _
        _ ≤ ‖D k‖ * ‖yv (p k)‖ := (D k).le_opNorm _
        _ ≤ ‖D k‖ * 1 := by gcongr; exact hyv1 _
        _ = ‖D k‖ := mul_one _
    linarith
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have : Tendsto (fun k : ℕ => η / 4 * (1 / 2) ^ k) atTop (𝓝 (η / 4 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at this
    refine this.congr fun k => ?_
    simp only [δ, pow_add, one_div, inv_pow]; field_simp; norm_num
  have hpk0 : Tendsto (fun k => ‖p k‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => norm_nonneg _) hpk ?_
    simpa using (hδlim.add hD).const_mul 2
  -- contradiction: `η/2 ≤ θ k ≤ (Ψ - j 0)⁺ (p k) ≤ Ψ (p k) ≤ ‖Ψ‖ ‖p k‖`
  have hbound : ∀ k, η / 2 ≤ ‖Ψ‖ * ‖p k‖ := fun k => by
    have h1 := (hinv k).2 (0 : E) le_rfl
    have h2 : (Ψ - jj (0 : E))⁺ (p k) ≤ Ψ (p k) :=
      LDual.posPart_apply_le _ (hinv k).1 fun y hy hyp => by
        simp only [LDual.sub_apply, jj_apply, map_zero, sub_zero]
        exact LDual.apply_mono hΨ hyp
    have h3 : Ψ (p k) ≤ ‖Ψ‖ * ‖p k‖ :=
      (Real.le_norm_self _).trans ((LDual.toDual Ψ).le_opNorm _)
    linarith [hθ2 k]
  have hlim0 : Tendsto (fun k => ‖Ψ‖ * ‖p k‖) atTop (𝓝 0) := by
    simpa using hpk0.const_mul ‖Ψ‖
  obtain ⟨k, hk⟩ := (hlim0.eventually (gt_mem_nhds (half_pos hη))).exists
  linarith [hbound k]

/-! ### Step 2: uniform tails along a weak* null sequence -/

variable (E) in
/-- The hypothesis of Kühn's theorem: weak* null sequences of positive pairwise disjoint
functionals are weakly null. -/
def DisjointPosGrothendieck : Prop :=
  ∀ f : ℕ → StrongDual ℝ E, (∀ n, IsPosFun (f n)) →
    Pairwise (fun i j => FDisjoint (f i) (f j)) →
    (∀ x, Tendsto (fun n => f n x) atTop (𝓝 0)) →
    ∀ Φ : StrongDual ℝ (StrongDual ℝ E), Tendsto (fun n => Φ (f n)) atTop (𝓝 0)

theorem exists_uniform_tail [CompleteSpace E] (hCI : CountableInterpolation E)
    (hOC : DualOrderContinuous E) (hH : DisjointPosGrothendieck E) {f : ℕ → StrongDual ℝ E}
    {M : ℝ} (hM : ∀ n, ‖f n‖ ≤ M) (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 0))
    {Ψ : LDual (LDual E)} (hΨ : 0 ≤ Ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : E, 0 ≤ x ∧ ∀ n, (Ψ - jj x)⁺ |LDual.ofDual (f n)| ≤ ε := by
  by_contra hcon
  push Not at hcon
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hpick : ∀ x : E, 0 ≤ x → ∃ (n : ℕ) (g : LDual E), 0 ≤ g ∧ g ≤ |LDual.ofDual (f n)| ∧
      ε < Ψ g - g x := by
    intro x hx
    obtain ⟨n, hn⟩ := hcon x hx
    obtain ⟨g, hg0, hgle, hg⟩ := LDual.exists_lt_posPart_apply (Ψ - jj x) (abs_nonneg _)
      (sub_pos.2 hn)
    simp only [LDual.sub_apply, jj_apply] at hg
    exact ⟨n, g, hg0, hgle, by linarith⟩
  set τ : ℕ → ℝ := fun k => ε / (8 * 2 ^ k)
  have hτ : ∀ k, 0 < τ k := fun k => by positivity
  have hτle : ∀ k, τ k ≤ ε / 8 := fun k =>
    div_le_div_of_nonneg_left hε.le (by norm_num) (by
      have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      linarith)
  have hQ : ∀ (G : LDual E) (k : ℕ), ∃ x : E, 0 ≤ x ∧
      (0 ≤ G → (Ψ - jj x)⁺ (((4 : ℝ) ^ k) • G) < τ k) := by
    intro G k
    by_cases hG : 0 ≤ G
    · have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ k := pow_nonneg (by norm_num) k
      obtain ⟨x, hx, h⟩ := exists_posPart_sub_jj_lt hOC hΨ (smul_nonneg_of_nonneg hG h4) (hτ k)
      exact ⟨x, hx, fun _ => h⟩
    · exact ⟨0, le_refl (0 : E), fun h => absurd h hG⟩
  choose xQ hxQ0 hxQ using hQ
  have hm : ∀ k, ∃ m : ℕ, ‖Ψ‖ * M < m * τ k := fun k => by
    obtain ⟨m, hm⟩ := exists_nat_gt (‖Ψ‖ * M / τ k)
    exact ⟨m, by rwa [div_lt_iff₀ (hτ k)] at hm⟩
  choose m hm using hm
  have hstep : ∀ (G : LDual E) (k : ℕ), ∃ (n : ℕ) (g : LDual E), 0 ≤ g ∧
      g ≤ |LDual.ofDual (f n)| ∧ ε < Ψ g - g (m k • xQ G k) :=
    fun G k => hpick _ (nsmul_nonneg (hxQ0 G k) _)
  choose nS gS hgS0 hgSle hgS using hstep
  set Gs : ℕ → LDual E := fun k => Nat.rec 0 (fun k Gk => Gk + gS Gk k) k
  set g : ℕ → LDual E := fun k => gS (Gs k) k
  set nn : ℕ → ℕ := fun k => nS (Gs k) k
  have hGsucc : ∀ k, Gs (k + 1) = Gs k + g k := fun k => rfl
  have hGs : ∀ k, Gs k = ∑ j ∈ Finset.range k, g j := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [hGsucc, ih, Finset.sum_range_succ]
  have hg0 : ∀ k, 0 ≤ g k := fun k => hgS0 _ _
  have hgle : ∀ k, g k ≤ |LDual.ofDual (f (nn k))| := fun k => hgSle _ _
  have hgnorm : ∀ k, ‖g k‖ ≤ M := fun k =>
    (norm_le_of_nonneg_le (hg0 k) (hgle k)).trans (by rw [LDual.norm_abs]; exact hM _)
  have hGs0 : ∀ k, 0 ≤ Gs k := fun k => by
    rw [hGs]; exact Finset.sum_nonneg fun j _ => hg0 j
  set x' : ℕ → E := fun k => xQ (Gs k) k
  have hx'0 : ∀ k, 0 ≤ x' k := fun k => hxQ0 _ _
  have hΨle : ∀ h : LDual E, Ψ h ≤ ‖Ψ‖ * ‖h‖ := fun h =>
    (Real.le_norm_self _).trans ((LDual.toDual Ψ).le_opNorm _)
  have hsmall : ∀ k, g k (x' k) < τ k := fun k => by
    have h1 := hgS (Gs k) k
    rw [map_nsmul, nsmul_eq_mul] at h1
    have h2 : Ψ (g k) ≤ ‖Ψ‖ * M :=
      (hΨle _).trans (mul_le_mul_of_nonneg_left (hgnorm k) (norm_nonneg _))
    have h3 := hm k
    have hmpos : (0 : ℝ) < m k := by
      by_contra h0
      push Not at h0
      have : (m k : ℝ) * τ k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (hτ k).le
      nlinarith [norm_nonneg Ψ]
    have h4 : (m k : ℝ) * g k (x' k) < m k * τ k := by
      show (m k : ℝ) * g k (xQ (Gs k) k) < _
      linarith
    exact lt_of_mul_lt_mul_left h4 hmpos.le
  have hΨg : ∀ k, ε < Ψ (g k) := fun k => by
    have h1 := hgS (Gs k) k
    have h2 := LDual.apply_nonneg (hg0 k) (nsmul_nonneg (hxQ0 (Gs k) k) (m k))
    linarith
  set H : ℕ → LDual E := fun k => ((4 : ℝ) ^ k) • Gs k
  have hH0 : ∀ k, 0 ≤ H k := fun k => smul_nonneg_of_nonneg (hGs0 k) (by positivity)
  have hoverlap : ∀ k, Ψ (g k ⊓ H k) ≤ 2 * τ k := fun k => by
    set a := g k
    set y := x' k
    have hsplit : Ψ = Ψ ⊓ jj y + (Ψ - jj y)⁺ := by
      rw [inf_eq_sub_posPart_sub, sub_add_cancel]
    have h1 : (Ψ ⊓ jj y) (a ⊓ H k) ≤ a y := by
      have := (LDual.le_def.1 (inf_le_right : Ψ ⊓ jj y ≤ jj y)) _ (le_inf (hg0 k) (hH0 k))
      rw [jj_apply] at this
      exact this.trans ((LDual.le_def.1 (inf_le_left : a ⊓ H k ≤ a)) y (hx'0 k))
    have h2 : (Ψ - jj y)⁺ (a ⊓ H k) ≤ (Ψ - jj y)⁺ (H k) :=
      LDual.apply_mono (posPart_nonneg _) inf_le_right
    have h3 : (Ψ - jj y)⁺ (H k) < τ k := hxQ (Gs k) k (hGs0 k)
    have h4 := hsmall k
    calc Ψ (a ⊓ H k) = (Ψ ⊓ jj y) (a ⊓ H k) + (Ψ - jj y)⁺ (a ⊓ H k) := by
          conv_lhs => rw [hsplit]
          rfl
      _ ≤ 2 * τ k := by linarith
  -- tails `T k = Σ_{j > k} 4⁻ʲ g j`
  set c : ℕ → ℕ → ℝ := fun k j => if k < j then ((4 : ℝ) ^ j)⁻¹ else 0
  have hc0 : ∀ k j, 0 ≤ c k j := fun k j => by
    simp only [c]; split_ifs <;> positivity
  have hcb : ∀ k j, ‖c k j • g j‖ ≤ (1 / 2) ^ k * M * (1 / 2) ^ j := fun k j => by
    rw [norm_smul, Real.norm_of_nonneg (hc0 k j)]
    simp only [c]
    split_ifs with hkj
    · have h4 : ((4 : ℝ) ^ j)⁻¹ ≤ (1 / 2) ^ k * (1 / 2) ^ j := by
        rw [show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num, mul_inv, one_div,
          inv_pow, inv_pow]
        have : ((2 : ℝ) ^ j)⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hkj.le)
        exact mul_le_mul_of_nonneg_right this (by positivity)
      calc ((4 : ℝ) ^ j)⁻¹ * ‖g j‖ ≤ (1 / 2) ^ k * (1 / 2) ^ j * M :=
            mul_le_mul h4 (hgnorm j) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [zero_mul]; positivity
  have hsummable : ∀ k, Summable fun j => c k j • g j := fun k =>
    Summable.of_norm_bounded ((summable_geometric_two).mul_left ((1 / 2) ^ k * M)) (hcb k)
  set T : ℕ → LDual E := fun k => ∑' j, c k j • g j
  have hTapply : ∀ k x, HasSum (fun j => c k j * g j x) (T k x) := fun k x =>
    (hsummable k).hasSum.mapL (ContinuousLinearMap.apply ℝ ℝ x)
  have hT0 : ∀ k, 0 ≤ T k := fun k => LDual.le_def.2 fun x hx => by
    rw [LDual.zero_apply]
    exact (hTapply k x).nonneg fun j => mul_nonneg (hc0 k j) (LDual.apply_nonneg (hg0 j) hx)
  have hTge : ∀ k j, k < j → ((4 : ℝ) ^ j)⁻¹ • g j ≤ T k := fun k j hkj =>
    LDual.le_def.2 fun x hx => by
      rw [LDual.smul_apply]
      have := (hTapply k x).summable.le_tsum j fun i _ =>
        mul_nonneg (hc0 k i) (LDual.apply_nonneg (hg0 i) hx)
      rw [(hTapply k x).tsum_eq] at this
      simpa [c, hkj] using this
  have hTnorm : ∀ k, ‖T k‖ ≤ 2 * M * (1 / 2) ^ k := fun k => by
    calc ‖T k‖ ≤ ∑' j, (1 / 2) ^ k * M * (1 / 2) ^ j :=
          tsum_of_norm_bounded ((summable_geometric_two).mul_left _).hasSum (hcb k)
      _ = (1 / 2) ^ k * M * 2 := by rw [tsum_mul_left, tsum_geometric_two]
      _ = 2 * M * (1 / 2) ^ k := by ring
  -- the disjointification
  set d : ℕ → LDual E := fun k => (g k - H k - T k)⁺
  have hd0 : ∀ k, 0 ≤ d k := fun k => posPart_nonneg _
  have hdle : ∀ k, d k ≤ g k := fun k => by
    refine sup_le ?_ (hg0 k)
    rw [sub_sub]
    exact sub_le_self _ (add_nonneg (hH0 k) (hT0 k))
  have hdlow : ∀ k, Ψ (g k) - Ψ (g k ⊓ H k) - Ψ (T k) ≤ Ψ (d k) := fun k => by
    have h1 : (g k - H k)⁺ - T k ≤ d k := posPart_sub_le_posPart_sub (hT0 k)
    have h2 : (g k - H k)⁺ = g k - g k ⊓ H k := by
      rw [inf_eq_sub_posPart_sub, sub_sub_cancel]
    have := LDual.apply_mono hΨ h1
    rw [h2, map_sub, map_sub] at this
    exact this
  have hdis : ∀ i j, i ≠ j → d i ⊓ d j = 0 := by
    have key : ∀ i j, i < j → d i ⊓ d j = 0 := by
      intro i j hij
      set c' : ℝ := ((4 : ℝ) ^ j)⁻¹
      have hc'pos : 0 < c' := by positivity
      set X := g i - c' • g j
      have h1 : d i ≤ X⁺ := by
        refine posPart_mono ?_
        rw [sub_sub]
        refine sub_le_sub_left ?_ _
        exact (hTge i j hij).trans (le_add_of_nonneg_left (hH0 i))
      have h2 : d j ≤ ((4 : ℝ) ^ j) • X⁻ := by
        rw [← posPart_neg, ← LDual.posPart_smul (by positivity)]
        refine posPart_mono ?_
        have hgi : g i ≤ Gs j := by
          rw [hGs]
          exact Finset.single_le_sum (fun l _ => hg0 l) (Finset.mem_range.2 hij)
        have hsc : ((4 : ℝ) ^ j) • g i ≤ H j := smul_le_smul_of_nonneg' hgi (by positivity)
        have hrw : ((4 : ℝ) ^ j) • -X = g j - ((4 : ℝ) ^ j) • g i := by
          simp only [X, neg_sub, smul_sub, smul_smul, c']
          rw [mul_inv_cancel₀ (by positivity), one_smul]
        rw [hrw, sub_sub]
        refine sub_le_sub_left ?_ _
        exact hsc.trans (le_add_of_nonneg_right (hT0 j))
      refine le_antisymm ?_ (le_inf (hd0 i) (hd0 j))
      calc d i ⊓ d j ≤ X⁺ ⊓ (((4 : ℝ) ^ j) • X⁻) := inf_le_inf h1 h2
        _ = 0 := LDual.posPart_inf_smul_negPart (by positivity) X
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · rw [inf_comm]; exact key j i h
  -- Lemma K and the hypothesis
  have hKw := tendsto_zero_of_disjoint_le_abs hCI hM hf (n := nn) hd0 hdis
    fun k => (hdle k).trans (hgle k)
  have hweak := hH (fun k => LDual.toDual (d k)) hd0
    (fun i j hij => (LDual.inf_eq_zero_iff (hd0 i) (hd0 j)).1 (hdis i j hij)) hKw
    (LDual.toDual Ψ)
  -- lower bound for `Ψ (d k)`
  have hTlim : Tendsto (fun k => ‖Ψ‖ * (2 * M * (1 / 2) ^ k)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (2 * M)).const_mul ‖Ψ‖
    simpa using this
  obtain ⟨k, hk1, hk2⟩ := ((hTlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))).and
    (hweak.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity)))).exists
  have hΨT : Ψ (T k) ≤ ‖Ψ‖ * (2 * M * (1 / 2) ^ k) :=
    (hΨle _).trans (mul_le_mul_of_nonneg_left (hTnorm k) (norm_nonneg _))
  have := hdlow k
  have := hoverlap k
  have := hΨg k
  have := hτle k
  have hk2' : Ψ (d k) < ε / 2 := hk2
  linarith

/-! ### Kühn's theorem -/

/-- **Thesis, Theorem 2.21 (Kühn), sufficiency**: a Banach lattice with the countable
interpolation property whose dual has order continuous norm, and in which weak* null sequences of
positive pairwise disjoint functionals are weakly null, is a Grothendieck space. -/
theorem thesis_theorem_2_21 [CompleteSpace E] (hCI : CountableInterpolation E)
    (hOC : DualOrderContinuous E) (hH : DisjointPosGrothendieck E) : IsGrothendieck E := by
  intro f hf Φ
  obtain ⟨M, hM⟩ : ∃ M, ∀ n, ‖f n‖ ≤ M := by
    refine banach_steinhaus fun x => ?_
    obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le.1
      (Metric.isBounded_range_of_tendsto _ (hf x)))
    exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩
  have key : ∀ Ψ : LDual (LDual E), 0 ≤ Ψ →
      Tendsto (fun n => Ψ (LDual.ofDual (f n))) atTop (𝓝 0) := by
    intro Ψ hΨ
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨x, hx, htail⟩ := exists_uniform_tail hCI hOC hH hM hf hΨ (half_pos hε)
    set Ψ1 := Ψ ⊓ jj x
    have hΨ1 : ∀ g : LDual E, |LDual.toDual Ψ1 g| ≤ 1 * |g| x := fun g => by
      have h1 := LDual.abs_apply_le Ψ1 g
      rw [abs_of_nonneg (le_inf hΨ (jj_nonneg hx))] at h1
      have h2 := (LDual.le_def.1 (inf_le_right : Ψ1 ≤ jj x)) _ (abs_nonneg g)
      rw [jj_apply] at h2
      rw [one_mul, LDual.toDual_apply]
      exact h1.trans h2
    have hd := tendsto_of_le_mul_abs_apply hCI hM hf hx (LDual.toDual Ψ1) hΨ1
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hd (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    have hsplit : Ψ (LDual.ofDual (f n)) =
        Ψ1 (LDual.ofDual (f n)) + (Ψ - jj x)⁺ (LDual.ofDual (f n)) := by
      rw [show Ψ1 = Ψ - (Ψ - jj x)⁺ from inf_eq_sub_posPart_sub _ _, LDual.sub_apply,
        sub_add_cancel]
    have htail' : |(Ψ - jj x)⁺ (LDual.ofDual (f n))| ≤ ε / 2 := by
      have := LDual.abs_apply_le (Ψ - jj x)⁺ (LDual.ofDual (f n))
      rw [abs_of_nonneg (posPart_nonneg _)] at this
      exact this.trans (htail n)
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero] at h1 ⊢
    rw [hsplit]
    calc |Ψ1 (LDual.ofDual (f n)) + (Ψ - jj x)⁺ (LDual.ofDual (f n))|
        ≤ |Ψ1 (LDual.ofDual (f n))| + |(Ψ - jj x)⁺ (LDual.ofDual (f n))| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le h1 htail'
      _ = ε := add_halves ε
  set Ψ : LDual (LDual E) := LDual.ofDual Φ
  have := (key Ψ⁺ (posPart_nonneg _)).sub (key Ψ⁻ (negPart_nonneg _))
  simp only [← LDual.sub_apply, posPart_sub_negPart, sub_zero] at this
  exact this

/-- **Thesis, Theorem 2.21 (Kühn)**, both directions: under countable interpolation and order
continuity of the dual norm, `E` is Grothendieck iff weak* null sequences of positive pairwise
disjoint functionals are weakly null. -/
theorem thesis_theorem_2_21_iff [CompleteSpace E] (hCI : CountableInterpolation E)
    (hOC : DualOrderContinuous E) : IsGrothendieck E ↔ DisjointPosGrothendieck E :=
  ⟨fun hG f _ _ hf Φ => hG f hf Φ, thesis_theorem_2_21 hCI hOC⟩

/-- Kühn's theorem in the form of the former import `Imported.KuehnSufficiency`. -/
theorem kuehnSufficiency [CompleteSpace E] : Imported.KuehnSufficiency E :=
  fun hCI hOC hH => thesis_theorem_2_21 hCI hOC hH

end GM
