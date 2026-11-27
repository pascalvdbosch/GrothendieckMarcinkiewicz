import GrothendieckMarcinkiewicz.Lattice.Basic
import GrothendieckMarcinkiewicz.Banach.Grothendieck

/-!
# The dual of a Banach lattice

Thesis §2.1 and §2.3. The order on the dual `E'` is the pointwise order on the positive cone.
We use it through the following predicates, without building the dual lattice.

* `IsPosFun f`: `f ≥ 0` on the positive cone.
* `FDisjoint f g`: for positive `f`, `g`, disjointness `f ⊓ g = 0` in `E'`, written with the
  Riesz–Kantorovich formula `(f ⊓ g)(u) = inf_{0 ≤ x ≤ u} f(x) + g(u - x)`.
* `DualOrderContinuous E`: order continuity of the norm of `E'` for sequences: a decreasing
  sequence of positive functionals with infimum `0` is norm null. (The infimum of a decreasing
  sequence of positive functionals is computed pointwise on the cone; and since `E'` is
  Dedekind complete, sequences suffice, as remarked in the thesis after Definition 2.3.)
* `CountableInterpolation E`.

Results:
* `IsPosFun.norm_mono`: the norm is monotone on positive functionals.
* `thesis_prop_2_22`: the dual of a Grothendieck Banach lattice has order continuous norm.
* `exists_norming`: the form of Lemma 2.32 used in the proof of Theorem 2.34, proved by
  finite-dimensional Hahn–Banach separation instead of Goldstine's theorem.
-/

open Filter Topology Finset Set

namespace GM

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

/-- A positive functional. -/
def IsPosFun (f : StrongDual ℝ E) : Prop := ∀ x : E, 0 ≤ x → 0 ≤ f x

/-- Disjointness of two functionals, via the Riesz–Kantorovich formula for `f ⊓ g`. Intended
for positive `f` and `g`. -/
def FDisjoint (f g : StrongDual ℝ E) : Prop :=
  ∀ u : E, 0 ≤ u → ∀ ε > 0, ∃ x : E, 0 ≤ x ∧ x ≤ u ∧ f x + g (u - x) < ε

/-- **Definition 2.28.** A finitely disjoint sequence: for every `N` there are `N` mutually
disjoint members. -/
def FinitelyDisjoint (f : ℕ → StrongDual ℝ E) : Prop :=
  ∀ N : ℕ, ∃ S : Finset ℕ, S.card = N ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → FDisjoint (f i) (f j)

variable (E) in
/-- Order continuity of the norm of the dual, for sequences (thesis after Definition 2.3). -/
def DualOrderContinuous : Prop :=
  ∀ f : ℕ → StrongDual ℝ E, (∀ n, IsPosFun (f n)) →
    (∀ n x, 0 ≤ x → f (n + 1) x ≤ f n x) →
    (∀ x, 0 ≤ x → Tendsto (fun n => f n x) atTop (𝓝 0)) →
    Tendsto (fun n => ‖f n‖) atTop (𝓝 0)

variable (E) in
/-- The countable interpolation property (thesis §2.1). -/
def CountableInterpolation : Prop :=
  ∀ u v : ℕ → E, Monotone u → Antitone v → (∀ n, u n ≤ v n) →
    ∃ w : E, ∀ n, u n ≤ w ∧ w ≤ v n

omit [HasSolidNorm E] in
theorem IsPosFun.le_abs {f : StrongDual ℝ E} (hf : IsPosFun f) (x : E) : |f x| ≤ f |x| := by
  have h1 := hf _ (posPart_nonneg x)
  have h2 := hf _ (negPart_nonneg x)
  have hx : f x = f x⁺ - f x⁻ := by rw [← map_sub, posPart_sub_negPart]
  have hax : f |x| = f x⁺ + f x⁻ := by rw [← map_add, posPart_add_negPart]
  rw [hx, hax, abs_le]
  constructor <;> linarith

omit [HasSolidNorm E] in
theorem IsPosFun.mono_apply {f : StrongDual ℝ E} (hf : IsPosFun f) {x y : E} (h : x ≤ y) :
    f x ≤ f y := by
  have := hf (y - x) (sub_nonneg.2 h)
  rw [map_sub] at this; linarith

/-- If `|g x| ≤ M` on the unit ball then `‖g‖ ≤ M`. -/
theorem norm_le_of_unit_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : StrongDual ℝ F) {M : ℝ} (hM : 0 ≤ M) (h : ∀ x : F, ‖x‖ ≤ 1 → |g x| ≤ M) :
    ‖g‖ ≤ M := by
  refine g.opNorm_le_bound hM fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  have := h (‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne'])
  rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hnx, inv_mul_le_iff₀ hnx] at this
  simpa [Real.norm_eq_abs, mul_comm] using this

/-- The norm is monotone on positive functionals: `0 ≤ g ≤ f` implies `‖g‖ ≤ ‖f‖`. -/
theorem IsPosFun.norm_mono {f g : StrongDual ℝ E} (hg : IsPosFun g)
    (hgf : ∀ x, 0 ≤ x → g x ≤ f x) : ‖g‖ ≤ ‖f‖ := by
  refine g.opNorm_le_bound (norm_nonneg f) fun x => ?_
  calc ‖g x‖ = |g x| := Real.norm_eq_abs _
    _ ≤ g |x| := hg.le_abs x
    _ ≤ f |x| := hgf _ (abs_nonneg x)
    _ ≤ ‖f |x|‖ := Real.le_norm_self _
    _ ≤ ‖f‖ * ‖|x|‖ := f.le_opNorm _
    _ = ‖f‖ * ‖x‖ := by rw [norm_abs_eq_norm]

omit [HasSolidNorm E] in
/-- A sequence of functionals tending to zero on the positive cone is weak* null. -/
theorem weakStar_null_of_cone {f : ℕ → StrongDual ℝ E}
    (h : ∀ x, 0 ≤ x → Tendsto (fun n => f n x) atTop (𝓝 0)) (x : E) :
    Tendsto (fun n => f n x) atTop (𝓝 0) := by
  have := (h _ (posPart_nonneg x)).sub (h _ (negPart_nonneg x))
  simp only [sub_zero, ← map_sub, posPart_sub_negPart] at this
  exact this

/-- **Thesis, Proposition 2.22.** The dual of a Banach lattice with the Grothendieck property
has order continuous norm. The proof follows the thesis: the sequence is weak* null, hence
weakly null, hence norm null by Dini's argument (Lemma 2.4) in the dual, which is carried out
here directly by Hahn–Banach separation from the closed convex hull. -/
theorem thesis_prop_2_22 (hE : IsGrothendieck E) : DualOrderContinuous E := by
  intro f hpos hdec hlim
  have hweak := hE f (weakStar_null_of_cone hlim)
  -- the norms decrease
  have hanti : Antitone fun n => ‖f n‖ := antitone_nat_of_succ_le fun n =>
    (hpos (n + 1)).norm_mono (hdec n)
  by_contra hcon
  -- so they stay above some `ε > 0`
  obtain ⟨ε, hε, hεle⟩ : ∃ ε > 0, ∀ n, ε ≤ ‖f n‖ := by
    have hconv := tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg _⟩
    set L := ⨅ n, ‖f n‖
    have hL0 : 0 ≤ L := le_ciInf fun n => norm_nonneg _
    rcases hL0.eq_or_lt with h | h
    · exact absurd (h ▸ hconv) hcon
    · exact ⟨L, h, fun n => ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg _⟩ n⟩
  -- the convex set of positive functionals dominating some `f N`
  set D : Set (StrongDual ℝ E) :=
    {g | IsPosFun g ∧ ∃ N, ∀ x, 0 ≤ x → f N x ≤ g x}
  have hdom : ∀ {N M : ℕ}, N ≤ M → ∀ x, 0 ≤ x → f M x ≤ f N x := by
    intro N M hNM x hx
    induction hNM with
    | refl => exact le_rfl
    | step _ ih => exact (hdec _ x hx).trans ih
  have hDconv : Convex ℝ D := by
    rintro g ⟨hg, N, hN⟩ h ⟨hh, M, hM⟩ a b ha hb hab
    refine ⟨fun x hx => ?_, max N M, fun x hx => ?_⟩
    · simp only [add_apply, smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hg x hx)) (mul_nonneg hb (hh x hx))
    · simp only [add_apply, smul_apply, smul_eq_mul]
      have h1 := (hdom (le_max_left N M) x hx).trans (hN x hx)
      have h2 := (hdom (le_max_right N M) x hx).trans (hM x hx)
      calc f (max N M) x = a * f (max N M) x + b * f (max N M) x := by
            rw [← add_mul, hab, one_mul]
        _ ≤ a * g x + b * h x := by gcongr
  have hrange : range f ⊆ D := by
    rintro _ ⟨n, rfl⟩; exact ⟨hpos n, n, fun x _ => le_rfl⟩
  have hDnorm : D ⊆ {g | ε ≤ ‖g‖} := by
    rintro g ⟨hg, N, hN⟩
    exact (hεle N).trans ((hpos N).norm_mono hN)
  set K := closure (convexHull ℝ (range f))
  have hK : K ⊆ {g | ε ≤ ‖g‖} := by
    refine closure_minimal ((convexHull_min hrange hDconv).trans hDnorm) ?_
    exact isClosed_le continuous_const continuous_norm
  have h0 : (0 : StrongDual ℝ E) ∉ K := fun h => by
    have := hK h; simp at this; linarith
  obtain ⟨Φ, u, hΦ, hu⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (range f)).closure isClosed_closure h0
  rw [map_zero] at hu
  have hbad : ∀ n, Φ (f n) < u := fun n =>
    hΦ _ (subset_closure (subset_convexHull ℝ _ ⟨n, rfl⟩))
  have := (hweak Φ).eventually (lt_mem_nhds hu)
  obtain ⟨n, hn⟩ := this.exists
  exact absurd (hbad n) (not_lt.2 hn.le)

omit [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] in
/-- The form of **Lemma 2.32** used for Theorem 2.34. If `Φ (f n) ≥ ε` for all `n`, there is
`δ > 0` such that every finite set `A` of indices admits `x` in the unit ball with
`f n x > δ` for all `n ∈ A`. -/
theorem exists_norming (f : ℕ → StrongDual ℝ E) (Φ : StrongDual ℝ (StrongDual ℝ E)) {ε : ℝ}
    (hε : 0 < ε) (hΦ : ∀ n, ε ≤ Φ (f n)) :
    ∃ δ > 0, ∀ A : Finset ℕ, ∃ x : E, ‖x‖ ≤ 1 ∧ ∀ n ∈ A, δ < f n x := by
  set δ := ε / (4 * (‖Φ‖ + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  refine ⟨δ, hδpos, fun A => ?_⟩
  -- the image of the unit ball in `ℝ^A`
  let L : E →ₗ[ℝ] (A → ℝ) :=
    { toFun := fun x n => f n x
      map_add' := fun x y => by ext n; simp
      map_smul' := fun c x => by ext n; simp }
  set t : Set (A → ℝ) := L '' Metric.closedBall 0 1
  set s : Set (A → ℝ) := {y | ∀ n, δ < y n}
  by_cases hdisj : Disjoint s t
  swap
  · obtain ⟨y, hys, hyt⟩ := Set.not_disjoint_iff.1 hdisj
    obtain ⟨x, hx, rfl⟩ := hyt
    exact ⟨x, by simpa using hx, fun n hn => hys ⟨n, hn⟩⟩
  exfalso
  have hsconv : Convex ℝ s := by
    intro y hy z hz a b ha hb hab n
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · simp only [zero_add] at hab; subst hab; simpa using hz n
    · nlinarith [hy n, hz n]
  have hsopen : IsOpen s := by
    have : s = ⋂ n : A, {y : A → ℝ | δ < y n} := by ext y; simp [s]
    rw [this]
    exact isOpen_iInter_of_finite fun n => isOpen_lt continuous_const (continuous_apply n)
  have htconv : Convex ℝ t := (convex_closedBall 0 1).linear_image L
  obtain ⟨g, u, hgs, hgt⟩ := geometric_hahn_banach_open hsconv hsopen htconv hdisj
  -- coefficients of `g`
  set lam : A → ℝ := fun n => g (Pi.single n 1)
  have hg : ∀ y, g y = ∑ n, y n * lam n := by
    intro y
    conv_lhs => rw [pi_eq_sum_univ y]
    simp only [map_sum, map_smul, smul_eq_mul, lam]
    refine sum_congr rfl fun n _ => ?_
    congr 2
    ext j; simp [Pi.single_apply, eq_comm]
  -- a point of `s`
  set c : A → ℝ := fun _ => 2 * δ
  have hc : c ∈ s := fun n => by simp only [c]; linarith
  -- `lam ≤ 0`
  have hlam : ∀ n, lam n ≤ 0 := by
    intro n
    by_contra hpos
    push Not at hpos
    have hmem : ∀ r : ℝ, 0 ≤ r → c + r • Pi.single n 1 ∈ s := by
      intro r hr j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c]
      have : 0 ≤ r * (Pi.single n (1:ℝ) : A → ℝ) j := by
        rw [Pi.single_apply]; split_ifs <;> simp [hr]
      linarith
    have hval : ∀ r : ℝ, g (c + r • Pi.single n 1) = g c + r * lam n := by
      intro r; rw [map_add, map_smul, smul_eq_mul]
    set r := (|u - g c| + 1) / lam n
    have hr : 0 ≤ r := by positivity
    have := hgs _ (hmem r hr)
    rw [hval, show r * lam n = |u - g c| + 1 by
      simp only [r]; field_simp] at this
    linarith [le_abs_self (u - g c)]
  set μ : A → ℝ := fun n => -lam n
  have hμ : ∀ n, 0 ≤ μ n := fun n => by simp only [μ]; linarith [hlam n]
  set S := ∑ n, μ n
  have hS0 : 0 ≤ S := sum_nonneg fun n _ => hμ n
  -- the functional `∑ μ_n f_n` on `E`
  set G : StrongDual ℝ E := ∑ n : A, μ n • f n
  have hG : ∀ x, G x = ∑ n : A, μ n * f n x := by
    intro x; simp [G]
  have hgL : ∀ x, g (L x) = -G x := by
    intro x; rw [hg, hG, ← sum_neg_distrib]
    refine sum_congr rfl fun n _ => ?_
    simp [L, μ]; ring
  -- `G ≤ -u` on the ball, and `-u < 2δ S`
  have hGball : ∀ x : E, ‖x‖ ≤ 1 → |G x| ≤ -u := by
    intro x hx
    have h1 := hgt _ ⟨x, by simpa using hx, rfl⟩
    have h2 := hgt _ ⟨-x, by simpa using hx, rfl⟩
    rw [hgL] at h1 h2
    rw [map_neg] at h2
    rw [abs_le]; constructor <;> linarith
  have hgc : g c = -(2 * δ) * S := by
    rw [hg]; simp only [c, S, μ, mul_sum]
    refine sum_congr rfl fun n _ => ?_; ring
  have hu : -u < 2 * δ * S := by have := hgs c hc; linarith
  have hu0 : 0 ≤ -u := (abs_nonneg _).trans (hGball 0 (by simp))
  have hGnorm : ‖G‖ ≤ 2 * δ * S := (norm_le_of_unit_ball G hu0 hGball).trans hu.le
  -- evaluate `Φ`
  have hΦG : ε * S ≤ Φ G := by
    rw [show Φ G = ∑ n : A, μ n * Φ (f n) by simp [G]]
    rw [mul_comm, sum_mul]
    exact sum_le_sum fun n _ => by
      have := mul_le_mul_of_nonneg_left (hΦ n) (hμ n); linarith [mul_comm ε (μ n)]
  have hΦG' : Φ G ≤ ‖Φ‖ * (2 * δ * S) :=
    (Real.le_norm_self _).trans ((Φ.le_opNorm G).trans (by gcongr))
  have hSpos : 0 < S := by
    rcases hS0.eq_or_lt with h | h
    · exfalso
      have hμ0 : ∀ n, μ n = 0 := fun n =>
        (sum_eq_zero_iff_of_nonneg fun n _ => hμ n).1 h.symm n (mem_univ n)
      have hg0 : g c = 0 := by rw [hgc, ← h, mul_zero]
      have := hgs c hc
      have h0t : (0 : A → ℝ) ∈ t := ⟨0, by simp, map_zero L⟩
      have := hgt 0 h0t
      rw [map_zero] at this
      linarith
    · exact h
  have hfin : ‖Φ‖ * (2 * δ) < ε := by
    rw [hδ]
    have h1 : 0 < ‖Φ‖ + 1 := by positivity
    rw [show ‖Φ‖ * (2 * (ε / (4 * (‖Φ‖ + 1)))) = ε * (‖Φ‖ / (‖Φ‖ + 1)) / 2 by
      field_simp; ring]
    have : ‖Φ‖ / (‖Φ‖ + 1) < 1 := (div_lt_one h1).2 (by linarith)
    nlinarith
  have : ε * S ≤ ‖Φ‖ * (2 * δ) * S := by linarith [hΦG, hΦG']
  nlinarith

end GM
