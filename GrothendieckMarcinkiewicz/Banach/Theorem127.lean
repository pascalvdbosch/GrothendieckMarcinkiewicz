import GrothendieckMarcinkiewicz.Banach.Grothendieck

/-!
# Theorem 1.27: the `c₀` criterion

**Thesis, Theorem 1.27, (i) ⇔ (iii)**, with weak compactness of operators taken sequentially
(`WeaklyCompactOp`). A Banach space `E` is Grothendieck iff every operator `E → c₀` maps
bounded sequences to sequences with a weakly convergent subsequence.

The thesis (following Meyer-Nieberg, Proposition 5.3.10) goes through Gantmacher's theorem
and the Eberlein–Šmulian theorem. Here both directions are elementary:

* `c₀` facts: coordinate functionals; a bounded sequence in `c₀` that tends to `0` in every
  coordinate is weakly null (a gliding hump argument; no description of `c₀'` is needed).
* (iii) ⇒ (i): a Helly-type approximation of an element of `E''` on finitely many functionals
  by elements of a fixed ball of `E` (Hahn–Banach in `ℝ^A`) gives, for a weak* null `(fₙ)`
  with `Φ(fₙ) ↛ 0`, a bounded sequence whose image under `x ↦ (fₙ(x))ₙ` has no weakly
  convergent subsequence.
* (i) ⇒ (iii): for a bounded `(xₙ)`, the limit of `xₙ` along a free ultrafilter is an element
  `Φ` of `E''`; the Grothendieck property puts `(Φ(fⱼ))ⱼ` (with `fⱼ` the coordinates of `T`)
  in `c₀`, and a subsequence of `(T xₙ)` converges to it coordinatewise, hence weakly.
-/

open Filter Topology Finset

namespace GM

/-- Weakly (sequentially) compact operators. -/
def WeaklyCompactOp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) : Prop :=
  ∀ x : ℕ → E, (∃ C, ∀ n, ‖x n‖ ≤ C) → ∃ (φ : ℕ → ℕ) (y : F), StrictMono φ ∧
    ∀ g : StrongDual ℝ F, Tendsto (fun k => g (T (x (φ k)))) atTop (𝓝 (g y))

local notation "C₀" => ZeroAtInftyContinuousMap ℕ ℝ

/-! ### `c₀` -/

theorem c0_tendsto (z : C₀) : Tendsto (fun j => z j) atTop (𝓝 0) := by
  have := ZeroAtInftyContinuousMapClass.zero_at_infty z
  rwa [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at this

/-- The element of `c₀` given by a null sequence. -/
def c0mk (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) : C₀ where
  toFun := a
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by rwa [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]

@[simp] theorem c0mk_apply (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) (j : ℕ) :
    c0mk a ha j = a j := rfl

theorem abs_apply_le_norm (z : C₀) (j : ℕ) : |z j| ≤ ‖z‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, ← Real.norm_eq_abs]
  exact z.toBCF.norm_coe_le_norm j

theorem c0_norm_le {z : C₀} {C : ℝ} (hC : 0 ≤ C) (h : ∀ j, |z j| ≤ C) : ‖z‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hC).2 fun j => by
    rw [Real.norm_eq_abs]; exact h j

/-- The `j`-th coordinate functional on `c₀`. -/
noncomputable def c0eval (j : ℕ) : StrongDual ℝ C₀ :=
  LinearMap.mkContinuous
    { toFun := fun z => z j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun z => by
    simpa [Real.norm_eq_abs] using abs_apply_le_norm z j

@[simp] theorem c0eval_apply (j : ℕ) (z : C₀) : c0eval j z = z j := rfl

/-- The restriction of `z` to the coordinates `a ≤ j < b`. -/
noncomputable def c0cut (a b : ℕ) (z : C₀) : C₀ :=
  c0mk (fun j => if a ≤ j ∧ j < b then z j else 0) <| by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop b] with j hj
    rw [if_neg (by omega)]

@[simp] theorem c0cut_apply (a b : ℕ) (z : C₀) (j : ℕ) :
    c0cut a b z j = if a ≤ j ∧ j < b then z j else 0 := rfl

theorem exists_subseq_abs_ge {a : ℕ → ℝ} (h : ¬ Tendsto a atTop (𝓝 0)) :
    ∃ ε > 0, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k, ε ≤ |a (σ k)| := by
  rw [Metric.tendsto_atTop] at h
  push Not at h
  obtain ⟨ε, hε, hfreq⟩ := h
  have hfr : ∃ᶠ n in atTop, ε ≤ |a n| := by
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hn, hdist⟩ := hfreq N
    exact ⟨n, hn, by rwa [Real.dist_eq, sub_zero] at hdist⟩
  obtain ⟨σ, hσ, hσ'⟩ := extraction_of_frequently_atTop hfr
  exact ⟨ε, hε, σ, hσ, hσ'⟩

/-- A bounded sequence in `c₀` that tends to `0` in every coordinate is weakly null. -/
theorem c0_weak_tendsto_zero {z : ℕ → C₀} {M : ℝ} (hM : ∀ k, ‖z k‖ ≤ M)
    (hc : ∀ j, Tendsto (fun k => z k j) atTop (𝓝 0)) (g : StrongDual ℝ C₀) :
    Tendsto (fun k => g (z k)) atTop (𝓝 0) := by
  by_contra hcon
  obtain ⟨ε, hε, σ, hσ, hge⟩ := exists_subseq_abs_ge hcon
  -- signs so that `g (w k) ≥ ε`
  set w : ℕ → C₀ := fun k => if 0 ≤ g (z (σ k)) then z (σ k) else -z (σ k)
  have hw : ∀ k, ε ≤ g (w k) := fun k => by
    simp only [w]; split_ifs with h
    · have := hge k; rwa [abs_of_nonneg h] at this
    · rw [map_neg]; have := hge k; rw [abs_of_neg (not_le.1 h)] at this; exact this
  have hwabs : ∀ k j, |w k j| = |z (σ k) j| := fun k j => by
    simp only [w]; split_ifs <;> simp
  have hwM : ∀ k j, |w k j| ≤ M := fun k j => by
    rw [hwabs]; exact (abs_apply_le_norm _ j).trans (hM _)
  have hwc : ∀ j, Tendsto (fun k => w k j) atTop (𝓝 0) := fun j => by
    have := ((hc j).comp hσ.tendsto_atTop).abs
    rw [abs_zero] at this
    refine (tendsto_zero_iff_abs_tendsto_zero _).2 ?_
    have e : (abs ∘ fun k => w k j) = fun k => |z (σ k) j| := funext fun k => hwabs k j
    rw [e]; exact this
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hwM 0 0)
  set δ := ε / (4 * (‖g‖ + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hgδ : ‖g‖ * δ < ε / 4 := by
    rw [hδ, mul_div_assoc']
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg g]
  -- one hump
  have hump : ∀ a : ℕ, ∃ k b : ℕ, a ≤ b ∧ ε / 2 ≤ g (c0cut a b (w k)) := by
    intro a
    have hev : ∀ᶠ k in atTop, ∀ j ∈ Finset.range a, |w k j| < δ :=
      (Finset.eventually_all _).2 fun j _ =>
        ((hwc j).abs.eventually (gt_mem_nhds (by rw [abs_zero]; exact hδ0)))
    obtain ⟨k, hk⟩ := hev.exists
    have htail := (c0_tendsto (w k)).abs.eventually (gt_mem_nhds (by rw [abs_zero]; exact hδ0))
    obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 htail
    set b := max a b₀
    refine ⟨k, b, le_max_left _ _, ?_⟩
    set head := c0cut 0 a (w k)
    set rest := w k - head - c0cut a b (w k)
    have hhead : ‖head‖ ≤ δ := c0_norm_le hδ0.le fun j => by
      simp only [head, c0cut_apply]
      split_ifs with h
      · exact (hk j (Finset.mem_range.2 h.2)).le
      · simpa using hδ0.le
    have hrest : ‖rest‖ ≤ δ := c0_norm_le hδ0.le fun j => by
      simp only [rest, head, ZeroAtInftyContinuousMap.sub_apply, c0cut_apply]
      by_cases h1 : j < a
      · rw [if_pos ⟨Nat.zero_le j, h1⟩, if_neg (by omega)]; simpa using hδ0.le
      by_cases h2 : j < b
      · rw [if_neg (by omega), if_pos ⟨by omega, h2⟩]; simpa using hδ0.le
      · rw [if_neg (by omega), if_neg (by omega), sub_zero, sub_zero]
        exact (hb₀ j (by omega)).le
    have hsplit : g (w k) = g head + g (c0cut a b (w k)) + g rest := by
      rw [← map_add, ← map_add]; congr 1; simp only [rest]; abel
    have h1 : |g head| ≤ ‖g‖ * δ := by
      rw [← Real.norm_eq_abs]; exact (g.le_opNorm _).trans (by gcongr)
    have h2 : |g rest| ≤ ‖g‖ * δ := by
      rw [← Real.norm_eq_abs]; exact (g.le_opNorm _).trans (by gcongr)
    have := hw k
    rw [abs_le] at h1 h2
    linarith [h1.1, h2.1]
  choose kk bb hab hgk using hump
  set aa : ℕ → ℕ := fun i => Nat.rec 0 (fun _ a => bb a) i
  have haa : ∀ i, aa (i + 1) = bb (aa i) := fun i => rfl
  have haamono : Monotone aa := monotone_nat_of_le_succ fun i => by rw [haa]; exact hab _
  set p : ℕ → C₀ := fun i => c0cut (aa i) (aa (i + 1)) (w (kk (aa i)))
  have hp : ∀ i, ε / 2 ≤ g (p i) := fun i => by
    simp only [p]; rw [haa]; exact hgk _
  -- the partial sums are bounded by `M`
  have hsumM : ∀ N, ‖∑ i ∈ Finset.range N, p i‖ ≤ M := by
    intro N
    refine c0_norm_le hM0 fun j => ?_
    have happ : (∑ i ∈ Finset.range N, p i) j = ∑ i ∈ Finset.range N, p i j := by
      induction N with
      | zero => simp
      | succ N ih => rw [sum_range_succ, sum_range_succ, ZeroAtInftyContinuousMap.add_apply, ih]
    rw [happ]
    by_cases hex : ∃ i ∈ Finset.range N, aa i ≤ j ∧ j < aa (i + 1)
    · obtain ⟨i₀, hi₀, hj⟩ := hex
      rw [Finset.sum_eq_single_of_mem i₀ hi₀ fun i _ hne => ?_]
      · simp only [p, c0cut_apply, if_pos hj]; exact hwM _ _
      · simp only [p, c0cut_apply]
        rw [if_neg]
        rintro ⟨h1, h2⟩
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · have := haamono (show i + 1 ≤ i₀ by omega); omega
        · have := haamono (show i₀ + 1 ≤ i by omega); omega
    · push Not at hex
      rw [Finset.sum_eq_zero fun i hi => by
        simp only [p, c0cut_apply]
        rw [if_neg fun h => absurd h.2 (not_lt.2 (hex i hi h.1))]]
      simpa using hM0
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖g‖ * M / ε)
  have hlow : (N : ℝ) * (ε / 2) ≤ g (∑ i ∈ Finset.range N, p i) := by
    rw [map_sum]
    calc (N : ℝ) * (ε / 2) = ∑ _i ∈ Finset.range N, ε / 2 := by simp
      _ ≤ _ := sum_le_sum fun i _ => hp i
  have hup : g (∑ i ∈ Finset.range N, p i) ≤ ‖g‖ * M := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (g.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hsumM N) (norm_nonneg g))
  rw [div_lt_iff₀ hε] at hN
  nlinarith

/-! ### A Helly-type approximation in the bidual -/

/-- **Helly's approximation.** An element of `E''` is approximated on finitely many functionals by
an element of the ball of any radius `r > ‖Φ‖`. -/
theorem exists_approx_bidual_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (Φ : StrongDual ℝ (StrongDual ℝ E)) (f : ι → StrongDual ℝ E) (A : Finset ι)
    {η : ℝ} (hη : 0 < η) {r : ℝ} (hrΦ : ‖Φ‖ < r) :
    ∃ x : E, ‖x‖ ≤ r ∧ ∀ n ∈ A, |f n x - Φ (f n)| < η := by
  classical
  have hr : 0 < r := (norm_nonneg Φ).trans_lt hrΦ
  let L : E →L[ℝ] (A → ℝ) := ContinuousLinearMap.pi fun n : A => f n
  set t : Set (A → ℝ) := L '' Metric.closedBall 0 r
  set s : Set (A → ℝ) := {y | ∀ n : A, |y n - Φ (f n)| < η}
  by_cases hdisj : Disjoint s t
  swap
  · obtain ⟨y, hys, hyt⟩ := Set.not_disjoint_iff.1 hdisj
    obtain ⟨x, hx, rfl⟩ := hyt
    exact ⟨x, by simpa using hx, fun n hn => hys ⟨n, hn⟩⟩
  exfalso
  have hsconv : Convex ℝ s := by
    intro y hy z hz a b ha hb hab n
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : a * y n + b * z n - Φ (f n) = a * (y n - Φ (f n)) + b * (z n - Φ (f n)) := by
      have hab' : b = 1 - a := by linarith
      subst hab'; ring
    rw [this]
    calc |a * (y n - Φ (f n)) + b * (z n - Φ (f n))|
        ≤ a * |y n - Φ (f n)| + b * |z n - Φ (f n)| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < η := by
          rcases ha.eq_or_lt with rfl | ha'
          · simp only [zero_add] at hab; subst hab; simpa using hz n
          · nlinarith [hy n, hz n, abs_nonneg (z n - Φ (f n))]
  have hsopen : IsOpen s := by
    have : s = ⋂ n : A, {y : A → ℝ | |y n - Φ (f n)| < η} := by ext y; simp [s]
    rw [this]
    exact isOpen_iInter_of_finite fun n =>
      isOpen_lt ((continuous_apply n).sub continuous_const).abs continuous_const
  have htconv : Convex ℝ t := (convex_closedBall 0 r).linear_image L.toLinearMap
  obtain ⟨g, u, hgs, hgt⟩ := geometric_hahn_banach_open hsconv hsopen htconv hdisj
  set G : StrongDual ℝ E := g.comp L
  set p : A → ℝ := fun n => Φ (f n)
  have hp : p ∈ s := fun n => by simp [p, hη]
  -- `g p = Φ G`
  have hgp : g p = Φ G := by
    have hG : G = ∑ n : A, g (Pi.single n 1) • f n := by
      ext x
      simp only [G, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul]
      rw [show L x = ∑ n : A, (f n x) • (Pi.single n 1 : A → ℝ) by
        ext m; simp [L, Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]
      exact Finset.sum_congr rfl fun n _ => by rw [map_smul, smul_eq_mul, mul_comm]
    rw [hG, map_sum]
    rw [show p = ∑ n : A, (Φ (f n)) • (Pi.single n 1 : A → ℝ) by
      ext m; simp [p, Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      mul_comm]
  have hlt : Φ G < u := hgp ▸ hgs p hp
  have hball : ∀ x : E, ‖x‖ ≤ r → |G x| ≤ ‖Φ‖ * ‖G‖ := by
    intro x hx
    have h1 : u ≤ G x := hgt _ ⟨x, by simpa using hx, rfl⟩
    have h2 : u ≤ G (-x) := hgt _ ⟨-x, by simpa using hx, rfl⟩
    rw [map_neg] at h2
    have h3 : -(‖Φ‖ * ‖G‖) ≤ Φ G := by
      have := Φ.le_opNorm G
      rw [Real.norm_eq_abs] at this
      linarith [neg_abs_le (Φ G)]
    rw [abs_le]; constructor <;> linarith
  have hGn : ‖G‖ ≤ ‖Φ‖ * ‖G‖ / r := by
    refine G.opNorm_le_bound (by positivity) fun x => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
    have := hball ((r / ‖x‖) • x) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hnx.ne'])
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (by positivity : 0 < r / ‖x‖)] at this
    rw [Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ hr]
    calc |G x| * r = r / ‖x‖ * |G x| * ‖x‖ := by field_simp
      _ ≤ ‖Φ‖ * ‖G‖ * ‖x‖ := by gcongr
  have hG0 : ‖G‖ = 0 := by
    rw [le_div_iff₀ hr] at hGn
    have : ‖G‖ * (r - ‖Φ‖) ≤ 0 := by nlinarith
    refine le_antisymm ?_ (norm_nonneg _)
    by_contra h; push Not at h
    nlinarith [mul_pos h (sub_pos.2 hrΦ)]
  have hG' : G = 0 := norm_eq_zero.1 hG0
  have h0 : u ≤ G 0 := hgt _ ⟨0, by simp [hr.le], rfl⟩
  rw [hG', map_zero] at hlt
  rw [map_zero] at h0
  linarith

/-- An element of `E''` is approximated on finitely many functionals by an element of the ball
of radius `‖Φ‖ + 1`. -/
theorem exists_approx_bidual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : StrongDual ℝ (StrongDual ℝ E)) (f : ℕ → StrongDual ℝ E) (A : Finset ℕ) {η : ℝ}
    (hη : 0 < η) : ∃ x : E, ‖x‖ ≤ ‖Φ‖ + 1 ∧ ∀ n ∈ A, |f n x - Φ (f n)| < η :=
  exists_approx_bidual_gen Φ f A hη (lt_add_one _)

/-! ### (iii) ⇒ (i) -/

/-- If every operator into `c₀` is weakly compact, `E` is Grothendieck. -/
theorem isGrothendieck_of_weaklyCompactOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (h : ∀ T : E →L[ℝ] C₀, WeaklyCompactOp T) : IsGrothendieck E := by
  intro f hf Φ
  by_contra hcon
  obtain ⟨ε, hε, s, hs, hge⟩ := exists_subseq_abs_ge hcon
  -- the operator `x ↦ (fₙ x)ₙ`
  obtain ⟨C, hC⟩ := banach_steinhaus (g := f) fun x => by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ (hf x))
    exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩
  let T : E →L[ℝ] C₀ := LinearMap.mkContinuous
    { toFun := fun x => c0mk (fun n => f n x) (hf x)
      map_add' := fun x y => by ext n; simp
      map_smul' := fun c x => by ext n; simp } (max C 0) fun x =>
        c0_norm_le (by positivity) fun n => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, c0mk_apply]
          rw [← Real.norm_eq_abs]
          exact ((f n).le_opNorm x).trans (by gcongr; exact (hC n).trans (le_max_left _ _))
  have hT : ∀ x n, T x n = f n x := fun _ _ => rfl
  choose xs hxs hxa using fun k : ℕ =>
    exists_approx_bidual Φ f (Finset.image s (Finset.range (k + 1))) (half_pos hε)
  obtain ⟨φ, y, hφ, hy⟩ := h T xs ⟨_, hxs⟩
  have hcoord : ∀ i, ε / 2 ≤ |y (s i)| := by
    intro i
    have hlim := (hy (c0eval (s i))).abs
    simp only [c0eval_apply, hT] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop i] with k hk
    have hmem : s i ∈ Finset.image s (Finset.range (φ k + 1)) :=
      Finset.mem_image_of_mem s (Finset.mem_range.2 (by have : k ≤ φ k := hφ.id_le k; omega))
    have h1 := hxa (φ k) (s i) hmem
    have h2 := hge i
    rw [abs_lt] at h1
    rcases abs_cases (Φ (f (s i))) with h3 | h3 <;>
      rcases abs_cases (f (s i) (xs (φ k))) with h4 | h4 <;> linarith
  have hy0 := (c0_tendsto y).comp hs.tendsto_atTop
  obtain ⟨i, hi⟩ := (hy0.abs.eventually
    (gt_mem_nhds (by rw [abs_zero]; exact half_pos hε))).exists
  exact absurd (hcoord i) (not_le.2 hi)

/-! ### (i) ⇒ (iii) -/

/-- On a Grothendieck space every operator into `c₀` is weakly compact. -/
theorem weaklyCompactOp_of_isGrothendieck {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : IsGrothendieck E) (T : E →L[ℝ] C₀) : WeaklyCompactOp T := by
  rintro x ⟨C, hC⟩
  set U := hyperfilter ℕ
  set C' := max C 0
  have hC0 : ∀ n, ‖x n‖ ≤ C' := fun n => (hC n).trans (le_max_left _ _)
  have hb : ∀ (h : StrongDual ℝ E) n, |h (x n)| ≤ ‖h‖ * C' := fun h n => by
    rw [← Real.norm_eq_abs]; exact (h.le_opNorm _).trans (by gcongr; exact hC0 n)
  have hlim : ∀ h : StrongDual ℝ E, ∃ l, Tendsto (fun n => h (x n)) (U : Filter ℕ) (𝓝 l) := by
    intro h
    obtain ⟨l, -, hl⟩ := (isCompact_Icc (a := -(‖h‖ * C')) (b := ‖h‖ * C')).ultrafilter_le_nhds
      (U.map fun n => h (x n)) (by
        rw [Ultrafilter.coe_map, le_principal_iff]
        exact Filter.mem_map.2 (Filter.univ_mem' fun n => abs_le.1 (hb h n)))
    exact ⟨l, by rwa [Ultrafilter.coe_map] at hl⟩
  choose Λ hΛ using hlim
  have hadd : ∀ h₁ h₂, Λ (h₁ + h₂) = Λ h₁ + Λ h₂ := fun h₁ h₂ =>
    tendsto_nhds_unique (hΛ (h₁ + h₂)) (by simpa using (hΛ h₁).add (hΛ h₂))
  have hsmul : ∀ (c : ℝ) h, Λ (c • h) = c • Λ h := fun c h =>
    tendsto_nhds_unique (hΛ (c • h)) (by simpa using (hΛ h).const_mul c)
  have hbd : ∀ h, |Λ h| ≤ C' * ‖h‖ := fun h =>
    le_of_tendsto' (hΛ h).abs fun n => (hb h n).trans_eq (mul_comm _ _)
  let Φ : StrongDual ℝ (StrongDual ℝ E) := LinearMap.mkContinuous
    { toFun := Λ, map_add' := hadd, map_smul' := hsmul } C' fun h => by
      rw [Real.norm_eq_abs]; exact hbd h
  set f : ℕ → StrongDual ℝ E := fun j => (c0eval j).comp T
  have hfw : ∀ z, Tendsto (fun j => f j z) atTop (𝓝 0) := fun z => c0_tendsto (T z)
  have hΦ : Tendsto (fun j => Λ (f j)) atTop (𝓝 0) := hE f hfw Φ
  set y : C₀ := c0mk (fun j => Λ (f j)) hΦ
  have hS : ∀ k : ℕ, ∀ᶠ n in (U : Filter ℕ),
      ∀ j ∈ Finset.range (k + 1), |f j (x n) - Λ (f j)| < 1 / ((k : ℝ) + 1) := fun k =>
    (Finset.eventually_all _).2 fun j _ => by
      have := (hΛ (f j)).eventually
        (Metric.ball_mem_nhds (Λ (f j)) (by positivity : (0:ℝ) < 1 / ((k : ℝ) + 1)))
      filter_upwards [this] with n hn
      rwa [Real.dist_eq] at hn
  have hpick : ∀ k m : ℕ, ∃ n, m < n ∧
      ∀ j ∈ Finset.range (k + 1), |f j (x n) - Λ (f j)| < 1 / ((k : ℝ) + 1) := by
    intro k m
    have hinf : {n | ∀ j ∈ Finset.range (k + 1),
        |f j (x n) - Λ (f j)| < 1 / ((k : ℝ) + 1)}.Infinite :=
      fun hfin => notMem_hyperfilter_of_finite hfin (hS k)
    obtain ⟨n, hn, hmn⟩ := hinf.exists_gt m
    exact ⟨n, hmn, hn⟩
  choose nx hnx_gt hnx using hpick
  set φ : ℕ → ℕ := fun k => Nat.rec (nx 0 0) (fun k p => nx (k + 1) p) k
  have hφs : ∀ k, φ (k + 1) = nx (k + 1) (φ k) := fun k => rfl
  have hφm : StrictMono φ := strictMono_nat_of_lt_succ fun k => by rw [hφs]; exact hnx_gt _ _
  have hφc : ∀ k : ℕ, ∀ j ∈ Finset.range (k + 1),
      |f j (x (φ k)) - Λ (f j)| < 1 / ((k : ℝ) + 1) := by
    intro k
    cases k with
    | zero => exact hnx 0 0
    | succ k => rw [hφs]; exact_mod_cast hnx _ _
  refine ⟨φ, y, hφm, fun g => ?_⟩
  set z : ℕ → C₀ := fun k => T (x (φ k)) - y
  have hzj : ∀ k j, z k j = f j (x (φ k)) - Λ (f j) := fun _ _ => rfl
  have hzc : ∀ j, Tendsto (fun k => z k j) atTop (𝓝 0) := by
    intro j
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ
    refine ⟨max j K, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, hzj]
    have h1 := hφc k j (Finset.mem_range.2 (by omega))
    calc _ < 1 / ((k : ℝ) + 1) := h1
      _ ≤ 1 / ((K : ℝ) + 1) := by
          gcongr; exact_mod_cast (le_max_right j K).trans hk
      _ < δ := hK
  have hzM : ∀ k, ‖z k‖ ≤ ‖T‖ * C' + ‖y‖ := fun k =>
    (norm_sub_le _ _).trans (by gcongr; exact (T.le_opNorm _).trans (by gcongr; exact hC0 _))
  have h2 := (c0_weak_tendsto_zero hzM hzc g).add_const (g y)
  simp only [z, map_sub, sub_add_cancel, zero_add] at h2
  exact h2

/-- **Thesis, Theorem 1.27, (i) ⇔ (iii)**: a Banach space is Grothendieck iff every operator
into `c₀` is weakly (sequentially) compact. -/
theorem thesis_theorem_1_27 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : IsGrothendieck E ↔ ∀ T : E →L[ℝ] C₀, WeaklyCompactOp T :=
  ⟨fun h T => weaklyCompactOp_of_isGrothendieck h T, isGrothendieck_of_weaklyCompactOp⟩

end GM
