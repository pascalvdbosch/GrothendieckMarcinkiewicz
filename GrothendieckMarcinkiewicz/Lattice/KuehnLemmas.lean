import GrothendieckMarcinkiewicz.Lattice.EquiL1
import GrothendieckMarcinkiewicz.Lattice.Prop233
import GrothendieckMarcinkiewicz.Lattice.GrothendieckCriterion
import GrothendieckMarcinkiewicz.Banach.Ch1Thesis
import GrothendieckMarcinkiewicz.Lattice.Dini

/-!
# Lemmas for Kühn's theorem

Let `E` be a Banach lattice with the countable interpolation property and `fₙ → 0` weak* in `E'`.

* `tendsto_zero_of_disjoint_le_abs`: pairwise disjoint positive `d_k ≤ |f_{n_k}|` are weak* null.
  Otherwise Proposition 2.33 gives disjoint `v_m ∈ [0, z]` with `d_{k_m}(v_m) ≥ ε`; by the
  Riesz–Kantorovich formula for `|f|` some `w_m ∈ [0, v_m]` has `|f_{n_{k_m}}(w_m)| ≥ ε/4`, which
  contradicts `eventually_abs_lt_of_cip` (the `w_m` are disjoint in `[0, z]`).
* `tendsto_of_le_mul_abs_apply` (Dodds): `Ψ(fₙ) → 0` for every `Ψ ∈ E''` with
  `|Ψ(g)| ≤ C |g|(x)`. On `E_x ≅ C(K)` (Kakutani) the restrictions of `fₙ` are weak* null and
  satisfy Grothendieck's criterion (Theorem 2.24) by `eventually_abs_lt_of_cip`, so they are
  weakly null in `C(K)'`; `Ψ` factors through the restriction map by Hahn–Banach.
-/

open Filter Topology Set

namespace GM

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

/-- Riesz–Kantorovich for `|F|`: if `|F|(v) ≥ ε` with `v ≥ 0`, then `|F(w)| ≥ ε/4` for some
`w ∈ [0, v]`. -/
theorem LDual.exists_le_abs_apply {F : LDual E} {v : E} (hv : 0 ≤ v) {ε : ℝ}
    (h : ε ≤ |F| v) : ∃ w, 0 ≤ w ∧ w ≤ v ∧ ε / 4 ≤ |F w| := by
  have habs : |F| v = -F v + LDual.pos (F - -F) v := by
    have h0 : |F| = F ⊔ -F := rfl
    rw [h0, LDual.sup_def]; rfl
  by_contra hno
  push Not at hno
  have h2 : LDual.pos (F - -F) v ≤ F v + ε / 2 := by
    refine LDual.pos_apply_le _ hv fun y hy hyv => ?_
    have hA := hno y hy hyv
    have hB := hno (v - y) (sub_nonneg.2 hyv) (sub_le_self _ hy)
    rw [map_sub] at hB
    simp only [LDual.sub_apply, LDual.neg_apply]
    have := le_abs_self (F y)
    have := neg_abs_le (F v - F y)
    linarith
  have hε : 0 < ε := by
    have := hno 0 le_rfl hv
    rw [map_zero, abs_zero] at this; linarith
  linarith

/-- **Lemma K.** Pairwise disjoint positive functionals below `|f_{n_k}|` are weak* null, for a
bounded weak* null `(fₙ)` under countable interpolation. -/
theorem tendsto_zero_of_disjoint_le_abs [CompleteSpace E] (hCI : CountableInterpolation E)
    {f : ℕ → StrongDual ℝ E} {M : ℝ} (hM : ∀ n, ‖f n‖ ≤ M)
    (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 0)) {n : ℕ → ℕ} {d : ℕ → LDual E}
    (hd0 : ∀ k, 0 ≤ d k) (hdis : ∀ i j, i ≠ j → d i ⊓ d j = 0)
    (hdle : ∀ k, d k ≤ |LDual.ofDual (f (n k))|) (z : E) :
    Tendsto (fun k => d k z) atTop (𝓝 0) := by
  suffices hpos : ∀ z : E, 0 ≤ z → Tendsto (fun k => d k z) atTop (𝓝 0) by
    have := (hpos _ (posPart_nonneg z)).sub (hpos _ (negPart_nonneg z))
    simpa [← map_sub, posPart_sub_negPart] using this
  intro z hz
  by_contra hcon
  have hnn : ∀ k, 0 ≤ d k z := fun k => LDual.apply_nonneg (hd0 k) hz
  obtain ⟨δ, hδ, hfreq⟩ : ∃ δ > 0, ∃ᶠ k in atTop, δ ≤ d k z := by
    rw [Metric.tendsto_atTop] at hcon
    push Not at hcon
    obtain ⟨δ, hδ, h⟩ := hcon
    refine ⟨δ, hδ, frequently_atTop.2 fun N => ?_⟩
    obtain ⟨k, hk, hk'⟩ := h N
    exact ⟨k, hk, by rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn k)] at hk'; exact hk'⟩
  obtain ⟨φ, hφ, hφδ⟩ := Filter.extraction_of_frequently_atTop hfreq
  set g : ℕ → StrongDual ℝ E := fun i => LDual.toDual (d (φ i))
  have hgpos : ∀ i, IsPosFun (g i) := fun i => hd0 (φ i)
  have hgdis : ∀ i j, i ≠ j → FDisjoint (g i) (g j) := fun i j hij =>
    (LDual.inf_eq_zero_iff (hd0 _) (hd0 _)).1 (hdis _ _ (hφ.injective.ne hij))
  have hfd : FinitelyDisjoint g := fun N =>
    ⟨Finset.range N, Finset.card_range N, fun i _ j _ hij => hgdis i j hij⟩
  obtain ⟨ν, v, ε, hε, hν, hv, hvdis, hεv⟩ := thesis_prop_2_33 g z δ hδ hz hgpos hfd hφδ
  set N : ℕ → ℕ := fun m => n (φ (ν m))
  have hbig : ∀ m, ∃ w : E, 0 ≤ w ∧ w ≤ v m ∧ ε / 4 ≤ |f (N m) w| := fun m =>
    LDual.exists_le_abs_apply (F := LDual.ofDual (f (N m))) (hv m).1
      ((hεv m).trans ((LDual.le_def.1 (hdle _)) _ (hv m).1))
  choose w hw0 hwv hwε using hbig
  have hwdis : ∀ i j, i ≠ j → w i ⊓ w j = 0 := fun i j hij => by
    have h := hvdis hij
    simp only [LDisjoint, abs_of_nonneg (hv i).1, abs_of_nonneg (hv j).1] at h
    exact le_antisymm (h ▸ inf_le_inf (hwv i) (hwv j)) (le_inf (hw0 i) (hw0 j))
  have hsum : ∀ J, ∑ m ∈ Finset.range J, w m ≤ z :=
    sum_range_le_of_disjoint hw0 hwdis fun m => (hwv m).trans (hv m).2
  obtain ⟨m, hm⟩ := (eventually_abs_lt_of_cip hCI hM hf hw0 hsum (ε / 4) (by positivity)).exists
  exact absurd (hwε m) (not_le.2 (hm (N m)))

/-- `|F|(x) ≤ B` as soon as `F(w) ≤ B` for all `|w| ≤ x`. -/
theorem LDual.abs_apply_le_of {F : LDual E} {x : E} (hx : 0 ≤ x) {B : ℝ}
    (h : ∀ w, |w| ≤ x → F w ≤ B) : |F| x ≤ B := by
  have habs : |F| x = -F x + LDual.pos (F - -F) x := by
    have h0 : |F| = F ⊔ -F := rfl
    rw [h0, LDual.sup_def]; rfl
  have h2 : LDual.pos (F - -F) x ≤ F x + B := by
    refine LDual.pos_apply_le _ hx fun y hy hyx => ?_
    have hw : |y + y - x| ≤ x := abs_le'.2 ⟨by
      have := add_le_add_left hyx y; rw [add_comm] at this
      calc y + y - x ≤ x + x - x := by gcongr
        _ = x := by abel, by
      rw [neg_sub]; exact sub_le_self x (add_nonneg hy hy)⟩
    have := h _ hw
    simp only [LDual.sub_apply, LDual.neg_apply, map_sub, map_add] at this ⊢
    linarith
  linarith

/-- A functional dominated by `‖Λ ·‖` is null along any sequence whose `Λ`-image is weakly null
(Mazur: small convex combinations). -/
theorem tendsto_of_le_mul_norm {W V : Type*} [AddCommGroup W] [Module ℝ W] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (Λ : W →ₗ[ℝ] V) (Ψ : W →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hΨ : ∀ g, |Ψ g| ≤ C * ‖Λ g‖) {a : ℕ → W}
    (ha : ∀ φ : StrongDual ℝ V, Tendsto (fun n => φ (Λ (a n))) atTop (𝓝 0)) :
    Tendsto (fun n => Ψ (a n)) atTop (𝓝 0) := by
  by_contra hcon
  rw [Metric.tendsto_atTop] at hcon
  push Not at hcon
  obtain ⟨δ, hδ, hfr⟩ := hcon
  have h1 : ∃ᶠ n in atTop, δ ≤ |Ψ (a n)| := frequently_atTop.2 fun N => by
    obtain ⟨n, hn, h⟩ := hfr N
    exact ⟨n, hn, by simpa [Real.dist_eq] using h⟩
  have h2 : ∃ᶠ n in atTop, δ ≤ 1 * Ψ (a n) ∨ δ ≤ (-1) * Ψ (a n) := h1.mono fun n hn => by
    rcases le_abs'.1 hn with h | h
    · right; linarith
    · left; linarith
  obtain ⟨s, hs1, hsf⟩ : ∃ s : ℝ, |s| = 1 ∧ ∃ᶠ n in atTop, δ ≤ s * Ψ (a n) := by
    rcases frequently_or_distrib.1 h2 with h | h
    · exact ⟨1, by simp, h⟩
    · exact ⟨-1, by simp, h⟩
  obtain ⟨φ, hφ, hφδ⟩ := Filter.extraction_of_frequently_atTop hsf
  set u : ℕ → V := fun k => Λ (a (φ k))
  have hu : ∀ f : StrongDual ℝ V, Tendsto (fun k => f (u k)) atTop (𝓝 0) := fun f =>
    (ha f).comp hφ.tendsto_atTop
  have h0weak : (0 : WeakSpace ℝ V) ∈ closure (toWeakSpace ℝ V '' convexHull ℝ (range u)) :=
    mem_closure_of_tendsto (tendsto_toWeakSpace_of_forall hu)
      (Eventually.of_forall fun n => ⟨u n, subset_convexHull ℝ _ ⟨n, rfl⟩, rfl⟩)
  rw [← (convex_convexHull ℝ (range u)).toWeakSpace_closure ℝ] at h0weak
  obtain ⟨z, hz, hz0⟩ := h0weak
  have hz0' : z = 0 := (toWeakSpace ℝ V).injective (by rw [hz0, map_zero])
  rw [hz0'] at hz
  obtain ⟨y, hyS, hy⟩ := Metric.mem_closure_iff.1 hz (δ / (C + 1)) (by positivity)
  rw [dist_zero_left] at hy
  obtain ⟨ι, _, w, z', hw0, hw1, hz', rfl⟩ := mem_convexHull_iff_exists_fintype.1 hyS
  choose idx hidx using fun i => hz' i
  set g : W := ∑ i, w i • a (φ (idx i))
  have hΛg : Λ g = ∑ i, w i • z' i := by
    simp only [g, map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [← hidx i]
  have hΨg : δ ≤ s * Ψ g := by
    have : s * Ψ g = ∑ i, w i * (s * Ψ (a (φ (idx i)))) := by
      simp only [g, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    calc δ = ∑ i, w i * δ := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hφδ _) (hw0 i)
  have h3 : δ ≤ |Ψ g| := by
    calc δ ≤ s * Ψ g := hΨg
      _ ≤ |s * Ψ g| := le_abs_self _
      _ = |Ψ g| := by rw [abs_mul, hs1, one_mul]
  have h4 : C * ‖Λ g‖ < δ := by
    rw [hΛg]
    calc C * ‖∑ i, w i • z' i‖ ≤ C * (δ / (C + 1)) := by gcongr
      _ < δ := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
  linarith [hΨ g]

/-- **Dodds' theorem** (for `|Ψ| ≤ C |·|(x)`): under countable interpolation, a bounded weak* null
sequence is null against every functional on `E'` dominated by evaluation of the modulus at a
fixed `x ≥ 0`. -/
theorem tendsto_of_le_mul_abs_apply [CompleteSpace E] (hCI : CountableInterpolation E)
    {f : ℕ → StrongDual ℝ E} {M : ℝ} (hM : ∀ n, ‖f n‖ ≤ M)
    (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 0)) {x : E} (hx : 0 ≤ x)
    (Ψ : StrongDual ℝ (LDual E)) {C : ℝ} (hΨ : ∀ g : LDual E, |Ψ g| ≤ C * |g| x) :
    Tendsto (fun n => Ψ (LDual.ofDual (f n))) atTop (𝓝 0) := by
  have : Fact (0 ≤ x) := ⟨hx⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  -- Kakutani representation of `E_x`
  set e : PIdeal x := PIdeal.unit
  have hunit := PIdeal.hunit (u := x)
  haveI := compactSpace_latHomSet hunit
  set K := latHomSet e
  letI : MeasurableSpace K := borel K
  haveI : BorelSpace K := ⟨rfl⟩
  set S := kakL e
  have hSiso : ∀ y, ‖S y‖ = ‖y‖ := norm_kakS hunit
  have hSinj : Function.Injective S := fun a b hab => by
    have : ‖S (a - b)‖ = 0 := by rw [map_sub, hab, sub_self, norm_zero]
    rw [hSiso, norm_eq_zero, sub_eq_zero] at this; exact this
  have hSsurj : Function.Surjective S := kakS_surjective hunit
  set Se : PIdeal x ≃ₗ[ℝ] C(K, ℝ) := LinearEquiv.ofBijective S ⟨hSinj, hSsurj⟩
  have hSe : ∀ y, Se y = S y := fun y => rfl
  have hSesymm : ∀ h, S (Se.symm h) = h := fun h => by rw [← hSe, Se.apply_symm_apply]
  have hSinf : ∀ a b : PIdeal x, S (a ⊓ b) = S a ⊓ S b := kakS_inf
  have hpos_symm : ∀ h : C(K, ℝ), 0 ≤ h → 0 ≤ Se.symm h := fun h hh =>
    nonneg_of_map_nonneg S.toAddMonoidHom hSinj hSinf (by
      show 0 ≤ S (Se.symm h); rw [hSesymm]; exact hh)
  have hmono_symm : ∀ h h' : C(K, ℝ), h ≤ h' → Se.symm h ≤ Se.symm h' := fun h h' hle => by
    have := hpos_symm (h' - h) (sub_nonneg.2 hle)
    rwa [map_sub, sub_nonneg] at this
  have hS1 : Se.symm 1 = e := hSinj (by rw [hSesymm]; exact (kakS_unit (e := e)).symm)
  -- the embedding `T : C(K) → E`
  set T0 : C(K, ℝ) →ₗ[ℝ] E :=
    { toFun := fun h => (Se.symm h).val
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun c a => by rw [map_smul]; rfl }
  have hT0 : ∀ h, ‖T0 h‖ ≤ ‖x‖ * ‖h‖ := fun h => by
    have := PIdeal.norm_val_le (Se.symm h)
    rw [← hSiso, hSesymm] at this
    show ‖(Se.symm h).val‖ ≤ _
    linarith [mul_comm ‖h‖ ‖x‖]
  set T : C(K, ℝ) →L[ℝ] E := T0.mkContinuous ‖x‖ hT0
  have hT : ∀ h, T h = (Se.symm h).val := fun h => rfl
  have hTnorm : ‖T‖ ≤ ‖x‖ := T0.mkContinuous_norm_le (norm_nonneg _) hT0
  have hTpos : ∀ h, 0 ≤ h → 0 ≤ T h := fun h hh => by
    rw [hT]; exact hpos_symm h hh
  have hTmono : ∀ h h', h ≤ h' → T h ≤ T h' := fun h h' hle => by
    rw [hT, hT]; exact hmono_symm h h' hle
  have hT1 : T 1 = x := by rw [hT, hS1]; rfl
  have hTball : ∀ w : E, |w| ≤ x → ∃ h, ‖h‖ ≤ 1 ∧ T h = w := by
    intro w hw
    have hmem : w ∈ pIdealSub x := ⟨1, by rw [one_smul]; exact hw⟩
    refine ⟨S (PIdeal.mk w hmem), ?_, ?_⟩
    · rw [hSiso, PIdeal.norm_le_one_iff]; exact hw
    · rw [hT, ← hSe, Se.symm_apply_apply]; rfl
  -- the restriction map `Λ : E' → C(K)'`
  set Λ : LDual E →ₗ[ℝ] StrongDual ℝ C(K, ℝ) :=
    { toFun := fun g => (LDual.toDual g).comp T
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hΛ : ∀ g h, Λ g h = g (T h) := fun g h => rfl
  have hΛnorm : ∀ g : LDual E, |g| x ≤ ‖Λ g‖ := fun g =>
    LDual.abs_apply_le_of hx fun w hw => by
      obtain ⟨h, hh, rfl⟩ := hTball w hw
      rw [← hΛ]
      calc Λ g h ≤ ‖Λ g h‖ := Real.le_norm_self _
        _ ≤ ‖Λ g‖ * ‖h‖ := (Λ g).le_opNorm h
        _ ≤ ‖Λ g‖ * 1 := by gcongr
        _ = ‖Λ g‖ := mul_one _
  -- the restricted sequence is weakly null in `C(K)'`
  set b : ℕ → StrongDual ℝ C(K, ℝ) := fun n => Λ (LDual.ofDual (f n))
  have hbstar : ∀ h, Tendsto (fun n => b n h) atTop (𝓝 0) := fun h => hf (T h)
  have hbM : ∀ n, ‖b n‖ ≤ M * ‖x‖ := fun n =>
    ((f n).opNorm_comp_le T).trans (mul_le_mul (hM n) hTnorm (norm_nonneg _) hM0)
  set A : Set (LDual C(K, ℝ)) := range fun n => LDual.ofDual (b n)
  have hbd : ∃ M', ∀ a ∈ A, ‖a‖ ≤ M' := ⟨M * ‖x‖, by rintro _ ⟨n, rfl⟩; exact hbM n⟩
  have hK : IsRelWeaklyCompact (LDual.toDual '' A) := by
    refine (thesis_theorem_2_24 hbd).2 fun h hh1 hhdis γ hγ => ?_
    have habs1 : ∀ m, |h m| ≤ 1 := fun m =>
      (ContinuousMap.norm_le_one_iff_abs_le _).1 (hh1 m).le
    have hpart : ∀ (P : C(K, ℝ) → C(K, ℝ)), (∀ m, 0 ≤ P (h m)) → (∀ m, P (h m) ≤ |h m|) →
        ∀ᶠ m in atTop, ∀ n, |f n (T (P (h m)))| < γ / 2 := by
      intro P hP0 hPle
      have hdis : ∀ i j, i ≠ j → P (h i) ⊓ P (h j) = 0 := fun i j hij =>
        le_antisymm ((inf_le_inf (hPle i) (hPle j)).trans (hhdis i j hij).le)
          (le_inf (hP0 i) (hP0 j))
      refine eventually_abs_lt_of_cip hCI hM hf (fun m => hTpos _ (hP0 m)) (x := x)
        (fun J => ?_) (γ / 2) (half_pos hγ)
      calc ∑ m ∈ Finset.range J, T (P (h m)) = T (∑ m ∈ Finset.range J, P (h m)) :=
            (map_sum T _ _).symm
        _ ≤ T 1 := hTmono _ _
            (sum_range_le_of_disjoint hP0 hdis (fun m => (hPle m).trans (habs1 m)) J)
        _ = x := hT1
    filter_upwards [hpart (fun k => k⁺) (fun m => posPart_nonneg _) (fun m => posPart_le_abs' _),
      hpart (fun k => k⁻) (fun m => negPart_nonneg _) (fun m => negPart_le_abs' _)] with m h1 h2
    rintro _ ⟨n, rfl⟩
    have hsplit : LDual.ofDual (b n) (h m) = f n (T (h m)⁺) - f n (T (h m)⁻) := by
      show f n (T (h m)) = _
      rw [← map_sub, ← map_sub, posPart_sub_negPart]
    rw [hsplit]
    calc |f n (T (h m)⁺) - f n (T (h m)⁻)| ≤ |f n (T (h m)⁺)| + |f n (T (h m)⁻)| :=
          abs_sub _ _
      _ < γ / 2 + γ / 2 := add_lt_add (h1 n) (h2 n)
      _ = γ := add_halves γ
  have hK' : IsRelWeaklyCompact (range b) := by
    have : LDual.toDual '' A = range b := by rw [← Set.range_comp]; rfl
    rwa [this] at hK
  have hweak := tendsto_weak_of_isRelWeaklyCompact (f := b) (f₀ := 0)
    (by simpa using hbstar) hK'
  have hweak' : ∀ Φ : StrongDual ℝ (StrongDual ℝ C(K, ℝ)),
      Tendsto (fun n => Φ (Λ (LDual.ofDual (f n)))) atTop (𝓝 0) := fun Φ => by
    simpa using hweak Φ
  -- `Ψ` factors through `Λ` (Hahn–Banach)
  set C' := max C 0
  have hΨΛ : ∀ g, |Ψ g| ≤ C' * ‖Λ g‖ := fun g =>
    (hΨ g).trans ((mul_le_mul_of_nonneg_right (le_max_left C 0)
      (LDual.apply_nonneg (abs_nonneg g) hx)).trans
      (mul_le_mul_of_nonneg_left (hΛnorm g) (le_max_right C 0)))
  exact tendsto_of_le_mul_norm (V := StrongDual ℝ C(K, ℝ)) Λ (Ψ : LDual E →ₗ[ℝ] ℝ)
    (le_max_right C 0) hΨΛ (fun Φ => hweak' Φ)

end GM
