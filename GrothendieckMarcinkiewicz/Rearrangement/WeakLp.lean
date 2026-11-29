import GrothendieckMarcinkiewicz.Rearrangement.Marcinkiewicz

/-!
# Weak `Lᵖ` (thesis §3.1)

For `f : X → [0, ∞]` and `p > 0` (the thesis has `1 < p < ∞`):

* **Theorem 3.5 (Chebyshev)**: `yᵖ d_f(y) ≤ ∫ fᵖ` (`thesis_theorem_3_5`).
* **Definition 3.6**: `‖f‖'_{p,∞} = inf {C : d_f(y) ≤ (C/y)ᵖ for all y > 0}` (`weakLpQ`).
* **Lemma 3.9**: `‖f‖'_{p,∞} = sup_{y>0} y d_f(y)^{1/p}` (`thesis_lemma_3_9`).
* **Lemma 3.12**: `‖f‖'_{p,∞} = sup_{t>0} t^{1/p} f*(t)` (`thesis_lemma_3_12`).
* **Lemma 3.14**: `‖f + g‖' ≤ 2^{1/p} (‖f‖' + ‖g‖')` (`thesis_lemma_3_14`).
* **Definition 3.19, Lemma 3.20**: `‖f‖_{p,∞} = sup_{t>0} t^{1/p} f**(t)` (`weakLpN`), and
  `‖f‖' ≤ ‖f‖ ≤ p' ‖f‖'` (`thesis_lemma_3_20`); `‖·‖_{p,∞}` is the Marcinkiewicz norm for
  `ψ(t) = t^{1 - 1/p}` (`weakLpN_eq_marcNorm`), so the norm properties and the Fatou property come
  from `Rearrangement/Marcinkiewicz.lean`.
* **Lemma 3.23**: `d_{sup fₙ} ≤ Σ d_{fₙ}` (`thesis_lemma_3_23`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GM

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-! ### Two `sup` lemmas in `[0, ∞]` -/

theorem ENNReal.mul_le_of_forall_lt {c x L : ℝ≥0∞} (h : ∀ r < x, c * r ≤ L) : c * x ≤ L := by
  have hx : x = ⨆ r ∈ Iio x, r := by
    rw [← sSup_eq_iSup, sSup_Iio_eq_self_iff_isSuccPrelimit.2 (Order.IsSuccPrelimit.of_dense x)]
  rw [hx]
  simp_rw [ENNReal.mul_iSup]
  exact iSup₂_le fun r hr => h r hr

theorem ENNReal.mul_rpow_le_of_forall_lt {c x L : ℝ≥0∞} {q : ℝ} (hq : 0 < q)
    (h : ∀ r < x, c * r ^ q ≤ L) : c * x ^ q ≤ L := by
  refine ENNReal.mul_le_of_forall_lt fun r' hr' => ?_
  have h1 : r' ^ q⁻¹ < x := by
    have := ENNReal.rpow_lt_rpow hr' (inv_pos.2 hq)
    rwa [ENNReal.rpow_rpow_inv hq.ne'] at this
  have := h _ h1
  rwa [ENNReal.rpow_inv_rpow hq.ne'] at this

/-! ### Chebyshev and the weak quasi-norm -/

/-- **Thesis, Theorem 3.5 (Chebyshev inequality).** `yᵖ μ{f > y} ≤ ∫ fᵖ`. -/
theorem thesis_theorem_3_5 {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) {p : ℝ} (hp : 0 < p)
    (y : ℝ≥0∞) : y ^ p * distrib μ f y ≤ ∫⁻ x, f x ^ p ∂μ := by
  calc y ^ p * distrib μ f y ≤ y ^ p * μ {x | y ^ p ≤ f x ^ p} := by
        gcongr
        exact measure_mono fun x (hx : y < f x) => ENNReal.rpow_le_rpow hx.le hp.le
    _ ≤ ∫⁻ x, f x ^ p ∂μ := mul_meas_ge_le_lintegral₀ (hf.pow_const p) _

variable (μ) in
/-- **Thesis, Definition 3.6.** The weak `Lᵖ` quasi-norm
`‖f‖'_{p,∞} = inf {C : μ{|f| > y} ≤ (C/y)ᵖ for all y > 0}` (`inf ∅ = ∞`). -/
noncomputable def weakLpQ (p : ℝ) (f : X → ℝ≥0∞) : ℝ≥0∞ :=
  sInf {C | ∀ y : ℝ≥0∞, 0 < y → distrib μ f y ≤ (C / y) ^ p}

theorem distrib_le_iff {f : X → ℝ≥0∞} {p : ℝ} (hp : 0 < p) {y : ℝ≥0∞} (hy : 0 < y)
    (C : ℝ≥0∞) : distrib μ f y ≤ (C / y) ^ p ↔ y * distrib μ f y ^ p⁻¹ ≤ C := by
  rcases eq_or_ne y ∞ with rfl | hytop
  · simp [distrib_top, ENNReal.zero_rpow_of_pos (inv_pos.2 hp)]
  rw [← ENNReal.rpow_le_rpow_iff (inv_pos.2 hp), ENNReal.rpow_rpow_inv hp.ne',
    ENNReal.le_div_iff_mul_le (Or.inl hy.ne') (Or.inl hytop), mul_comm]

/-- **Thesis, Lemma 3.9.** `‖f‖'_{p,∞} = sup_{y>0} y d_f(y)^{1/p}`. -/
theorem thesis_lemma_3_9 {p : ℝ} (hp : 0 < p) (f : X → ℝ≥0∞) :
    weakLpQ μ p f = ⨆ (y : ℝ≥0∞) (_ : 0 < y), y * distrib μ f y ^ p⁻¹ := by
  unfold weakLpQ
  apply le_antisymm
  · exact sInf_le fun y hy => (distrib_le_iff hp hy _).2
      (le_iSup₂ (f := fun y (_ : 0 < y) => y * distrib μ f y ^ p⁻¹) y hy)
  · exact le_sInf fun C hC => iSup₂_le fun y hy => (distrib_le_iff hp hy C).1 (hC y hy)

/-- **Thesis, Lemma 3.12.** `‖f‖'_{p,∞} = sup_{t>0} t^{1/p} f*(t)`. -/
theorem thesis_lemma_3_12 {p : ℝ} (hp : 0 < p) (f : X → ℝ≥0∞) :
    weakLpQ μ p f = ⨆ (t : ℝ) (_ : 0 < t), ENNReal.ofReal t ^ p⁻¹ * rearr μ f t := by
  have hq : 0 < p⁻¹ := inv_pos.2 hp
  rw [thesis_lemma_3_9 hp]
  apply le_antisymm
  · refine iSup₂_le fun y hy => ENNReal.mul_rpow_le_of_forall_lt hq fun r hr => ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [ENNReal.zero_rpow_of_pos hq, mul_zero]; exact bot_le
    have hrtop : r ≠ ∞ := (hr.trans_le le_top).ne
    have hs : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
    have hrs : ENNReal.ofReal r.toReal = r := ENNReal.ofReal_toReal hrtop
    have hlt : y < rearr μ f r.toReal := (lt_rearr_iff f _ y).2 (by rw [hrs]; exact hr)
    calc y * r ^ p⁻¹ ≤ rearr μ f r.toReal * r ^ p⁻¹ := by gcongr
      _ = ENNReal.ofReal r.toReal ^ p⁻¹ * rearr μ f r.toReal := by rw [hrs, mul_comm]
      _ ≤ _ := le_iSup₂ (f := fun (t : ℝ) (_ : 0 < t) => ENNReal.ofReal t ^ p⁻¹ * rearr μ f t)
          r.toReal hs
  · refine iSup₂_le fun t ht => ENNReal.mul_le_of_forall_lt fun a ha => ?_
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [mul_zero]; exact bot_le
    have hlt : ENNReal.ofReal t < distrib μ f a := (lt_rearr_iff f t a).1 ha
    calc ENNReal.ofReal t ^ p⁻¹ * a ≤ distrib μ f a ^ p⁻¹ * a := by
          gcongr
      _ = a * distrib μ f a ^ p⁻¹ := mul_comm _ _
      _ ≤ _ := le_iSup₂ (f := fun (y : ℝ≥0∞) (_ : 0 < y) => y * distrib μ f y ^ p⁻¹) a
          (pos_iff_ne_zero.2 ha0)

/-- **Thesis, Lemma 3.14.** The quasi-triangle inequality `‖f + g‖' ≤ 2^{1/p} (‖f‖' + ‖g‖')`. -/
theorem thesis_lemma_3_14 {p : ℝ} (hp : 0 < p) (f g : X → ℝ≥0∞) :
    weakLpQ μ p (f + g) ≤ 2 ^ p⁻¹ * (weakLpQ μ p f + weakLpQ μ p g) := by
  have hq : 0 ≤ p⁻¹ := (inv_pos.2 hp).le
  rw [thesis_lemma_3_12 hp, thesis_lemma_3_12 hp, thesis_lemma_3_12 hp]
  refine iSup₂_le fun t ht => ?_
  have h13 := thesis_lemma_3_13 (μ := μ) f g (half_pos ht).le (half_pos ht).le
  rw [add_halves] at h13
  have hsplit : ENNReal.ofReal t ^ p⁻¹ = 2 ^ p⁻¹ * ENNReal.ofReal (t / 2) ^ p⁻¹ := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hq]
    congr 1
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  calc ENNReal.ofReal t ^ p⁻¹ * rearr μ (f + g) t
      ≤ ENNReal.ofReal t ^ p⁻¹ * (rearr μ f (t / 2) + rearr μ g (t / 2)) := by gcongr
    _ = 2 ^ p⁻¹ * (ENNReal.ofReal (t / 2) ^ p⁻¹ * rearr μ f (t / 2) +
          ENNReal.ofReal (t / 2) ^ p⁻¹ * rearr μ g (t / 2)) := by
        rw [hsplit, mul_assoc, mul_add]
    _ ≤ 2 ^ p⁻¹ * ((⨆ (t : ℝ) (_ : 0 < t), ENNReal.ofReal t ^ p⁻¹ * rearr μ f t) +
          ⨆ (t : ℝ) (_ : 0 < t), ENNReal.ofReal t ^ p⁻¹ * rearr μ g t) := by
        gcongr
        · exact le_iSup₂ (f := fun (s : ℝ) (_ : 0 < s) => ENNReal.ofReal s ^ p⁻¹ * rearr μ f s)
            (t / 2) (half_pos ht)
        · exact le_iSup₂ (f := fun (s : ℝ) (_ : 0 < s) => ENNReal.ofReal s ^ p⁻¹ * rearr μ g s)
            (t / 2) (half_pos ht)

/-! ### The norm `‖·‖_{p,∞}` -/

variable (μ) in
/-- **Thesis, Definition 3.19.** `‖f‖_{p,∞} = sup_{t>0} t^{1/p} f**(t)`. -/
noncomputable def weakLpN (p : ℝ) (f : X → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t), ENNReal.ofReal t ^ p⁻¹ * maxFun μ f t

/-- `∫₀ᵗ s^{-q} ds = t^{1-q}/(1-q)`. -/
theorem lintegral_Ioc_inv_rpow {q : ℝ} (_hq0 : 0 ≤ q) (hq1 : q < 1) {t : ℝ} (ht : 0 < t) :
    ∫⁻ s in Ioc 0 t, (ENNReal.ofReal s ^ q)⁻¹ = ENNReal.ofReal (t ^ (1 - q) / (1 - q)) := by
  have hcongr : ∀ s ∈ Ioc (0 : ℝ) t, (ENNReal.ofReal s ^ q)⁻¹ = ENNReal.ofReal (s ^ (-q)) := by
    intro s hs
    rw [ENNReal.ofReal_rpow_of_pos hs.1, ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hs.1 q),
      Real.rpow_neg hs.1.le]
  rw [setLIntegral_congr_fun measurableSet_Ioc hcongr]
  have hint : IntegrableOn (fun s : ℝ => s ^ (-q)) (Ioc 0 t) := by
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (r := -q) (by linarith)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).1 this
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => Real.rpow_nonneg hs.1.le _)]
  congr 1
  rw [← intervalIntegral.integral_of_le ht.le, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith), sub_zero]
  congr 1 <;> ring_nf

/-- **Thesis, Lemma 3.20.** `‖f‖'_{p,∞} ≤ ‖f‖_{p,∞} ≤ p' ‖f‖'_{p,∞}` for `1 < p`. -/
theorem thesis_lemma_3_20 {p : ℝ} (hp : 1 < p) (f : X → ℝ≥0∞) :
    weakLpQ μ p f ≤ weakLpN μ p f ∧
      weakLpN μ p f ≤ ENNReal.ofReal (p / (p - 1)) * weakLpQ μ p f := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < p⁻¹ := inv_pos.2 hp0
  have hq1 : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  rw [thesis_lemma_3_12 hp0]
  set W := ⨆ (t : ℝ) (_ : 0 < t), ENNReal.ofReal t ^ p⁻¹ * rearr μ f t
  constructor
  · refine iSup₂_le fun t ht => le_trans ?_
      (le_iSup₂ (f := fun (s : ℝ) (_ : 0 < s) => ENNReal.ofReal s ^ p⁻¹ * maxFun μ f s) t ht)
    gcongr
    exact rearr_le_maxFun f ht
  · refine iSup₂_le fun t ht => ?_
    -- `f*(s) ≤ s^{-1/p} W`
    have hpt : ∀ s ∈ Ioc (0 : ℝ) t, rearr μ f s ≤ (ENNReal.ofReal s ^ p⁻¹)⁻¹ * W := by
      intro s hs
      have h1 : ENNReal.ofReal s ^ p⁻¹ * rearr μ f s ≤ W :=
        le_iSup₂ (f := fun (s : ℝ) (_ : 0 < s) => ENNReal.ofReal s ^ p⁻¹ * rearr μ f s) s hs.1
      have hne0 : ENNReal.ofReal s ^ p⁻¹ ≠ 0 :=
        (ENNReal.rpow_pos (by simpa using hs.1) ENNReal.ofReal_ne_top).ne'
      have hnetop : ENNReal.ofReal s ^ p⁻¹ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq.le
        ENNReal.ofReal_ne_top
      calc rearr μ f s = (ENNReal.ofReal s ^ p⁻¹)⁻¹ * (ENNReal.ofReal s ^ p⁻¹ * rearr μ f s) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
        _ ≤ _ := by gcongr
    have hmeas : Measurable fun s : ℝ => (ENNReal.ofReal s ^ p⁻¹)⁻¹ :=
      (ENNReal.measurable_ofReal.pow_const _).inv
    have hint : ∫⁻ s in Ioc 0 t, rearr μ f s ≤ ENNReal.ofReal (t ^ (1 - p⁻¹) / (1 - p⁻¹)) * W := by
      calc ∫⁻ s in Ioc 0 t, rearr μ f s ≤ ∫⁻ s in Ioc 0 t, (ENNReal.ofReal s ^ p⁻¹)⁻¹ * W :=
            setLIntegral_mono' measurableSet_Ioc hpt
        _ = _ := by rw [lintegral_mul_const _ hmeas, lintegral_Ioc_inv_rpow hq.le hq1 ht]
    have hkey : ENNReal.ofReal t ^ p⁻¹ * (ENNReal.ofReal t)⁻¹ *
        ENNReal.ofReal (t ^ (1 - p⁻¹) / (1 - p⁻¹)) = ENNReal.ofReal (p / (p - 1)) := by
      rw [ENNReal.ofReal_rpow_of_pos ht, ← ENNReal.ofReal_inv_of_pos ht,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht.le _) (inv_nonneg.2 ht.le))]
      congr 1
      have h1 : t ^ p⁻¹ * t ^ (1 - p⁻¹) = t := by
        rw [← Real.rpow_add ht, add_sub_cancel, Real.rpow_one]
      have hp1 : p - 1 ≠ 0 := by linarith
      have h2 : 1 - p⁻¹ = (p - 1) / p := by field_simp
      calc t ^ p⁻¹ * t⁻¹ * (t ^ (1 - p⁻¹) / (1 - p⁻¹))
          = (t ^ p⁻¹ * t ^ (1 - p⁻¹)) * t⁻¹ / (1 - p⁻¹) := by ring
        _ = p / (p - 1) := by rw [h1, mul_inv_cancel₀ ht.ne', h2]; field_simp
    calc ENNReal.ofReal t ^ p⁻¹ * maxFun μ f t
        = ENNReal.ofReal t ^ p⁻¹ * ((ENNReal.ofReal t)⁻¹ * ∫⁻ s in Ioc 0 t, rearr μ f s) := rfl
      _ ≤ ENNReal.ofReal t ^ p⁻¹ * ((ENNReal.ofReal t)⁻¹ *
            (ENNReal.ofReal (t ^ (1 - p⁻¹) / (1 - p⁻¹)) * W)) := by gcongr
      _ = ENNReal.ofReal (p / (p - 1)) * W := by rw [← hkey]; ring

/-- `‖·‖_{p,∞}` is the Marcinkiewicz norm for `ψ(t) = t^{1 - 1/p}` (thesis, after
Definition 3.28): `L^{p,∞} = M_ψ`. -/
theorem weakLpN_eq_marcNorm {p : ℝ} (f : X → ℝ≥0∞) :
    weakLpN μ p f = marcNorm μ (fun t => t ^ (1 - p⁻¹)) f := by
  unfold weakLpN marcNorm maxFun
  refine iSup_congr fun t => iSup_congr fun ht => ?_
  rw [← mul_assoc]
  congr 1
  rw [ENNReal.ofReal_rpow_of_pos ht, ← ENNReal.ofReal_inv_of_pos ht,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
    ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos ht _)]
  congr 1
  rw [← Real.rpow_neg ht.le, show t⁻¹ = t ^ (-1 : ℝ) from (Real.rpow_neg_one t).symm,
    ← Real.rpow_add ht]
  congr 1; ring

/-- **Thesis, Lemma 3.23.** `d_{sup fₙ} ≤ Σ d_{fₙ}`. -/
theorem thesis_lemma_3_23 (f : ℕ → X → ℝ≥0∞) (y : ℝ≥0∞) :
    distrib μ (⨆ n, f n) y ≤ ∑' n, distrib μ (f n) y := by
  have : {x | y < (⨆ n, f n) x} = ⋃ n, {x | y < f n x} := by
    ext x; simp [iSup_apply, lt_iSup_iff]
  unfold distrib
  rw [this]
  exact measure_iUnion_le _

/-- **Hardy–Littlewood inequality** (in the form used for Theorem 3.25): `∫_A f ≤ ∫₀^{μ(A)} f*`,
from the truncation formula. -/
theorem setLIntegral_le_lintegral_rearr_of_le [SFinite μ] {f : X → ℝ≥0∞} (hf : Measurable f)
    {A : Set X} {t : ℝ} (ht : 0 ≤ t) (hA : μ A ≤ ENNReal.ofReal t) :
    ∫⁻ x in A, f x ∂μ ≤ ∫⁻ s in Ioc 0 t, rearr μ f s := by
  rw [lintegral_Ioc_rearr_eq_iInf hf ht]
  refine le_iInf fun c => ?_
  calc ∫⁻ x in A, f x ∂μ ≤ ∫⁻ x in A, ((f x - c) + c) ∂μ := lintegral_mono fun x => le_tsub_add
    _ = ∫⁻ x in A, (f x - c) ∂μ + c * μ A := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ x, (f x - c) ∂μ + ENNReal.ofReal t * c := by
        rw [mul_comm c]
        exact add_le_add (setLIntegral_le_lintegral _ _) (mul_le_mul_left hA c)

/-- **Thesis, Theorem 3.25, inequality `≥`.** `sup_{0 < μ(A) < ∞} μ(A)^{-1/p'} ∫_A f ≤ ‖f‖_{p,∞}`. -/
theorem thesis_theorem_3_25_le [SFinite μ] {p : ℝ} {f : X → ℝ≥0∞}
    (hf : Measurable f) :
    ⨆ (A : Set X) (_ : 0 < μ A) (_ : μ A < ∞), (μ A ^ (1 - p⁻¹))⁻¹ * ∫⁻ x in A, f x ∂μ ≤
      weakLpN μ p f := by
  refine iSup_le fun A => iSup_le fun hA0 => iSup_le fun hAtop => ?_
  set t := (μ A).toReal
  have ht : 0 < t := ENNReal.toReal_pos hA0.ne' hAtop.ne
  have hAt : μ A = ENNReal.ofReal t := (ENNReal.ofReal_toReal hAtop.ne).symm
  have hHL := setLIntegral_le_lintegral_rearr_of_le hf ht.le hAt.le
  refine le_trans ?_ (le_iSup₂ (f := fun (s : ℝ) (_ : 0 < s) =>
    ENNReal.ofReal s ^ p⁻¹ * maxFun μ f s) t ht)
  have hkey : (μ A ^ (1 - p⁻¹))⁻¹ = ENNReal.ofReal t ^ p⁻¹ * (ENNReal.ofReal t)⁻¹ := by
    rw [hAt, ENNReal.ofReal_rpow_of_pos ht, ENNReal.ofReal_rpow_of_pos ht,
      ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos ht _),
      ← ENNReal.ofReal_inv_of_pos ht, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
    congr 1
    rw [← Real.rpow_neg ht.le, show t⁻¹ = t ^ (-1 : ℝ) from (Real.rpow_neg_one t).symm,
      ← Real.rpow_add ht]
    congr 1; ring
  rw [hkey, mul_assoc]
  unfold maxFun
  gcongr

/-- In a σ-finite space, between `B` (finite measure) and a superset `D` of measure `> t` there is a
measurable set of finite measure `> t`. -/
theorem exists_between_measure [SigmaFinite μ] {B D : Set X} (hB : MeasurableSet B) (hD : MeasurableSet D)
    (hBD : B ⊆ D) (hBfin : μ B < ∞) {t : ℝ≥0∞} (hDt : t < μ D) :
    ∃ C, MeasurableSet C ∧ B ⊆ C ∧ C ⊆ D ∧ t < μ C ∧ μ C < ∞ := by
  set Cn : ℕ → Set X := fun n => B ∪ (D ∩ spanningSets μ n)
  have hmono : Monotone Cn := fun m n h =>
    union_subset_union_right _ (inter_subset_inter_right _ (monotone_spanningSets μ h))
  have hU : (⋃ n, Cn n) = D := by
    apply subset_antisymm
    · exact iUnion_subset fun n => union_subset hBD inter_subset_left
    · intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.1 (by rw [iUnion_spanningSets μ]; exact mem_univ x)
      exact mem_iUnion.2 ⟨n, Or.inr ⟨hx, hn⟩⟩
  have hlim : Tendsto (fun n => μ (Cn n)) atTop (𝓝 (μ D)) := by
    rw [← hU]; exact tendsto_measure_iUnion_atTop hmono
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hDt)).exists
  refine ⟨Cn n, hB.union (hD.inter (measurableSet_spanningSets μ n)), subset_union_left,
    union_subset hBD inter_subset_left, hn, ?_⟩
  exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hBfin,
    (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)⟩)

theorem setLIntegral_add_le_of_subset {f : X → ℝ≥0∞} {B C : Set X} (hBm : MeasurableSet B)
    (hCm : MeasurableSet C) (hBC : B ⊆ C) {s : ℝ≥0∞} (hCs : ∀ x ∈ C, s < f x) :
    ∫⁻ x in B, f x ∂μ + s * μ (C \ B) ≤ ∫⁻ x in C, f x ∂μ := by
  calc ∫⁻ x in B, f x ∂μ + s * μ (C \ B) ≤ ∫⁻ x in B, f x ∂μ + ∫⁻ x in C \ B, f x ∂μ := by
        gcongr
        rw [← setLIntegral_const]
        exact setLIntegral_mono' (hCm.diff hBm) fun x hx => (hCs x hx.1).le
    _ = ∫⁻ x in B ∪ (C \ B), f x ∂μ :=
        (lintegral_union (hCm.diff hBm) disjoint_sdiff_right).symm
    _ = _ := by rw [union_sdiff_cancel hBC]

/-- The real-variable step of Theorem 3.25 (concavity of `r ↦ r^q`). -/
theorem real_step_3_25 {K b m s S t q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hb0 : 0 ≤ b)
    (hs0 : 0 ≤ s) (hS0 : 0 ≤ S) (hbt : b ≤ t) (htm : t < m)
    (e1 : K + s * (m - b) ≤ S * m ^ q) (e2 : K ≤ S * b ^ q) : K + s * (t - b) ≤ S * t ^ q := by
  have hm0 : 0 ≤ m := by linarith
  set θ := (m - t) / (m - b) with hθdef
  have hmb : 0 < m - b := by linarith
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hmb.le
  have hθ1 : 1 - θ = (t - b) / (m - b) := by
    rw [hθdef, eq_div_iff hmb.ne', sub_mul, div_mul_cancel₀ _ hmb.ne']; ring
  have hθ1' : 0 ≤ 1 - θ := by rw [hθ1]; exact div_nonneg (by linarith) hmb.le
  have hcomb : θ * b + (1 - θ) * m = t := by
    have : θ * (m - b) = m - t := by rw [hθdef, div_mul_cancel₀ _ hmb.ne']
    linear_combination -this
  have hconc := (Real.concaveOn_rpow hq0 hq1).2 (mem_Ici.2 hb0) (mem_Ici.2 hm0) hθ0 hθ1'
    (by ring)
  simp only [smul_eq_mul] at hconc
  rw [hcomb] at hconc
  have h1 : (1 - θ) * (m - b) = t - b := by rw [hθ1, div_mul_cancel₀ _ hmb.ne']
  have hid : K + s * (t - b) = θ * K + (1 - θ) * (K + s * (m - b)) := by
    linear_combination (-s) * h1
  rw [hid]
  calc θ * K + (1 - θ) * (K + s * (m - b)) ≤ θ * (S * b ^ q) + (1 - θ) * (S * m ^ q) := by
        gcongr
    _ = S * (θ * b ^ q + (1 - θ) * m ^ q) := by ring
    _ ≤ S * t ^ q := by gcongr

/-- The same step in `[0, ∞]`. -/
theorem ennreal_step_3_25 {K b m s S : ℝ≥0∞} {t q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht : 0 < t)
    (hK : K ≠ ∞) (hm : m ≠ ∞) (hs : s ≠ ∞) (hS : S ≠ ∞) (hbt : b ≤ ENNReal.ofReal t)
    (htm : ENNReal.ofReal t < m) (e1 : K + s * (m - b) ≤ S * m ^ q) (e2 : K ≤ S * b ^ q) :
    K + s * (ENNReal.ofReal t - b) ≤ S * ENNReal.ofReal t ^ q := by
  have hb : b ≠ ∞ := (hbt.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨Kr, hKr0, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ K = ENNReal.ofReal r :=
    ⟨K.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hK).symm⟩
  obtain ⟨br, hbr0, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ b = ENNReal.ofReal r :=
    ⟨b.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hb).symm⟩
  obtain ⟨mr, hmr0, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ m = ENNReal.ofReal r :=
    ⟨m.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hm).symm⟩
  obtain ⟨sr, hsr0, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ s = ENNReal.ofReal r :=
    ⟨s.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hs).symm⟩
  obtain ⟨Sr, hSr0, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ S = ENNReal.ofReal r :=
    ⟨S.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hS).symm⟩
  have hbt' : br ≤ t := (ENNReal.ofReal_le_ofReal_iff ht.le).1 hbt
  have htm' : t < mr := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).1 htm
  rw [← ENNReal.ofReal_sub _ hbr0, ← ENNReal.ofReal_mul hsr0,
    ← ENNReal.ofReal_add hKr0 (mul_nonneg hsr0 (by linarith)),
    ENNReal.ofReal_rpow_of_nonneg hmr0 hq0, ← ENNReal.ofReal_mul hSr0] at e1
  rw [ENNReal.ofReal_rpow_of_nonneg hbr0 hq0, ← ENNReal.ofReal_mul hSr0] at e2
  rw [← ENNReal.ofReal_sub _ hbr0, ← ENNReal.ofReal_mul hsr0,
    ← ENNReal.ofReal_add hKr0 (mul_nonneg hsr0 (by linarith)),
    ENNReal.ofReal_rpow_of_nonneg ht.le hq0, ← ENNReal.ofReal_mul hSr0]
  have e1' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hSr0 (Real.rpow_nonneg hmr0 _))).1 e1
  have e2' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hSr0 (Real.rpow_nonneg hbr0 _))).1 e2
  exact ENNReal.ofReal_le_ofReal
    (real_step_3_25 hq0 hq1 hbr0 hsr0 hSr0 hbt' htm' e1' e2')

/-- **Thesis, Theorem 3.25.** For σ-finite `μ` and `1 < p`,
`‖f‖_{p,∞} = sup_{0 < μ(A) < ∞} μ(A)^{-1/p'} ∫_A f`. The thesis proves `≤` through non-atomic
measure spaces (Proposition 3.24) and the product with `[0, 1]`; here, the truncation formula at
`λ = f*(t)` and concavity of `r ↦ r^{1/p'}` between `{f > λ}` and a slightly larger set suffice. -/
theorem thesis_theorem_3_25 [SigmaFinite μ] {p : ℝ} (hp : 1 < p) {f : X → ℝ≥0∞}
    (hf : Measurable f) :
    weakLpN μ p f =
      ⨆ (A : Set X) (_ : 0 < μ A) (_ : μ A < ∞), (μ A ^ (1 - p⁻¹))⁻¹ * ∫⁻ x in A, f x ∂μ := by
  refine le_antisymm ?_ (thesis_theorem_3_25_le hf)
  set S := ⨆ (A : Set X) (_ : 0 < μ A) (_ : μ A < ∞), (μ A ^ (1 - p⁻¹))⁻¹ * ∫⁻ x in A, f x ∂μ
  set q := 1 - p⁻¹ with hqdef
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by have := inv_lt_one_of_one_lt₀ hp; linarith
  have hq1 : q < 1 := by have := inv_pos.2 hp0; linarith
  -- `∫_A f ≤ S μ(A)^q`
  have hfact : ∀ A, μ A < ∞ → ∫⁻ x in A, f x ∂μ ≤ S * μ A ^ q := by
    intro A hAtop
    rcases eq_or_ne (μ A) 0 with h0 | h0
    · rw [setLIntegral_measure_zero _ _ h0]; exact bot_le
    have hne0 : μ A ^ q ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) hAtop.ne).ne'
    have hnetop : μ A ^ q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq0.le hAtop.ne
    have h1 : (μ A ^ q)⁻¹ * ∫⁻ x in A, f x ∂μ ≤ S := by
      refine le_trans ?_ (le_iSup _ A)
      refine le_trans ?_ (le_iSup _ (pos_iff_ne_zero.2 h0))
      exact le_iSup (fun _ : μ A < ∞ => (μ A ^ q)⁻¹ * ∫⁻ x in A, f x ∂μ) hAtop
    calc ∫⁻ x in A, f x ∂μ = μ A ^ q * ((μ A ^ q)⁻¹ * ∫⁻ x in A, f x ∂μ) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hne0 hnetop, one_mul]
      _ ≤ μ A ^ q * S := by gcongr
      _ = S * μ A ^ q := mul_comm _ _
  refine iSup₂_le fun t ht => ?_
  -- it suffices that `∫₀ᵗ f* ≤ S t^q`
  suffices hL : ∫⁻ s in Ioc 0 t, rearr μ f s ≤ S * ENNReal.ofReal t ^ q by
    have hkey : ENNReal.ofReal t ^ p⁻¹ * (ENNReal.ofReal t)⁻¹ * ENNReal.ofReal t ^ q = 1 := by
      rw [ENNReal.ofReal_rpow_of_pos ht, ENNReal.ofReal_rpow_of_pos ht,
        ← ENNReal.ofReal_inv_of_pos ht, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht.le _) (inv_nonneg.2 ht.le)),
        ← ENNReal.ofReal_one]
      congr 1
      have : t ^ p⁻¹ * t ^ q = t := by rw [← Real.rpow_add ht, hqdef]; ring_nf; exact Real.rpow_one t
      calc t ^ p⁻¹ * t⁻¹ * t ^ q = (t ^ p⁻¹ * t ^ q) * t⁻¹ := by ring
        _ = 1 := by rw [this, mul_inv_cancel₀ ht.ne']
    calc ENNReal.ofReal t ^ p⁻¹ * maxFun μ f t
        = ENNReal.ofReal t ^ p⁻¹ * ((ENNReal.ofReal t)⁻¹ * ∫⁻ s in Ioc 0 t, rearr μ f s) := rfl
      _ ≤ ENNReal.ofReal t ^ p⁻¹ * ((ENNReal.ofReal t)⁻¹ * (S * ENNReal.ofReal t ^ q)) := by
          gcongr
      _ = S * (ENNReal.ofReal t ^ p⁻¹ * (ENNReal.ofReal t)⁻¹ * ENNReal.ofReal t ^ q) := by ring
      _ = S := by rw [hkey, mul_one]
  rcases eq_or_ne S ∞ with hS | hS
  · rw [hS, ENNReal.top_mul (ENNReal.rpow_pos (by simpa using ht) ENNReal.ofReal_ne_top).ne']
    exact le_top
  set lam := rearr μ f t
  set B := {x | lam < f x}
  have hBm : MeasurableSet B := measurableSet_lt measurable_const hf
  have hb : μ B ≤ ENNReal.ofReal t := distrib_rearr_le f t
  have hbfin : μ B < ∞ := hb.trans_lt ENNReal.ofReal_lt_top
  have htq : ENNReal.ofReal t ^ q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top
  -- sets of measure `> t` between `B` and `{f > s}` for `s < λ`
  have hC : ∀ s < lam, ∃ C, MeasurableSet C ∧ B ⊆ C ∧ C ⊆ {x | s < f x} ∧
      ENNReal.ofReal t < μ C ∧ μ C < ∞ := fun s hs =>
    exists_between_measure hBm (measurableSet_lt measurable_const hf)
      (fun x (hx : lam < f x) => hs.trans hx) hbfin ((lt_rearr_iff f t s).1 hs)
  -- the case `λ = ∞` forces `S = ∞`
  have htpos : (0 : ℝ≥0∞) < ENNReal.ofReal t := by simpa using ht
  rcases eq_or_ne lam ∞ with hlam | hlam
  · exfalso
    have hc0 : ENNReal.ofReal t ^ p⁻¹ ≠ 0 := (ENNReal.rpow_pos htpos ENNReal.ofReal_ne_top).ne'
    have hbound : ∀ n : ℕ, (n : ℝ≥0∞) * ENNReal.ofReal t ^ p⁻¹ ≤ S := by
      intro n
      obtain ⟨C, hCm, hBC, hCs, hCt, hCfin⟩ := hC n (by rw [hlam]; exact ENNReal.natCast_lt_top n)
      have hC0 : μ C ≠ 0 := (htpos.trans hCt).ne'
      have h2 : (n : ℝ≥0∞) * μ C ≤ S * μ C ^ q := by
        refine le_trans ?_ (hfact C hCfin)
        rw [← setLIntegral_const]
        exact setLIntegral_mono' hCm fun x hx => (hCs hx).le
      have hsplit : μ C = μ C ^ q * μ C ^ p⁻¹ := by
        rw [← ENNReal.rpow_add _ _ hC0 hCfin.ne, hqdef, sub_add_cancel, ENNReal.rpow_one]
      have hq0' : μ C ^ q ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hC0) hCfin.ne).ne'
      have hqtop : μ C ^ q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq0.le hCfin.ne
      have h3 : (n : ℝ≥0∞) * μ C ^ p⁻¹ ≤ S := by
        have h2' : (n : ℝ≥0∞) * μ C ^ p⁻¹ * μ C ^ q ≤ S * μ C ^ q := by
          calc (n : ℝ≥0∞) * μ C ^ p⁻¹ * μ C ^ q = n * μ C := by
                rw [mul_assoc, mul_comm (μ C ^ p⁻¹), ← hsplit]
            _ ≤ S * μ C ^ q := h2
        calc (n : ℝ≥0∞) * μ C ^ p⁻¹ = (n * μ C ^ p⁻¹ * μ C ^ q) * (μ C ^ q)⁻¹ := by
              rw [mul_assoc, ENNReal.mul_inv_cancel hq0' hqtop, mul_one]
          _ ≤ (S * μ C ^ q) * (μ C ^ q)⁻¹ := by gcongr
          _ = S := by rw [mul_assoc, ENNReal.mul_inv_cancel hq0' hqtop, mul_one]
      calc (n : ℝ≥0∞) * ENNReal.ofReal t ^ p⁻¹ ≤ n * μ C ^ p⁻¹ := by
            gcongr
      _ ≤ S := h3
    have hlim : Tendsto (fun n : ℕ => (n : ℝ≥0∞) * ENNReal.ofReal t ^ p⁻¹) atTop
        (𝓝 (∞ * ENNReal.ofReal t ^ p⁻¹)) :=
      ENNReal.Tendsto.mul_const ENNReal.tendsto_nat_nhds_top (Or.inl ENNReal.top_ne_zero)
    have := le_of_tendsto' hlim hbound
    rw [ENNReal.top_mul hc0, top_le_iff] at this
    exact hS this
  -- `λ < ∞`: the truncation formula at `λ`
  set K := ∫⁻ x in B, f x ∂μ
  have hKle : K ≤ S * μ B ^ q := hfact B hbfin
  have hKtop : K ≠ ∞ := (hKle.trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hS)
    (ENNReal.rpow_lt_top_of_nonneg hq0.le hbfin.ne))).ne
  have hStq : S * μ B ^ q ≤ S * ENNReal.ofReal t ^ q := by
    gcongr
  set δ := ENNReal.ofReal t - μ B
  have hstep : K + lam * δ ≤ S * ENNReal.ofReal t ^ q := by
    rcases eq_or_ne lam 0 with hl0 | hl0
    · rw [hl0, zero_mul, add_zero]; exact hKle.trans hStq
    have hKR : K ≤ S * ENNReal.ofReal t ^ q := hKle.trans hStq
    suffices h : δ * lam ≤ S * ENNReal.ofReal t ^ q - K by
      rw [mul_comm]; exact add_le_of_le_tsub_left_of_le hKR h
    refine ENNReal.mul_le_of_forall_lt fun s hs => ?_
    refine AddLECancellable.le_tsub_of_add_le_left (ENNReal.cancel_of_ne hKtop) ?_
    obtain ⟨C, hCm, hBC, hCs, hCt, hCfin⟩ := hC s hs
    have h1 := (setLIntegral_add_le_of_subset hBm hCm hBC (fun x hx => hCs hx)).trans
      (hfact C hCfin)
    rw [measure_sdiff hBC hBm.nullMeasurableSet hbfin.ne] at h1
    rw [mul_comm]
    exact ennreal_step_3_25 hq0.le hq1.le ht hKtop hCfin.ne (hs.trans_le le_top).ne hS hb hCt
      h1 hKle
  -- the truncation formula
  have htrunc := lintegral_Ioc_rearr_eq_iInf (μ := μ) hf ht.le
  have hval : ∫⁻ x, (f x - lam) ∂μ + ENNReal.ofReal t * lam = K + lam * δ := by
    have hsupp : ∫⁻ x, (f x - lam) ∂μ = ∫⁻ x in B, (f x - lam) ∂μ := by
      rw [← lintegral_indicator hBm]
      congr 1; funext x
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, tsub_eq_zero_of_le (not_lt.1 hx)]
    have hK : ∫⁻ x in B, (f x - lam) ∂μ + lam * μ B = K := by
      rw [← setLIntegral_const, ← lintegral_add_right' _ aemeasurable_const]
      refine setLIntegral_congr_fun hBm fun x hx => tsub_add_cancel_of_le (le_of_lt hx)
    have ht' : ENNReal.ofReal t = μ B + δ := (add_tsub_cancel_of_le hb).symm
    rw [hsupp, ht', mul_comm, mul_add, ← add_assoc, hK]
  calc ∫⁻ s in Ioc 0 t, rearr μ f s ≤ ∫⁻ x, (f x - lam) ∂μ + ENNReal.ofReal t * lam := by
        rw [htrunc]; exact iInf_le _ lam
    _ = K + lam * δ := hval
    _ ≤ _ := hstep

theorem tsub_add_tsub_le_add_tsub (u v c : ℝ≥0∞) : (u - c) + (v - c) ≤ (u + v) - c := by
  rcases le_total u c with h | h
  · rw [tsub_eq_zero_of_le h, zero_add]; exact tsub_le_tsub_right le_add_self c
  · rcases eq_or_ne c ∞ with rfl | hc
    · simp
    refine AddLECancellable.le_tsub_of_add_le_right (ENNReal.cancel_of_ne hc) ?_
    calc (u - c) + (v - c) + c ≤ (u - c) + v + c := by gcongr; exact tsub_le_self
      _ = (u - c + c) + v := by ring
      _ = u + v := by rw [tsub_add_cancel_of_le h]

/-- **Thesis, Lemma 3.26.** `∫₀^{t₁} u* + ∫₀^{t₂} v* ≤ ∫₀^{t₁+t₂} (u + v)*`, for every s-finite
measure (the thesis proves it on `(0, ∞)` through Proposition 3.24; here it follows from the
truncation formula and `(u - c)⁺ + (v - c)⁺ ≤ (u + v - c)⁺`). -/
theorem thesis_lemma_3_26 [SFinite μ] {u v : X → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    (∫⁻ s in Ioc 0 t₁, rearr μ u s) + (∫⁻ s in Ioc 0 t₂, rearr μ v s) ≤
      ∫⁻ s in Ioc 0 (t₁ + t₂), rearr μ (u + v) s := by
  have h1 := lintegral_Ioc_rearr_eq_iInf (μ := μ) hu ht₁
  have h2 := lintegral_Ioc_rearr_eq_iInf (μ := μ) hv ht₂
  have h3 := lintegral_Ioc_rearr_eq_iInf (μ := μ) (hu.add hv) (add_nonneg ht₁ ht₂)
  refine (add_le_add h1.le h2.le).trans (le_trans ?_ h3.ge)
  refine le_iInf fun c => le_trans (add_le_add (iInf_le _ c) (iInf_le _ c)) ?_
  calc (∫⁻ x, (u x - c) ∂μ) + ENNReal.ofReal t₁ * c + ((∫⁻ x, (v x - c) ∂μ) + ENNReal.ofReal t₂ * c)
      = (∫⁻ x, ((u x - c) + (v x - c)) ∂μ) + ENNReal.ofReal (t₁ + t₂) * c := by
        have hm : Measurable fun x => u x - c := hu.sub measurable_const
        rw [lintegral_add_left hm, ENNReal.ofReal_add ht₁ ht₂, add_mul]
        ring
    _ ≤ (∫⁻ x, ((u + v) x - c) ∂μ) + ENNReal.ofReal (t₁ + t₂) * c := by
        gcongr with x
        exact tsub_add_tsub_le_add_tsub _ _ _

end GM
