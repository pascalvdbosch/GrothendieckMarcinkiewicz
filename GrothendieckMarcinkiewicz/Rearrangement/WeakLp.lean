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
theorem setLIntegral_le_lintegral_rearr [SFinite μ] {f : X → ℝ≥0∞} (hf : Measurable f)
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
  have hHL := setLIntegral_le_lintegral_rearr hf ht.le hAt.le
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

end GM
