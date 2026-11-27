import GrothendieckMarcinkiewicz.Rearrangement.Truncation
import GrothendieckMarcinkiewicz.Gauge.Basic

/-!
# The Marcinkiewicz norm

Thesis §3.2, Definition 3.28, for a gauge `ψ` on `(0, ∞)`:

* `marcNorm μ ψ f = sup_{t>0} (1/ψ(t)) ∫₀ᵗ f*`  (18),
* `weakNorm μ ψ f = sup_{t>0} φ(t) f*(t)` with `φ(t) = t/ψ(t)`  (19).

Results:
* `marcNorm_add_le`, `marcNorm_const_mul`, `marcNorm_mono_ae`: `marcNorm` is a function norm
  (Definition 3.1 (ii), (iii)).
* `marcNorm_eq_zero_iff`: trivial kernel (Definition 3.1 (i)).
* `rearr_iSup`, `marcNorm_iSup`: Lemma 3.18 and the Fatou property (Definition 3.3).
* `weakNorm_le_marcNorm`, `marcNorm_le_weakNorm`: **Lemma 3.31**, with the explicit constant
  `(s-1) α/(α-1)` from Lemma 3.30.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GM

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Thesis, Definition 3.28, (18).** The Marcinkiewicz norm. -/
noncomputable def marcNorm (μ : Measure X) (ψ : ℝ → ℝ) (f : X → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t), (ENNReal.ofReal (ψ t))⁻¹ * ∫⁻ s in Ioc 0 t, rearr μ f s

/-- **Thesis, Definition 3.28, (19).** The weak-type quasi-norm `sup_t φ(t) f*(t)`. -/
noncomputable def weakNorm (μ : Measure X) (ψ : ℝ → ℝ) (f : X → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t), ENNReal.ofReal (t / ψ t) * rearr μ f t

variable {ψ : ℝ → ℝ}

theorem le_marcNorm (f : X → ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    (ENNReal.ofReal (ψ t))⁻¹ * ∫⁻ s in Ioc 0 t, rearr μ f s ≤ marcNorm μ ψ f :=
  le_iSup₂ (f := fun t (_ : 0 < t) => (ENNReal.ofReal (ψ t))⁻¹ * ∫⁻ s in Ioc 0 t, rearr μ f s) t ht

theorem marcNorm_add_le [SFinite μ] {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    marcNorm μ ψ (f + g) ≤ marcNorm μ ψ f + marcNorm μ ψ g := by
  refine iSup₂_le fun t ht => ?_
  calc (ENNReal.ofReal (ψ t))⁻¹ * ∫⁻ s in Ioc 0 t, rearr μ (f + g) s
      ≤ (ENNReal.ofReal (ψ t))⁻¹ * ((∫⁻ s in Ioc 0 t, rearr μ f s) +
          ∫⁻ s in Ioc 0 t, rearr μ g s) := by
        gcongr; exact thesis_lemma_3_17 hf hg ht.le
    _ = (ENNReal.ofReal (ψ t))⁻¹ * (∫⁻ s in Ioc 0 t, rearr μ f s) +
          (ENNReal.ofReal (ψ t))⁻¹ * ∫⁻ s in Ioc 0 t, rearr μ g s := mul_add _ _ _
    _ ≤ marcNorm μ ψ f + marcNorm μ ψ g := add_le_add (le_marcNorm f ht) (le_marcNorm g ht)

theorem marcNorm_const_mul {c : ℝ≥0∞} (hc : c ≠ ∞) (f : X → ℝ≥0∞) :
    marcNorm μ ψ (fun x => c * f x) = c * marcNorm μ ψ f := by
  unfold marcNorm
  simp_rw [rearr_const_mul hc, lintegral_const_mul _ (measurable_rearr f), ENNReal.mul_iSup]
  congr 1; ext t; congr 1; ext _
  ring

theorem marcNorm_mono_ae {f g : X → ℝ≥0∞} (h : f ≤ᵐ[μ] g) :
    marcNorm μ ψ f ≤ marcNorm μ ψ g := by
  refine iSup₂_le fun t ht => (le_trans ?_ (le_marcNorm g ht))
  gcongr with s
  exact rearr_mono_ae h s

theorem marcNorm_congr_ae {f g : X → ℝ≥0∞} (h : f =ᵐ[μ] g) :
    marcNorm μ ψ f = marcNorm μ ψ g :=
  le_antisymm (marcNorm_mono_ae h.le) (marcNorm_mono_ae h.symm.le)

theorem marcNorm_zero : marcNorm μ ψ (0 : X → ℝ≥0∞) = 0 := by
  simp [marcNorm, rearr_zero]

/-- `t f*(t) ≤ ∫₀ᵗ f*`. -/
theorem mul_rearr_le_lintegral (f : X → ℝ≥0∞) (t : ℝ) :
    ENNReal.ofReal t * rearr μ f t ≤ ∫⁻ s in Ioc 0 t, rearr μ f s := by
  calc ENNReal.ofReal t * rearr μ f t = ∫⁻ _ in Ioc 0 t, rearr μ f t := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
    _ ≤ ∫⁻ s in Ioc 0 t, rearr μ f s :=
        setLIntegral_mono (measurable_rearr f) fun s (hs : s ∈ Ioc 0 t) => rearr_anti f hs.2

/-- **Definition 3.1 (i).** The Marcinkiewicz norm has trivial kernel (for any `ψ`). -/
theorem marcNorm_eq_zero_iff {f : X → ℝ≥0∞} :
    marcNorm μ ψ f = 0 ↔ f =ᵐ[μ] 0 := by
  constructor
  · intro h
    have hr : ∀ t > 0, rearr μ f t = 0 := by
      intro t ht
      have h1 := le_marcNorm (μ := μ) (ψ := ψ) f ht
      rw [h, nonpos_iff_eq_zero, mul_eq_zero, ENNReal.inv_eq_zero] at h1
      have hint : ∫⁻ s in Ioc 0 t, rearr μ f s = 0 := h1.resolve_left ENNReal.ofReal_ne_top
      have h2 := mul_rearr_le_lintegral (μ := μ) f t
      rw [hint, nonpos_iff_eq_zero, mul_eq_zero] at h2
      exact h2.resolve_left (by simpa using ht)
    have hd : distrib μ f 0 = 0 := by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
      have := (rearr_le_iff f (ε : ℝ) 0).1 (le_of_eq (hr ε (by exact_mod_cast hε)))
      simpa using this
    have : μ {x | 0 < f x} = 0 := hd
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with x hx
    simpa [pos_iff_ne_zero] using hx
  · intro h
    rw [marcNorm_congr_ae h, marcNorm_zero]

/-- **Thesis, Lemma 3.18.** For an increasing sequence `fₙ ↑ f`, `fₙ* ↑ f*`. -/
theorem rearr_iSup {f : ℕ → X → ℝ≥0∞} (hf : Monotone f) (t : ℝ) :
    rearr μ (fun x => ⨆ n, f n x) t = ⨆ n, rearr μ (f n) t := by
  apply le_antisymm
  · rw [rearr_le_iff]
    set s := ⨆ n, rearr μ (f n) t
    have hU : {x | s < ⨆ n, f n x} = ⋃ n, {x | s < f n x} := by
      ext x; simp [lt_iSup_iff]
    have hmono : Monotone fun n => {x | s < f n x} := fun m n hmn x (hx : s < f m x) =>
      lt_of_lt_of_le hx (hf hmn x)
    unfold distrib
    rw [hU, hmono.measure_iUnion]
    refine iSup_le fun n => ?_
    exact (distrib_anti (f n) (le_iSup (fun n => rearr μ (f n) t) n)).trans
      (distrib_rearr_le (f n) t)
  · exact iSup_le fun n => rearr_mono_ae (Eventually.of_forall fun x => le_iSup (fun n => f n x) n) t

/-- **Fatou property** (thesis, Definition 3.3). -/
theorem marcNorm_iSup {f : ℕ → X → ℝ≥0∞} (hf : Monotone f) :
    marcNorm μ ψ (fun x => ⨆ n, f n x) = ⨆ n, marcNorm μ ψ (f n) := by
  have hmono : ∀ t, Monotone fun n => rearr μ (f n) t := fun t m n hmn =>
    rearr_mono_ae (Eventually.of_forall fun x => hf hmn x) t
  unfold marcNorm
  simp_rw [rearr_iSup hf]
  rw [iSup_comm]
  congr 1; ext t
  rw [iSup_comm]
  congr 1; ext _
  rw [lintegral_iSup (fun n => measurable_rearr (f n)) fun m n hmn s => hmono s hmn,
    ENNReal.mul_iSup]

/-- **Thesis, Lemma 3.31, easy direction.** `‖f‖' ≤ ‖f‖`. -/
theorem weakNorm_le_marcNorm (hψ : IsGauge ψ) (f : X → ℝ≥0∞) :
    weakNorm μ ψ f ≤ marcNorm μ ψ f := by
  refine iSup₂_le fun t ht => le_trans ?_ (le_marcNorm f ht)
  rw [ENNReal.ofReal_div_of_pos (hψ.pos ht), div_eq_mul_inv, mul_comm (ENNReal.ofReal t),
    mul_assoc]
  gcongr
  exact mul_rearr_le_lintegral f t

/-- **Thesis, Lemma 3.31, under condition (20).** `‖f‖ ≤ C ‖f‖'` with the constant of
Lemma 3.30. -/
theorem marcNorm_le_weakNorm (hψ : IsGauge ψ) {s α : ℝ} (hs : 1 < s) (hα : 1 < α)
    (hgap : ∀ t > 0, α * ψ t ≤ ψ (s * t)) (f : X → ℝ≥0∞) :
    marcNorm μ ψ f ≤ ENNReal.ofReal ((s - 1) * α / (α - 1)) * weakNorm μ ψ f := by
  set W := weakNorm μ ψ f
  set C := (s - 1) * α / (α - 1)
  have hC : 0 ≤ C := by
    have : 0 < α - 1 := by linarith
    have : 0 ≤ s - 1 := by linarith
    positivity
  -- pointwise: `f*(u) ≤ W ψ(u)/u`
  have hpt : ∀ u, 0 < u → rearr μ f u ≤ ENNReal.ofReal (ψ u / u) * W := by
    intro u hu
    have h1 : ENNReal.ofReal (u / ψ u) * rearr μ f u ≤ W :=
      le_iSup₂ (f := fun t (_ : 0 < t) => ENNReal.ofReal (t / ψ t) * rearr μ f t) u hu
    have hψu := hψ.pos hu
    have hprod : ENNReal.ofReal (ψ u / u) * ENNReal.ofReal (u / ψ u) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), div_mul_div_comm, mul_comm (ψ u),
        div_self (by positivity), ENNReal.ofReal_one]
    calc rearr μ f u = ENNReal.ofReal (ψ u / u) * (ENNReal.ofReal (u / ψ u) * rearr μ f u) := by
          rw [← mul_assoc, hprod, one_mul]
      _ ≤ ENNReal.ofReal (ψ u / u) * W := by gcongr
  refine iSup₂_le fun t ht => ?_
  have hψt := hψ.pos ht
  calc (ENNReal.ofReal (ψ t))⁻¹ * ∫⁻ u in Ioc 0 t, rearr μ f u
      ≤ (ENNReal.ofReal (ψ t))⁻¹ * ∫⁻ u in Ioc 0 t, ENNReal.ofReal (ψ u / u) * W := by
        gcongr (ENNReal.ofReal (ψ t))⁻¹ * ?_
        exact setLIntegral_mono' measurableSet_Ioc fun u hu => hpt u hu.1
    _ = (ENNReal.ofReal (ψ t))⁻¹ * ((∫⁻ u in Ioc 0 t, ENNReal.ofReal (ψ u / u)) * W) := by
        have hcont : ContinuousOn (fun u => ENNReal.ofReal (ψ u / u)) (Ioc 0 t) := by
          refine ENNReal.continuous_ofReal.comp_continuousOn ?_
          refine ((hψ.concave.continuousOn isOpen_Ioi).mono fun u (hu : u ∈ Ioc 0 t) => hu.1).div
            continuousOn_id fun u (hu : u ∈ Ioc 0 t) => hu.1.ne'
        rw [lintegral_mul_const'' _ (hcont.aemeasurable measurableSet_Ioc)]
    _ ≤ (ENNReal.ofReal (ψ t))⁻¹ * (ENNReal.ofReal (C * ψ t) * W) := by
        gcongr
        exact hψ.thesis_lemma_3_30 hs hα hgap ht
    _ = ENNReal.ofReal C * W := by
        rw [ENNReal.ofReal_mul hC, ← mul_assoc, ← mul_assoc, mul_comm _ (ENNReal.ofReal C),
          mul_assoc (ENNReal.ofReal C), ENNReal.inv_mul_cancel (by simpa using hψt)
          ENNReal.ofReal_ne_top, mul_one]

end GM
