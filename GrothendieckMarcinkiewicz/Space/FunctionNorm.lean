import GrothendieckMarcinkiewicz.Space.Complete

/-!
# Function norms (Definitions 3.1, 3.3; Lemmas 3.2, 3.4)

* **Definition 3.1** (`IsFunctionNorm μ ρ`): `ρ : M(μ)⁺ → [0, ∞]` with trivial kernel, sublinear and
  order preserving (on a.e. classes).
* **Lemma 3.2**: a function of finite `ρ`-norm is finite a.e. (`ae_lt_top_of_lt_top`), and
  `M_ρ(μ) = {f : ρ(|f|) < ∞}` (`FSp hρ`) is a normed lattice with solid norm.
* **Definition 3.3** (`HasFatou ρ`): `fₙ ↑ f` implies `ρ(fₙ) ↑ ρ(f)`.
* **Lemma 3.4**: the Fatou property implies completeness (`FSp.instCompleteSpace`), by the argument
  used for the Marcinkiewicz space (`Space/Complete.lean`).
* The Marcinkiewicz norm is a function norm with the Fatou property (`isFunctionNorm_marcNorm`,
  `hasFatou_marcNorm`).
-/

open MeasureTheory Set Filter Topology Finset
open scoped ENNReal NNReal

namespace GM

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable (μ) in
/-- **Thesis, Definition 3.1.** A function norm (on a.e. classes of `[0, ∞]`-valued functions). -/
structure IsFunctionNorm (ρ : (X → ℝ≥0∞) → ℝ≥0∞) : Prop where
  mono_ae : ∀ {f g : X → ℝ≥0∞}, f ≤ᵐ[μ] g → ρ f ≤ ρ g
  add_le : ∀ {f g : X → ℝ≥0∞}, AEMeasurable f μ → AEMeasurable g μ → ρ (f + g) ≤ ρ f + ρ g
  const_mul : ∀ {c : ℝ≥0∞}, c ≠ ∞ → ∀ f : X → ℝ≥0∞, ρ (fun x => c * f x) = c * ρ f
  eq_zero_iff : ∀ {f : X → ℝ≥0∞}, ρ f = 0 ↔ f =ᵐ[μ] 0

/-- **Thesis, Definition 3.3.** The Fatou property. -/
def HasFatou (ρ : (X → ℝ≥0∞) → ℝ≥0∞) : Prop :=
  ∀ f : ℕ → X → ℝ≥0∞, Monotone f → ρ (fun x => ⨆ n, f n x) = ⨆ n, ρ (f n)

namespace IsFunctionNorm

variable {ρ : (X → ℝ≥0∞) → ℝ≥0∞} (hρ : IsFunctionNorm μ ρ)
include hρ

theorem congr_ae {f g : X → ℝ≥0∞} (h : f =ᵐ[μ] g) : ρ f = ρ g :=
  le_antisymm (hρ.mono_ae h.le) (hρ.mono_ae h.symm.le)

theorem zero : ρ 0 = 0 := hρ.eq_zero_iff.2 (ae_eq_refl _)

/-- **Thesis, Lemma 3.2 (first part).** A function of finite norm is finite a.e. -/
theorem ae_lt_top_of_lt_top {h : X → ℝ≥0∞} (hh : ρ h < ∞) : ∀ᵐ x ∂μ, h x < ∞ := by
  set A := {x | ¬ h x < ∞}
  by_contra hA
  have hA' : μ A ≠ 0 := by
    intro h0; exact hA (measure_eq_zero_iff_ae_notMem.1 h0 |>.mono fun x hx => by
      simpa [A, lt_top_iff_ne_top] using hx)
  set m := ρ (A.indicator (1 : X → ℝ≥0∞))
  have hm : m ≠ 0 := by
    intro h0
    rw [hρ.eq_zero_iff] at h0
    apply hA'
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h0] with x hx
    intro hxA
    simp [indicator_of_mem hxA] at hx
  have hle : ∀ c : ℝ≥0∞, c ≠ ∞ → c * m ≤ ρ h := by
    intro c hc
    rw [← hρ.const_mul hc]
    refine hρ.mono_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ A
    · simp only [A, mem_ofPred_eq, not_lt, top_le_iff] at hx
      rw [hx]; exact le_top
    · simp [indicator_of_notMem hx]
  apply hh.ne
  rcases eq_or_ne m ∞ with hmt | hmt
  · simpa [hmt] using hle 1 ENNReal.one_ne_top
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  calc (r : ℝ≥0∞) = (r / m) * m := (ENNReal.div_mul_cancel hm hmt).symm
    _ ≤ ρ h := hle _ (ENNReal.div_ne_top ENNReal.coe_ne_top hm)

theorem sum_le (g : ℕ → X → ℝ≥0∞) (hg : ∀ n, AEMeasurable (g n) μ) (N : ℕ) :
    ρ (fun x => ∑ n ∈ range N, g n x) ≤ ∑ n ∈ range N, ρ (g n) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact hρ.zero.le
  | succ N ih =>
    simp only [sum_range_succ]
    calc ρ (fun x => ∑ n ∈ range N, g n x + g N x)
        = ρ ((fun x => ∑ n ∈ range N, g n x) + g N) := rfl
      _ ≤ ρ (fun x => ∑ n ∈ range N, g n x) + ρ (g N) :=
          hρ.add_le (Finset.aemeasurable_fun_sum (range N) fun n _ => hg n) (hg N)
      _ ≤ _ := by gcongr

/-- Countable subadditivity, from the Fatou property. -/
theorem tsum_le (hF : HasFatou ρ) (g : ℕ → X → ℝ≥0∞) (hg : ∀ n, AEMeasurable (g n) μ) :
    ρ (fun x => ∑' n, g n x) ≤ ∑' n, ρ (g n) := by
  have hmono : Monotone fun N (x : X) => ∑ n ∈ range N, g n x := fun M N hMN x =>
    sum_le_sum_of_subset (range_mono hMN)
  simp_rw [ENNReal.tsum_eq_iSup_nat]
  rw [hF _ hmono]
  exact iSup_mono fun N => hρ.sum_le g hg N

end IsFunctionNorm

/-! ### The space `M_ρ(μ)` -/

section Space

variable {ρ : (X → ℝ≥0∞) → ℝ≥0∞}

variable (ρ) in
/-- The norm of an a.e. class. -/
noncomputable def fnorm (f : X →ₘ[μ] ℝ) : ℝ≥0∞ := ρ fun x => ‖f x‖ₑ

variable (hρ : IsFunctionNorm μ ρ)
include hρ

theorem fnorm_le_of_ae {f g : X →ₘ[μ] ℝ} (h : ∀ᵐ x ∂μ, |f x| ≤ |g x|) :
    fnorm ρ f ≤ fnorm ρ g := by
  refine hρ.mono_ae (h.mono fun x hx => ?_)
  simp only [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal hx

theorem fnorm_le_add_of_ae {f g h : X →ₘ[μ] ℝ}
    (hle : ∀ᵐ x ∂μ, |f x| ≤ |g x| + |h x|) : fnorm ρ f ≤ fnorm ρ g + fnorm ρ h := by
  calc fnorm ρ f ≤ ρ ((fun x => ‖g x‖ₑ) + fun x => ‖h x‖ₑ) := by
        refine hρ.mono_ae (hle.mono fun x hx => ?_)
        simp only [Pi.add_apply, Real.eNorm_eq_ofReal_abs]
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hx
    _ ≤ fnorm ρ g + fnorm ρ h :=
        hρ.add_le g.aestronglyMeasurable.eNorm h.aestronglyMeasurable.eNorm

theorem fnorm_add_le (f g : X →ₘ[μ] ℝ) : fnorm ρ (f + g) ≤ fnorm ρ f + fnorm ρ g :=
  fnorm_le_add_of_ae hρ ((AEEqFun.coeFn_add f g).mono fun x hx => by
    rw [hx, Pi.add_apply]; exact abs_add_le _ _)

theorem fnorm_congr {f g : X →ₘ[μ] ℝ} (h : ∀ᵐ x ∂μ, |f x| = |g x|) : fnorm ρ f = fnorm ρ g :=
  le_antisymm (fnorm_le_of_ae hρ (h.mono fun _ hx => hx.le))
    (fnorm_le_of_ae hρ (h.mono fun _ hx => hx.ge))

theorem fnorm_neg (f : X →ₘ[μ] ℝ) : fnorm ρ (-f) = fnorm ρ f :=
  fnorm_congr hρ ((AEEqFun.coeFn_neg f).mono fun x hx => by rw [hx, Pi.neg_apply, abs_neg])

theorem fnorm_smul (c : ℝ) (f : X →ₘ[μ] ℝ) : fnorm ρ (c • f) = ‖c‖ₑ * fnorm ρ f := by
  unfold fnorm
  rw [← hρ.const_mul eNorm_ne_top]
  refine hρ.congr_ae ((AEEqFun.coeFn_smul c f).mono fun x hx => ?_)
  dsimp only
  rw [hx, Pi.smul_apply, smul_eq_mul, eNorm_mul]

theorem fnorm_zero : fnorm ρ (0 : X →ₘ[μ] ℝ) = 0 := by
  rw [fnorm, hρ.congr_ae (g := 0) ((AEEqFun.coeFn_zero (μ := μ) (β := ℝ)).mono
    fun x hx => by simp [hx]), hρ.zero]

theorem fnorm_eq_zero_iff {f : X →ₘ[μ] ℝ} : fnorm ρ f = 0 ↔ f = 0 := by
  constructor
  · intro h
    rw [fnorm, hρ.eq_zero_iff] at h
    rw [AEEqFun.ext_iff]
    filter_upwards [h, AEEqFun.coeFn_zero (μ := μ) (β := ℝ)] with x hx h0
    rw [h0]
    simpa using hx
  · rintro rfl; exact fnorm_zero hρ

/-- The function space `M_ρ(μ) = {f : ρ(|f|) < ∞}` as a submodule of `L⁰(μ)`. -/
def FSubmodule : Submodule ℝ (X →ₘ[μ] ℝ) where
  carrier := {f | fnorm ρ f < ∞}
  add_mem' {f g} hf hg := lt_of_le_of_lt (fnorm_add_le hρ f g) (ENNReal.add_lt_top.2 ⟨hf, hg⟩)
  zero_mem' := by simp [fnorm_zero hρ]
  smul_mem' c f hf := by
    simp only [mem_ofPred_eq] at hf ⊢
    rw [fnorm_smul hρ]
    exact ENNReal.mul_lt_top eNorm_lt_top hf

omit hρ in
/-- **The normed function space `M_ρ(μ)`** (thesis, after Definition 3.1). -/
abbrev FSp (hρ : IsFunctionNorm μ ρ) := ↥(FSubmodule hρ)

namespace FSp

theorem fnorm_lt_top (f : FSp hρ) : fnorm ρ (f : X →ₘ[μ] ℝ) < ∞ := f.2

theorem sup_mem {f g : X →ₘ[μ] ℝ} (hf : f ∈ FSubmodule hρ) (hg : g ∈ FSubmodule hρ) :
    f ⊔ g ∈ FSubmodule hρ := by
  refine lt_of_le_of_lt (fnorm_le_add_of_ae hρ ?_) (ENNReal.add_lt_top.2 ⟨hf, hg⟩)
  filter_upwards [AEEqFun.coeFn_sup f g] with x hx
  rw [hx]
  exact (abs_max_le_max_abs_abs).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))

theorem inf_mem {f g : X →ₘ[μ] ℝ} (hf : f ∈ FSubmodule hρ) (hg : g ∈ FSubmodule hρ) :
    f ⊓ g ∈ FSubmodule hρ := by
  refine lt_of_le_of_lt (fnorm_le_add_of_ae hρ ?_) (ENNReal.add_lt_top.2 ⟨hf, hg⟩)
  filter_upwards [AEEqFun.coeFn_inf f g] with x hx
  rw [hx]
  exact (abs_min_le_max_abs_abs).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))

instance : Lattice (FSp hρ) :=
  Subtype.lattice (fun _ _ hf hg => sup_mem hρ hf hg) (fun _ _ hf hg => inf_mem hρ hf hg)

theorem coe_le_coe {f g : FSp hρ} : (f : X →ₘ[μ] ℝ) ≤ g ↔ f ≤ g := Iff.rfl

@[simp, norm_cast] theorem coe_abs (f : FSp hρ) :
    ((|f| : FSp hρ) : X →ₘ[μ] ℝ) = |(f : X →ₘ[μ] ℝ)| := rfl

instance : IsOrderedAddMonoid (FSp hρ) where
  add_le_add_left a b h c := by
    rw [← coe_le_coe] at h ⊢
    simpa using add_le_add_left h (c : X →ₘ[μ] ℝ)

/-- The norm, as an `AddGroupNorm`. -/
noncomputable def addGroupNorm : AddGroupNorm (FSp hρ) where
  toFun f := (fnorm ρ (f : X →ₘ[μ] ℝ)).toReal
  map_zero' := by simp [fnorm_zero hρ]
  add_le' f g := by
    rw [← ENNReal.toReal_add (fnorm_lt_top hρ f).ne (fnorm_lt_top hρ g).ne]
    exact ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨fnorm_lt_top hρ f, fnorm_lt_top hρ g⟩).ne
      (fnorm_add_le hρ _ _)
  neg' f := by simp [fnorm_neg hρ]
  eq_zero_of_map_eq_zero' f h := by
    rw [ENNReal.toReal_eq_zero_iff] at h
    rcases h with h | h
    · exact Subtype.ext ((fnorm_eq_zero_iff hρ).1 h)
    · exact absurd h (fnorm_lt_top hρ f).ne

/-- **Thesis, Lemma 3.2.** `‖·‖_ρ` is a norm on `M_ρ(μ)`. -/
noncomputable instance : NormedAddCommGroup (FSp hρ) := (addGroupNorm hρ).toNormedAddCommGroup

theorem norm_def (f : FSp hρ) : ‖f‖ = (fnorm ρ (f : X →ₘ[μ] ℝ)).toReal := rfl

theorem ofReal_norm (f : FSp hρ) : ENNReal.ofReal ‖f‖ = fnorm ρ (f : X →ₘ[μ] ℝ) := by
  rw [norm_def, ENNReal.ofReal_toReal (fnorm_lt_top hρ f).ne]

noncomputable instance : NormedSpace ℝ (FSp hρ) where
  norm_smul_le c f := by
    rw [norm_def, norm_def, Submodule.coe_smul, fnorm_smul hρ, ENNReal.toReal_mul]
    simp

instance : HasSolidNorm (FSp hρ) where
  solid f g h := by
    rw [← coe_le_coe, coe_abs, coe_abs, ← AEEqFun.coeFn_le] at h
    rw [norm_def, norm_def]
    refine ENNReal.toReal_mono (fnorm_lt_top hρ g).ne (fnorm_le_of_ae hρ ?_)
    filter_upwards [h, AEEqFun.coeFn_abs (f : X →ₘ[μ] ℝ), AEEqFun.coeFn_abs (g : X →ₘ[μ] ℝ)]
      with x hx h1 h2
    rw [h1, h2] at hx
    exact hx

/-- **Thesis, Lemma 3.4.** With the Fatou property, `M_ρ(μ)` is a Banach space. -/
theorem completeSpace (hF : HasFatou ρ) : CompleteSpace (FSp hρ) := by
  apply NormedAddCommGroup.completeSpace_of_summable_imp_tendsto
  intro u hu
  set v : ℕ → X →ₘ[μ] ℝ := fun n => (u n : X →ₘ[μ] ℝ)
  set g : ℕ → X → ℝ≥0∞ := fun n x => ‖v n x‖ₑ
  have hg : ∀ n, AEMeasurable (g n) μ := fun n => (v n).aestronglyMeasurable.eNorm
  have hgn : ∀ n, ρ (g n) = ENNReal.ofReal ‖u n‖ := fun n => (ofReal_norm hρ _).symm
  have htail : ∀ N, ∑' n, ρ (g (n + N)) = ENNReal.ofReal (∑' n, ‖u (n + N)‖) := by
    intro N
    simp_rw [hgn]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun n => norm_nonneg _)
      ((summable_nat_add_iff N).2 hu)).symm
  have hfin : ∀ N, ρ (fun x => ∑' n, g (n + N) x) < ∞ := fun N =>
    lt_of_le_of_lt (hρ.tsum_le hF _ fun n => hg _) (by rw [htail]; exact ENNReal.ofReal_lt_top)
  have hsum : ∀ᵐ x ∂μ, Summable fun n => v n x := by
    filter_upwards [hρ.ae_lt_top_of_lt_top (hfin 0)] with x hx
    simp only [add_zero, g] at hx
    refine Summable.of_norm ?_
    have : (∑' n, (‖v n x‖₊ : ℝ≥0∞)) ≠ ∞ := by simpa [eNorm_eq_nnNorm] using hx.ne
    exact NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 this)
  set F : X → ℝ := fun x => ∑' n, v n x
  have hFm : AEStronglyMeasurable F μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun N x => ∑ n ∈ range N, v n x)
      (fun N => Finset.aestronglyMeasurable_fun_sum _ fun n _ => (v n).aestronglyMeasurable) ?_
    filter_upwards [hsum] with x hx
    exact hx.hasSum.tendsto_sum_nat
  set Fae : X →ₘ[μ] ℝ := AEEqFun.mk F hFm
  have hpt : ∀ N, ∀ᵐ x ∂μ, ‖(Fae - ∑ n ∈ range N, v n) x‖ₑ ≤ ∑' n, g (n + N) x := by
    intro N
    filter_upwards [hsum, AEEqFun.coeFn_sub Fae (∑ n ∈ range N, v n),
      AEEqFun.coeFn_mk F hFm, AEEqFun.coeFn_sum_range v N] with x hx h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    simp only [F]
    rw [← hx.sum_add_tsum_nat_add N, add_sub_cancel_left]
    exact eNorm_tsum_le_tsum_eNorm
  have hmem : Fae ∈ FSubmodule hρ := by
    have h0 := hpt 0
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at h0
    exact lt_of_le_of_lt (hρ.mono_ae h0) (by simpa using hfin 0)
  refine ⟨⟨Fae, hmem⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_)
    ((tendsto_sum_nat_add fun n => ‖u n‖))
  rw [norm_sub_rev, norm_def]
  have hcoe : (((⟨Fae, hmem⟩ : FSp hρ) - ∑ i ∈ range N, u i : FSp hρ) : X →ₘ[μ] ℝ) =
      Fae - ∑ n ∈ range N, v n := by
    simp [v]
  rw [hcoe]
  have hle : fnorm ρ (Fae - ∑ n ∈ range N, v n) ≤ ENNReal.ofReal (∑' n, ‖u (n + N)‖) :=
    (hρ.mono_ae (hpt N)).trans ((hρ.tsum_le hF _ fun n => hg _).trans (htail N).le)
  calc (fnorm ρ (Fae - ∑ n ∈ range N, v n)).toReal
      ≤ (ENNReal.ofReal (∑' n, ‖u (n + N)‖)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = ∑' n, ‖u (n + N)‖ := ENNReal.toReal_ofReal (tsum_nonneg fun n => norm_nonneg _)

end FSp

end Space

/-! ### The Marcinkiewicz norm -/

/-- The Marcinkiewicz norm is a function norm (thesis, after Definition 3.28). -/
theorem isFunctionNorm_marcNorm [SFinite μ] (ψ : ℝ → ℝ) : IsFunctionNorm μ (marcNorm μ ψ) where
  mono_ae h := marcNorm_mono_ae h
  add_le hf hg := marcNorm_add_le_ae hf hg
  const_mul hc f := marcNorm_const_mul hc f
  eq_zero_iff := marcNorm_eq_zero_iff

/-- The Marcinkiewicz norm has the Fatou property (Lemma 3.18). -/
theorem hasFatou_marcNorm (ψ : ℝ → ℝ) : HasFatou (marcNorm μ ψ) := fun _ hf => marcNorm_iSup hf

end GM
