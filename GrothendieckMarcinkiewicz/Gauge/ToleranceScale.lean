import GrothendieckMarcinkiewicz.Gauge.Tolerance
import GrothendieckMarcinkiewicz.Gauge.Doubling

/-!
# Tolerance scales

`research/tolerance-scales.md`, §"The tolerance scale" and the corollary for power-comparable
gauges. Let `Φ` be a gauge with `ψ(t) = Φ(t)/t → ∞` as `t → 0+`, and `C ≥ 1`. For `0 < n ≤ 1`

  `m_C(n) = inf {m ∈ (0, n] : ψ(m) ≤ C ψ(n)}`,
  `ρ_C(t) = sup_{t ≤ n ≤ 1} n / m_C(n)`,
  `g_C(s) = inf ({t ∈ (0, 1] : ρ_C(t) s ≤ t} ∪ {1})`.

Proved here: `m_C(n) > 0`, `ψ(m_C(n)) ≤ C ψ(n)`, `m_C` is nondecreasing; `1 ≤ ρ_C(t) ≤ 1/m_C(t)`,
`ρ_C` is nonincreasing; `g_C` is nondecreasing with `s ≤ g_C(s) ≤ 1`, and every `t < g_C(s)`
has `ρ_C(t) s > t`.

**Corollary (power-comparable gauges).** If `ψ(u²) ≤ c₂ ψ(u)` for `0 < u ≤ 1`, then (S) holds
for `g_C` with `K = c₂ C` (`toleranceS_of_sq`): for `t < g_C(s)`,
`s > t/ρ_C(t) ≥ t m_C(t) ≥ m_C(t)²`, so `ψ(s) ≤ c₂ ψ(m_C(t)) ≤ c₂ C ψ(t)`; let `t ↑ g_C(s)`.
With a lower power estimate, the tolerance sum (4) for `g_C` follows (`tolerance_sum_gC`).
-/

open Set Filter Topology

namespace GM

variable {Φ : ℝ → ℝ}

/-- `ψ(t) = Φ(t)/t`. -/
noncomputable def psiOf (Φ : ℝ → ℝ) (t : ℝ) : ℝ := Φ t / t

/-- The admissible masses for `n`. -/
def admSet (Φ : ℝ → ℝ) (C n : ℝ) : Set ℝ := {m | 0 < m ∧ m ≤ n ∧ psiOf Φ m ≤ C * psiOf Φ n}

/-- `m_C(n)`. -/
noncomputable def mC (Φ : ℝ → ℝ) (C n : ℝ) : ℝ := sInf (admSet Φ C n)

/-- `ρ_C(t)`. -/
noncomputable def rhoC (Φ : ℝ → ℝ) (C t : ℝ) : ℝ := sSup ((fun n => n / mC Φ C n) '' Icc t 1)

/-- The set defining `g_C(s)`. -/
def gSet (Φ : ℝ → ℝ) (C s : ℝ) : Set ℝ := {t | 0 < t ∧ t ≤ 1 ∧ rhoC Φ C t * s ≤ t} ∪ {1}

/-- The tolerance scale `g_C(s)`. -/
noncomputable def gC (Φ : ℝ → ℝ) (C s : ℝ) : ℝ := sInf (gSet Φ C s)

section

variable (hΦ : IsGauge Φ) (hinf : Tendsto (psiOf Φ) (𝓝[>] 0) atTop) {C : ℝ} (hC : 1 ≤ C)

omit hinf hC in
include hΦ in
theorem psiOf_pos {t : ℝ} (ht : 0 < t) : 0 < psiOf Φ t := div_pos (hΦ.pos ht) ht

omit hinf hC in
include hΦ in
theorem psiOf_anti {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : psiOf Φ t ≤ psiOf Φ s :=
  hΦ.div_anti hs hst

omit hinf hC in
include hΦ in
theorem psiOf_continuousOn : ContinuousOn (psiOf Φ) (Ioi 0) :=
  hΦ.continuousOn.div continuousOn_id fun _ ht => (ne_of_gt ht)

include hΦ hinf hC

theorem exists_delta {n : ℝ} (hn : 0 < n) :
    ∃ δ > 0, ∀ m, 0 < m → m < δ → C * psiOf Φ n < psiOf Φ m := by
  have hev := hinf.eventually (eventually_gt_atTop (C * psiOf Φ n))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  exact ⟨u, hu, fun m hm hmu => hsub ⟨hm, hmu⟩⟩

theorem mem_admSet_self {n : ℝ} (hn : 0 < n) : n ∈ admSet Φ C n :=
  ⟨hn, le_rfl, le_mul_of_one_le_left (psiOf_pos hΦ hn).le hC⟩

theorem bddBelow_admSet (n : ℝ) : BddBelow (admSet Φ C n) := ⟨0, fun _ hm => hm.1.le⟩

theorem delta_le_of_mem {n δ : ℝ} (hδ : ∀ m, 0 < m → m < δ → C * psiOf Φ n < psiOf Φ m)
    {m : ℝ} (hm : m ∈ admSet Φ C n) : δ ≤ m := by
  by_contra h; push Not at h
  exact absurd hm.2.2 (not_le.2 (hδ m hm.1 h))

theorem mC_pos {n : ℝ} (hn : 0 < n) : 0 < mC Φ C n := by
  obtain ⟨δ, hδ, hδm⟩ := exists_delta hΦ hinf hC hn
  exact hδ.trans_le (le_csInf ⟨n, mem_admSet_self hΦ hinf hC hn⟩ fun m hm =>
    delta_le_of_mem hΦ hinf hC hδm hm)

theorem mC_le {n : ℝ} (hn : 0 < n) : mC Φ C n ≤ n :=
  csInf_le (bddBelow_admSet hΦ hinf hC n) (mem_admSet_self hΦ hinf hC hn)

/-- `m_C(n)` is admissible: `ψ(m_C(n)) ≤ C ψ(n)`. -/
theorem mC_mem {n : ℝ} (hn : 0 < n) : mC Φ C n ∈ admSet Φ C n := by
  obtain ⟨δ, hδ, hδm⟩ := exists_delta hΦ hinf hC hn
  set S := Icc δ n ∩ psiOf Φ ⁻¹' Iic (C * psiOf Φ n)
  have hS : admSet Φ C n = S := by
    ext m
    constructor
    · intro hm; exact ⟨⟨delta_le_of_mem hΦ hinf hC hδm hm, hm.2.1⟩, hm.2.2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨hδ.trans_le h1, h2, h3⟩
  have hcl : IsClosed S :=
    ((psiOf_continuousOn hΦ).mono fun x (hx : x ∈ Icc δ n) =>
      (show (0:ℝ) < x from hδ.trans_le hx.1))
      |>.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hne : S.Nonempty := hS ▸ ⟨n, mem_admSet_self hΦ hinf hC hn⟩
  have hbdd : BddBelow S := hS ▸ bddBelow_admSet hΦ hinf hC n
  have hmem := hcl.csInf_mem hne hbdd
  unfold mC; rw [hS]; exact hmem

theorem psiOf_mC_le {n : ℝ} (hn : 0 < n) : psiOf Φ (mC Φ C n) ≤ C * psiOf Φ n :=
  (mC_mem hΦ hinf hC hn).2.2

theorem mC_mono {t n : ℝ} (ht : 0 < t) (htn : t ≤ n) : mC Φ C t ≤ mC Φ C n := by
  have hn : 0 < n := ht.trans_le htn
  by_cases h : mC Φ C n ≤ t
  · refine csInf_le (bddBelow_admSet hΦ hinf hC t) ⟨mC_pos hΦ hinf hC hn, h, ?_⟩
    exact (psiOf_mC_le hΦ hinf hC hn).trans (mul_le_mul_of_nonneg_left
      (psiOf_anti hΦ ht htn) (by linarith))
  · push Not at h
    exact (mC_le hΦ hinf hC ht).trans h.le

theorem bddAbove_rho {t : ℝ} (ht : 0 < t) :
    BddAbove ((fun n => n / mC Φ C n) '' Icc t 1) := by
  refine ⟨1 / mC Φ C t, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  have hn0 : 0 < n := ht.trans_le hn.1
  have h1 := mC_pos hΦ hinf hC ht
  have h2 := mC_mono hΦ hinf hC ht hn.1
  calc n / mC Φ C n ≤ 1 / mC Φ C n := div_le_div_of_nonneg_right hn.2 (h1.trans_le h2).le
    _ ≤ 1 / mC Φ C t := one_div_le_one_div_of_le h1 h2

theorem rho_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : rhoC Φ C t ≤ 1 / mC Φ C t := by
  refine csSup_le ⟨_, ⟨t, ⟨le_rfl, ht1⟩, rfl⟩⟩ ?_
  rintro _ ⟨n, hn, rfl⟩
  have h1 := mC_pos hΦ hinf hC ht
  have h2 := mC_mono hΦ hinf hC ht hn.1
  calc n / mC Φ C n ≤ 1 / mC Φ C n := div_le_div_of_nonneg_right hn.2 (h1.trans_le h2).le
    _ ≤ 1 / mC Φ C t := one_div_le_one_div_of_le h1 h2

theorem one_le_rho {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : 1 ≤ rhoC Φ C t := by
  have h := le_csSup (bddAbove_rho hΦ hinf hC ht) ⟨t, ⟨le_rfl, ht1⟩, rfl⟩
  have h1 := mC_pos hΦ hinf hC ht
  exact ((one_le_div h1).2 (mC_le hΦ hinf hC ht)).trans h

omit hΦ hinf hC in
theorem bddBelow_gSet (s : ℝ) : BddBelow (gSet Φ C s) := by
  refine ⟨0, ?_⟩
  rintro x (hx | hx)
  · exact hx.1.le
  · rw [mem_singleton_iff.1 hx]; norm_num

theorem gC_le_one (s : ℝ) : gC Φ C s ≤ 1 :=
  csInf_le (bddBelow_gSet s) (Or.inr rfl)

theorem gC_mono : Monotone (gC Φ C) := by
  intro s s' hss'
  refine csInf_le_csInf (bddBelow_gSet s) ⟨1, Or.inr rfl⟩ ?_
  rintro t (ht | ht)
  · refine Or.inl ⟨ht.1, ht.2.1, le_trans ?_ ht.2.2⟩
    exact mul_le_mul_of_nonneg_left hss' (by linarith [one_le_rho hΦ hinf hC ht.1 ht.2.1])
  · exact Or.inr ht

theorem le_gC {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) : s ≤ gC Φ C s := by
  refine le_csInf ⟨1, Or.inr rfl⟩ ?_
  rintro t (ht | ht)
  · have := one_le_rho hΦ hinf hC ht.1 ht.2.1
    nlinarith [ht.2.2]
  · rw [mem_singleton_iff.1 ht]; exact hs1

theorem gC_pos {s : ℝ} (hs : 0 < s) : 0 < gC Φ C s := by
  rcases le_or_gt s 1 with h | h
  · exact hs.trans_le (le_gC hΦ hinf hC hs h)
  · exact one_pos.trans_le ((le_gC hΦ hinf hC one_pos le_rfl).trans (gC_mono hΦ hinf hC h.le))

theorem lt_rho_mul {s t : ℝ} (ht : 0 < t) (htg : t < gC Φ C s) : t < rhoC Φ C t * s := by
  by_contra h; push Not at h
  have ht1 : t ≤ 1 := htg.le.trans (gC_le_one hΦ hinf hC s)
  have := csInf_le (bddBelow_gSet s) (Or.inl ⟨ht, ht1, h⟩ : t ∈ gSet Φ C s)
  exact absurd htg (not_lt.2 this)

/-- **Corollary (power-comparable gauges)**: `ψ(u²) ≤ c₂ ψ(u)` gives (S) for `g_C` with
`K = c₂ C`. -/
theorem toleranceS_of_sq {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (hsq : ∀ u, 0 < u → u ≤ 1 → psiOf Φ (u ^ 2) ≤ c₂ * psiOf Φ u)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) : psiOf Φ s ≤ c₂ * C * psiOf Φ (gC Φ C s) := by
  set g := gC Φ C s
  have hg := gC_pos hΦ hinf hC hs
  have hbound : ∀ t, 0 < t → t < g → psiOf Φ s ≤ c₂ * C * psiOf Φ t := by
    intro t ht htg
    have ht1 : t ≤ 1 := htg.le.trans (gC_le_one hΦ hinf hC s)
    have hm0 := mC_pos hΦ hinf hC ht
    have hmt := mC_le hΦ hinf hC ht
    have hr := rho_le hΦ hinf hC ht ht1
    have hr1 := one_le_rho hΦ hinf hC ht ht1
    have hlt := lt_rho_mul hΦ hinf hC ht htg
    -- `m_C(t)² < s`
    have hms : mC Φ C t ^ 2 < s := by
      have h1 : t * mC Φ C t ≤ t / rhoC Φ C t := by
        rw [le_div_iff₀ (by linarith)]
        calc t * mC Φ C t * rhoC Φ C t ≤ t * mC Φ C t * (1 / mC Φ C t) := by gcongr
          _ = t := by field_simp
      have h2 : t / rhoC Φ C t < s := by rw [div_lt_iff₀ (by linarith)]; linarith
      nlinarith
    calc psiOf Φ s ≤ psiOf Φ (mC Φ C t ^ 2) := psiOf_anti hΦ (by positivity) hms.le
      _ ≤ c₂ * psiOf Φ (mC Φ C t) := hsq _ hm0 (hmt.trans ht1)
      _ ≤ c₂ * (C * psiOf Φ t) := mul_le_mul_of_nonneg_left (psiOf_mC_le hΦ hinf hC ht) hc₂
      _ = c₂ * C * psiOf Φ t := by ring
  have hcont : Tendsto (psiOf Φ) (𝓝[<] g) (𝓝 (psiOf Φ g)) :=
    ((psiOf_continuousOn hΦ).continuousAt (Ioi_mem_nhds hg)).tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto (hcont.const_mul (c₂ * C)) ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT hg] with t htg ht
  exact hbound t ht.1 htg

/-- **Inequality (4) for the tolerance scale `g_C`** of a power-comparable gauge with a lower
power estimate. -/
theorem tolerance_sum_gC {c₂ c α : ℝ} (hc₂ : 0 ≤ c₂)
    (hsq : ∀ u, 0 < u → u ≤ 1 → psiOf Φ (u ^ 2) ≤ c₂ * psiOf Φ u) (hc : 0 < c) (hα : 0 < α)
    (hpow : ∀ s v, 0 < s → s ≤ v → v ≤ 1 → c * (v / s) ^ α * Φ s ≤ Φ v)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∑' k, dcoef Φ k * min t (gC Φ C (dpt k)) ≤
      (2 + 3 * (c₂ * C) + 2 * (c₂ * C) / (c * α)) * Φ t :=
  tolerance_sum hΦ (fun s hs => gC_pos hΦ hinf hC hs) (gC_le_one hΦ hinf hC) (gC_mono hΦ hinf hC)
    (mul_nonneg hc₂ (by linarith)) (fun s hs hs1 => toleranceS_of_sq hΦ hinf hC hc₂ hsq hs hs1) hc hα hpow
    ht0 ht1

end

end GM
