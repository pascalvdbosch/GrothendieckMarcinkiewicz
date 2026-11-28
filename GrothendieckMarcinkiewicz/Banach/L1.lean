import GrothendieckMarcinkiewicz.Banach.Grothendieck

/-!
# `ℓ¹` is not Grothendieck

The tail functionals `gₙ(a) = ∑_{k ≥ n} aₖ` on `ℓ¹` are weak* null but not weakly null: the
limit along a free ultrafilter of the unit vectors is an element `Φ` of `(ℓ¹)''` with
`Φ(gₙ) = 1` for every `n`. Consequently a Banach space with `ℓ¹` as a retract (in particular
one containing a complemented copy of `ℓ¹`) is not Grothendieck (`not_isGrothendieck_of_l1`).
-/

open Filter Topology

namespace GM

local notation "ℓ¹" => lp (fun _ : ℕ => ℝ) 1

/-- The limit along a free ultrafilter of a bounded sequence, as an element of the bidual. -/
theorem exists_ultralimit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (x : ℕ → F)
    {C : ℝ} (hC : ∀ n, ‖x n‖ ≤ C) : ∃ Φ : StrongDual ℝ (StrongDual ℝ F), ∀ h : StrongDual ℝ F,
      Tendsto (fun n => h (x n)) (hyperfilter ℕ : Filter ℕ) (𝓝 (Φ h)) := by
  set U := hyperfilter ℕ
  set C' := max C 0
  have hb : ∀ (h : StrongDual ℝ F) n, |h (x n)| ≤ ‖h‖ * C' := fun h n => by
    rw [← Real.norm_eq_abs]
    exact (h.le_opNorm _).trans (by gcongr; exact (hC n).trans (le_max_left _ _))
  have hlim : ∀ h : StrongDual ℝ F, ∃ l, Tendsto (fun n => h (x n)) (U : Filter ℕ) (𝓝 l) := by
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
  refine ⟨LinearMap.mkContinuous { toFun := Λ, map_add' := hadd, map_smul' := hsmul } C'
    fun h => by rw [Real.norm_eq_abs]; exact hbd h, hΛ⟩

/-- The weak* limit along a free ultrafilter of a pointwise bounded sequence of functionals. -/
theorem exists_weakStar_ultralimit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ℓ : ℕ → StrongDual ℝ F) {C : ℝ} (hb : ∀ k x, |ℓ k x| ≤ C * ‖x‖) :
    ∃ L : StrongDual ℝ F, ∀ x, Tendsto (fun k => ℓ k x) (hyperfilter ℕ : Filter ℕ) (𝓝 (L x)) := by
  set U := hyperfilter ℕ
  have hlim : ∀ x : F, ∃ l, Tendsto (fun k => ℓ k x) (U : Filter ℕ) (𝓝 l) := by
    intro x
    obtain ⟨l, -, hl⟩ := (isCompact_Icc (a := -(C * ‖x‖)) (b := C * ‖x‖)).ultrafilter_le_nhds
      (U.map fun k => ℓ k x) (by
        rw [Ultrafilter.coe_map, le_principal_iff]
        exact Filter.mem_map.2 (Filter.univ_mem' fun k => abs_le.1 (hb k x)))
    exact ⟨l, by rwa [Ultrafilter.coe_map] at hl⟩
  choose Λ hΛ using hlim
  have hadd : ∀ x y, Λ (x + y) = Λ x + Λ y := fun x y =>
    tendsto_nhds_unique (hΛ (x + y)) (by simpa using (hΛ x).add (hΛ y))
  have hsmul : ∀ (r : ℝ) x, Λ (r • x) = r • Λ x := fun r x =>
    tendsto_nhds_unique (hΛ (r • x)) (by simpa using (hΛ x).const_mul r)
  have hbd : ∀ x, |Λ x| ≤ C * ‖x‖ := fun x => le_of_tendsto' (hΛ x).abs fun k => hb k x
  exact ⟨LinearMap.mkContinuous { toFun := Λ, map_add' := hadd, map_smul' := hsmul } C
    fun x => by rw [Real.norm_eq_abs]; exact hbd x, hΛ⟩

theorem l1_summable (a : ℓ¹) : Summable fun n => ‖a n‖ := by
  have := (lp.memℓp a).summable (by norm_num)
  simpa using this

theorem l1_norm_eq (a : ℓ¹) : ‖a‖ = ∑' n, ‖a n‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num)]; simp

/-- The tail functional `gₙ(a) = ∑ₖ a(k + n)`. -/
noncomputable def l1tail (n : ℕ) : StrongDual ℝ ℓ¹ :=
  LinearMap.mkContinuous
    { toFun := fun a => ∑' k, a (k + n)
      map_add' := fun a b => by
        simp only [lp.coeFn_add, Pi.add_apply]
        exact ((l1_summable a).of_norm.comp_injective (add_left_injective n)).tsum_add
          ((l1_summable b).of_norm.comp_injective (add_left_injective n))
      map_smul' := fun c a => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact tsum_mul_left } 1 fun a => by
    rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, l1_norm_eq]
    have hs := (l1_summable a).comp_injective (add_left_injective n)
    calc ‖∑' k, a (k + n)‖ ≤ ∑' k, ‖a (k + n)‖ := norm_tsum_le_tsum_norm hs
      _ ≤ ∑' k, ‖a k‖ := hs.tsum_le_tsum_of_inj (fun k => k + n) (add_left_injective n)
          (fun _ _ => norm_nonneg _) (fun _ => le_rfl) (l1_summable a)

theorem l1tail_apply (n : ℕ) (a : ℓ¹) : l1tail n a = ∑' k, a (k + n) := rfl

/-- The unit vector `eₘ`. -/
noncomputable def l1unit (m : ℕ) : ℓ¹ := lp.single 1 m 1

theorem norm_l1unit (m : ℕ) : ‖l1unit m‖ = 1 := by
  rw [l1unit, lp.norm_single (by norm_num), norm_one]

theorem l1tail_unit (n m : ℕ) : l1tail n (l1unit m) = if n ≤ m then 1 else 0 := by
  rw [l1tail_apply]
  simp only [l1unit, lp.single_apply, Pi.single_apply]
  split_ifs with h
  · obtain ⟨d, rfl⟩ : ∃ d, m = d + n := ⟨m - n, by omega⟩
    have : ∀ k, (if k + n = d + n then (1 : ℝ) else 0) = if k = d then 1 else 0 := fun k => by
      simp only [add_left_inj]
    simp only [this]
    exact tsum_ite_eq d (fun _ => (1 : ℝ))
  · have : ∀ k, (if k + n = m then (1 : ℝ) else 0) = 0 := fun k => by
      rw [if_neg (by omega)]
    simp [this]

/-- **`ℓ¹` is not Grothendieck.** -/
theorem not_isGrothendieck_l1 : ¬ IsGrothendieck ℓ¹ := by
  intro hG
  obtain ⟨Φ, hΦ⟩ := exists_ultralimit l1unit (fun m => (norm_l1unit m).le)
  have hweak : ∀ a : ℓ¹, Tendsto (fun n => l1tail n a) atTop (𝓝 0) := fun a =>
    tendsto_sum_nat_add (fun k => a k)
  have h1 : ∀ n, Φ (l1tail n) = 1 := by
    intro n
    refine tendsto_nhds_unique (hΦ (l1tail n)) ?_
    refine tendsto_const_nhds.congr' ?_
    have : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), n ≤ m :=
      hyperfilter_le_cofinite (Nat.cofinite_eq_atTop ▸ eventually_ge_atTop n)
    filter_upwards [this] with m hm
    rw [l1tail_unit, if_pos hm]
  have := hG l1tail hweak Φ
  simp only [h1] at this
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

/-- A Banach space with `ℓ¹` as a retract is not Grothendieck. -/
theorem not_isGrothendieck_of_l1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (P : E →L[ℝ] ℓ¹) (J : ℓ¹ →L[ℝ] E) (hPJ : ∀ y, P (J y) = y) :
    ¬ IsGrothendieck E := fun hE => not_isGrothendieck_l1 (hE.of_retract P J hPJ)

end GM
