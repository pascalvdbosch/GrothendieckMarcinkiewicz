import GrothendieckMarcinkiewicz.Lattice.Prop233
import GrothendieckMarcinkiewicz.Lattice.GrothendieckCriterion

/-!
# Proposition 2.33 along the thesis

**Thesis, Proposition 2.33**, with the thesis's proof (`thesis_prop_2_33_via_criterion`): normalize
the functionals on `E_{u₀}` and represent `E_{u₀} ≅ C(K)` (Lemma 2.12, Kakutani 2.14); the dual of
`C(K)` is an L-space (Theorem 2.13), so the normalized finitely disjoint sequence is not relatively
weakly compact (Corollary 2.29, from Dunford–Pettis 2.26 and Lemma 2.27); Grothendieck's criterion
(Theorem 2.24) gives disjoint norm one test functions on which the functionals stay `≥ γ`; they are
weakly null (Lemma 2.5), and the sliding hump (Lemma 2.6) matches them with a subsequence of the
functionals.

The earlier proof (`thesis_prop_2_33`, by direct extraction in `C(K)`) is kept.
-/

open Filter Topology Set MeasureTheory

namespace GM

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

/-- **Thesis, Proposition 2.33**, along the thesis (Corollary 2.29, Theorem 2.24, Lemmas 2.5 and
2.6). -/
theorem thesis_prop_2_33_via_criterion [CompleteSpace E] : Imported.Prop233 E := by
  intro g u₀ δ hδ hu₀ hgpos hfd hgu
  haveI : Fact (0 ≤ u₀) := ⟨hu₀⟩
  -- Kakutani representation of `E_{u₀}`
  set e : PIdeal u₀ := PIdeal.unit
  have hunit := PIdeal.hunit (u := u₀)
  haveI := compactSpace_latHomSet hunit
  set K := latHomSet e
  letI : MeasurableSpace K := borel K
  haveI : BorelSpace K := ⟨rfl⟩
  set S := kakL e
  have hSiso : ∀ x, ‖S x‖ = ‖x‖ := norm_kakS hunit
  have hSinj : Function.Injective S := fun a b hab => by
    have : ‖S (a - b)‖ = 0 := by rw [map_sub, hab, sub_self, norm_zero]
    rw [hSiso, norm_eq_zero, sub_eq_zero] at this; exact this
  have hSsurj : Function.Surjective S := kakS_surjective hunit
  set Se : PIdeal u₀ ≃ₗ[ℝ] C(K, ℝ) := LinearEquiv.ofBijective S ⟨hSinj, hSsurj⟩
  have hSe : ∀ x, Se x = S x := fun x => rfl
  have hSesymm : ∀ f, S (Se.symm f) = f := fun f => by rw [← hSe, Se.apply_symm_apply]
  have hSinf : ∀ a b : PIdeal u₀, S (a ⊓ b) = S a ⊓ S b := kakS_inf
  have hSsup : ∀ a b : PIdeal u₀, S (a ⊔ b) = S a ⊔ S b := kakS_sup
  have hSsymm_inf : ∀ f f' : C(K, ℝ), Se.symm (f ⊓ f') = Se.symm f ⊓ Se.symm f' := fun f f' =>
    hSinj (by rw [hSesymm, hSinf, hSesymm, hSesymm])
  have hpos_symm : ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ Se.symm f := fun f hf =>
    nonneg_of_map_nonneg S.toAddMonoidHom hSinj hSinf (by
      show 0 ≤ S (Se.symm f); rw [hSesymm]; exact hf)
  have hmono_symm : ∀ f f' : C(K, ℝ), f ≤ f' → Se.symm f ≤ Se.symm f' := fun f f' h => by
    have := hpos_symm (f' - f) (sub_nonneg.2 h)
    rwa [map_sub, sub_nonneg] at this
  have hS1 : Se.symm 1 = e := hSinj (by rw [hSesymm]; exact (kakS_unit (e := e)).symm)
  -- normalized functionals on `C(K)`
  have hgu0 : ∀ n, 0 < g n u₀ := fun n => hδ.trans_le (hgu n)
  set ψ : ℕ → StrongDual ℝ C(K, ℝ) := fun n =>
    LinearMap.mkContinuous ((g n u₀)⁻¹ • ((PIdeal.restr (u := u₀) (g n)).toLinearMap ∘ₗ
      Se.symm.toLinearMap)) ((g n u₀)⁻¹ * (‖g n‖ * ‖u₀‖)) fun f => by
        have hval : ‖(Se.symm f).val‖ ≤ ‖f‖ * ‖u₀‖ := by
          have := PIdeal.norm_val_le (Se.symm f); rwa [← hSiso, hSesymm] at this
        show ‖(g n u₀)⁻¹ * g n (Se.symm f).val‖ ≤ _
        rw [norm_mul, norm_inv, Real.norm_of_nonneg (hgu0 n).le]
        calc (g n u₀)⁻¹ * ‖g n (Se.symm f).val‖ ≤ (g n u₀)⁻¹ * (‖g n‖ * (‖f‖ * ‖u₀‖)) := by
              exact mul_le_mul_of_nonneg_left (((g n).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left hval (norm_nonneg _))) (inv_nonneg.2 (hgu0 n).le)
          _ = (g n u₀)⁻¹ * (‖g n‖ * ‖u₀‖) * ‖f‖ := by ring
  have hψ : ∀ n f, ψ n f = (g n u₀)⁻¹ * g n (Se.symm f).val := fun n f => rfl
  have hψpos : ∀ n, IsPosFun (ψ n) := fun n f hf => by
    rw [hψ]
    exact mul_nonneg (inv_nonneg.2 (hgu0 n).le) (hgpos n _ (hpos_symm f hf))
  have hψ1 : ∀ n, ψ n 1 = 1 := fun n => by
    rw [hψ, hS1, PIdeal.unit_val, inv_mul_cancel₀ (hgu0 n).ne']
  -- disjointness transfers
  have hψdis : ∀ i j, FDisjoint (g i) (g j) → FDisjoint (ψ i) (ψ j) := by
    intro i j hij w hw ε hε
    set w' := Se.symm w
    have hw' : 0 ≤ w'.val := hpos_symm w hw
    obtain ⟨x, hx0, hxw, hlt⟩ := hij w'.val hw' (ε * δ) (by positivity)
    have hxmem : x ∈ pIdealSub u₀ := by
      obtain ⟨α, hα⟩ := w'.mem
      exact ⟨α, by rw [abs_of_nonneg hx0]; exact hxw.trans ((le_abs_self _).trans hα)⟩
    set x' : PIdeal u₀ := PIdeal.mk x hxmem
    refine ⟨S x', ?_, ?_, ?_⟩
    · have : (0 : PIdeal u₀) ≤ x' := hx0
      have h0 : S (x' ⊓ 0) = S 0 := by rw [inf_eq_right.2 this]
      rw [hSinf, map_zero] at h0
      exact inf_eq_right.1 h0
    · have : x' ≤ w' := hxw
      have h0 : S (x' ⊔ w') = S w' := by rw [sup_eq_right.2 this]
      rw [hSsup, show S w' = w from hSesymm w] at h0
      exact sup_eq_right.1 h0
    · rw [hψ, hψ]
      have hx'' : Se.symm (S x') = x' := by rw [← hSe, Se.symm_apply_apply]
      have hwx : Se.symm (w - S x') = w' - x' := by rw [map_sub, hx'']
      rw [hx'', hwx, PIdeal.val_sub, show x'.val = x from rfl]
      have hgi := hgu i; have hgj := hgu j
      have h1 : (g i u₀)⁻¹ * g i x ≤ g i x / δ := by
        rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_left (hgpos i x hx0) hδ hgi
      have h2 : (g j u₀)⁻¹ * g j (w'.val - x) ≤ g j (w'.val - x) / δ := by
        rw [inv_mul_eq_div]
        exact div_le_div_of_nonneg_left (hgpos j _ (sub_nonneg.2 hxw)) hδ hgj
      have h3 : (g i x + g j (w'.val - x)) / δ < ε := by rw [div_lt_iff₀ hδ]; linarith
      rw [add_div] at h3
      linarith
  have hψfd : FinitelyDisjoint ψ := fun N => by
    obtain ⟨T, hT, hTdis⟩ := hfd N
    exact ⟨T, hT, fun i hi j hj hij => hψdis i j (hTdis i hi j hj hij)⟩
  -- Corollary 2.29 in the L-space `C(K)'`: `{ψ n}` is not relatively weakly compact
  have hψn : ∀ n, ‖ψ n‖ = 1 := fun n => by
    rw [← hψ1 n]
    exact norm_eq_apply_unit ContinuousMap.norm_le_one_iff_abs_le (hψpos n)
  set w : ℕ → LDual C(K, ℝ) := fun n => LDual.ofDual (ψ n)
  have hw0 : ∀ n, 0 ≤ w n := hψpos
  have hnotK : ¬ IsRelWeaklyCompact (range w) := by
    refine thesis_corollary_2_29 isLSpace_dual_C w (fun n => hψn n) fun N => ?_
    obtain ⟨T, hT, hTdis⟩ := hψfd N
    refine ⟨T, hT, fun i hi j hj hij => ?_⟩
    rw [abs_of_nonneg (hw0 i), abs_of_nonneg (hw0 j)]
    exact (LDual.inf_eq_zero_iff (hw0 i) (hw0 j)).2 (hTdis i hi j hj hij)
  -- Grothendieck's criterion: disjoint norm one test functions
  have hbd : ∃ M, ∀ a ∈ range w, ‖a‖ ≤ M := ⟨1, by rintro _ ⟨n, rfl⟩; exact (hψn n).le⟩
  have hnot3 := mt (thesis_theorem_2_24 hbd).2 (by
    rw [show LDual.toDual '' range w = range w from Set.image_id' _]; exact hnotK)
  push Not at hnot3
  obtain ⟨f, hf1, hfdis, γ, hγ, hfreq⟩ := hnot3
  obtain ⟨φ, hφ, hφf⟩ := Filter.extraction_of_frequently_atTop hfreq
  -- positive test functions, weakly null by Lemma 2.5
  set F : ℕ → C(K, ℝ) := fun k => |f (φ k)|
  have hF0 : ∀ k, 0 ≤ F k := fun k => abs_nonneg _
  have hF1 : ∀ k, F k ≤ 1 := fun k =>
    (ContinuousMap.norm_le_one_iff_abs_le _).1 (hf1 _).le
  have hFdis : ∀ i j, i ≠ j → F i ⊓ F j = 0 := fun i j hij => hfdis _ _ (hφ.injective.ne hij)
  have hFnull : ∀ Λ : StrongDual ℝ C(K, ℝ), Tendsto (fun k => Λ (F k)) atTop (𝓝 0) :=
    thesis_lemma_2_5 F (v := 1) (fun k => by rw [abs_of_nonneg (hF0 k)]; exact hF1 k)
      (fun i j hij => by
        show |F i| ⊓ |F j| = 0
        rw [abs_of_nonneg (hF0 i), abs_of_nonneg (hF0 j)]; exact hFdis i j hij)
  have hsup : ∀ k, ∃ n, γ / 2 < |ψ n (F k)| := by
    intro k
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hφf k
    refine ⟨n, ?_⟩
    have h1 : |ψ n (f (φ k))| ≤ ψ n (F k) := (hψpos n).le_abs _
    have h2 : 0 ≤ ψ n (F k) := hψpos n _ (hF0 k)
    rw [abs_of_nonneg h2]
    show γ / 2 < ψ n (F k)
    have hn' : γ ≤ |ψ n (f (φ k))| := hn
    linarith [half_lt_self hγ]
  -- Lemma 2.6 (sliding hump)
  obtain ⟨m, k, hm, hk, hmk⟩ := thesis_lemma_2_6 F hFnull ψ (half_pos hγ) hsup
  -- pull back to `E`
  have hF01 : ∀ n, 0 ≤ Se.symm (F (m n)) ∧ Se.symm (F (m n)) ≤ e := fun n =>
    ⟨hpos_symm _ (hF0 _), by rw [← hS1]; exact hmono_symm _ _ (hF1 _)⟩
  refine ⟨k, fun n => (Se.symm (F (m n))).val, δ * (γ / 2), by positivity, hk,
    fun n => ⟨(hF01 n).1, (hF01 n).2⟩, fun i j hij => ?_, fun n => ?_⟩
  · have hi := (hF01 i).1
    have hj := (hF01 j).1
    show |(Se.symm (F (m i))).val| ⊓ |(Se.symm (F (m j))).val| = 0
    rw [abs_of_nonneg (show (0 : E) ≤ (Se.symm (F (m i))).val from hi),
      abs_of_nonneg (show (0 : E) ≤ (Se.symm (F (m j))).val from hj), ← PIdeal.val_inf,
      ← hSsymm_inf, hFdis _ _ (hm.injective.ne hij), map_zero, PIdeal.val_zero]
  · have h1 := hmk n
    rw [abs_of_nonneg (hψpos _ _ (hF0 _)), hψ] at h1
    have hgσ := hgu (k n)
    have hgσ0 := hgu0 (k n)
    rw [inv_mul_eq_div, lt_div_iff₀ hgσ0] at h1
    nlinarith

end GM
