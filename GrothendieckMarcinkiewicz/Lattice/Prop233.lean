import GrothendieckMarcinkiewicz.Lattice.Extraction
import GrothendieckMarcinkiewicz.Lattice.Kakutani
import GrothendieckMarcinkiewicz.Imported.Lattice

/-!
# Proposition 2.33

**Thesis, Proposition 2.33.** In a Banach lattice `E`, a finitely disjoint sequence `(g_n)` of
positive functionals with `g_n(u₀) ≥ δ > 0` for some `u₀ ≥ 0` admits a subsequence `g_{ν m}`, a
disjoint sequence `v_m ∈ [0, u₀]` and `ε > 0` with `g_{ν m}(v_m) ≥ ε` (`thesis_prop_2_33`).

Proof (thesis route, with the infinite extraction in place of Dunford–Pettis and Grothendieck's
criterion): restrict and normalize the `g_n` to the principal ideal `E_{u₀}` (Lemma 2.12),
represent `E_{u₀}` as `C(K)` (Kakutani, Theorem 2.14), extract disjoint pieces in `C(K)`
(`exists_disjoint_extraction`), and pull them back.
-/

open Filter Topology Set MeasureTheory

namespace GM

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

section Ideal

variable {u : E} [hu : Fact (0 ≤ u)]

theorem PIdeal.unit_val : (PIdeal.unit : PIdeal u).val = u := rfl

theorem PIdeal.hunit : ∀ x : PIdeal u, ‖x‖ ≤ 1 ↔ |x| ≤ PIdeal.unit := fun x => by
  rw [PIdeal.norm_le_one_iff, ← PIdeal.val_le_val, PIdeal.val_abs, PIdeal.unit_val]

/-- The restriction of a functional to `E_u`. -/
noncomputable def PIdeal.restr (g : StrongDual ℝ E) : StrongDual ℝ (PIdeal u) :=
  LinearMap.mkContinuous
    { toFun := fun x => g x.val
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp } (‖g‖ * ‖u‖) fun x => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    calc ‖g x.val‖ ≤ ‖g‖ * ‖x.val‖ := g.le_opNorm _
      _ ≤ ‖g‖ * (‖x‖ * ‖u‖) := by gcongr; exact PIdeal.norm_val_le x
      _ = ‖g‖ * ‖u‖ * ‖x‖ := by ring

@[simp] theorem PIdeal.restr_apply (g : StrongDual ℝ E) (x : PIdeal u) :
    PIdeal.restr g x = g x.val := rfl

end Ideal

/-- An injective lattice homomorphism reflects positivity. -/
theorem nonneg_of_map_nonneg {F G : Type*} [Lattice F] [AddCommGroup F] [IsOrderedAddMonoid F]
    [Lattice G] [AddCommGroup G] [IsOrderedAddMonoid G] (S : F →+ G) (hS : Function.Injective S)
    (hinf : ∀ a b, S (a ⊓ b) = S a ⊓ S b) {x : F} (hx : 0 ≤ S x) : 0 ≤ x := by
  have : S (x ⊓ 0) = S 0 := by rw [hinf, map_zero, inf_eq_right.2 hx]
  exact inf_eq_right.1 (hS this)

/-- **Thesis, Proposition 2.33.** -/
theorem thesis_prop_2_33 [CompleteSpace E] : Imported.Prop233 E := by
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
  -- the extraction
  obtain ⟨σ, h, hσ, hh01, hhdis, hhψ⟩ := exists_disjoint_extraction ψ hψpos hψ1 hψfd
  refine ⟨σ, fun m => (Se.symm (h m)).val, δ / 8, by positivity, hσ, fun m => ⟨?_, ?_⟩,
    fun i j hij => ?_, fun m => ?_⟩
  · exact hpos_symm _ fun x => (hh01 m x).1
  · have : Se.symm (h m) ≤ Se.symm 1 := hmono_symm _ _ fun x => by
      simpa using (hh01 m x).2
    rw [hS1] at this; exact this
  · have hi : 0 ≤ Se.symm (h i) := hpos_symm _ fun x => (hh01 i x).1
    have hj : 0 ≤ Se.symm (h j) := hpos_symm _ fun x => (hh01 j x).1
    show |(Se.symm (h i)).val| ⊓ |(Se.symm (h j)).val| = 0
    rw [abs_of_nonneg (show (0 : E) ≤ (Se.symm (h i)).val from hi),
      abs_of_nonneg (show (0 : E) ≤ (Se.symm (h j)).val from hj), ← PIdeal.val_inf,
      ← hSsymm_inf, hhdis i j hij, map_zero, PIdeal.val_zero]
  · have := hhψ m
    rw [hψ] at this
    have hgσ := hgu (σ m)
    have hgσ0 := hgu0 (σ m)
    rw [inv_mul_eq_div, le_div_iff₀ hgσ0] at this
    nlinarith

end GM
