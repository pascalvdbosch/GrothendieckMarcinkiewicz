import GrothendieckMarcinkiewicz.Lattice.LSpace

/-!
# Principal ideals with the order unit norm (Lemma 2.12)

**Definition 2.11 and Lemma 2.12.** For `u ≥ 0` in a Banach lattice `E`, the principal ideal
`E_u = {v : |v| ≤ α u for some α}` with `‖v‖_u = inf {α ≥ 0 : |v| ≤ α u}` is a Banach lattice
(`PIdeal u`), an M-space, with `‖v‖_u ≤ 1 ↔ |v| ≤ u`. The inclusion `E_u → E` is bounded by `‖u‖`.
-/

open Filter Topology Set

namespace GM

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

omit [HasSolidNorm E] [NormedSpace ℝ E] in
theorem abs_sup_le_add (a b : E) : |a ⊔ b| ≤ |a| + |b| := by
  rw [abs]
  refine sup_le (sup_le ?_ ?_) ?_
  · exact (le_abs_self a).trans (le_add_of_nonneg_right (abs_nonneg b))
  · exact (le_abs_self b).trans (le_add_of_nonneg_left (abs_nonneg a))
  · rw [neg_sup]
    exact inf_le_left.trans ((neg_le_abs a).trans (le_add_of_nonneg_right (abs_nonneg b)))

omit [HasSolidNorm E] [NormedSpace ℝ E] in
theorem abs_inf_le_add (a b : E) : |a ⊓ b| ≤ |a| + |b| := by
  have h := abs_sup_le_add (-a) (-b)
  rwa [← neg_inf, abs_neg, abs_neg, abs_neg] at h

variable (u : E)

/-- **Definition 2.11.** The principal ideal of `u`, as a submodule. -/
def pIdealSub : Submodule ℝ E where
  carrier := {v | ∃ α : ℝ, |v| ≤ α • u}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro v w ⟨α, hα⟩ ⟨β, hβ⟩
    exact ⟨α + β, (abs_add_le v w).trans (by rw [add_smul]; exact add_le_add hα hβ)⟩
  smul_mem' := by
    rintro c v ⟨α, hα⟩
    refine ⟨|c| * α, ?_⟩
    rw [abs_smul', mul_smul]
    exact smul_le_smul_of_nonneg' hα (abs_nonneg c)

/-- The principal ideal `E_u` (a type synonym, so that it does not inherit the norm of `E`). -/
def PIdeal : Type _ := ↥(pIdealSub u)

variable {u}

instance : AddCommGroup (PIdeal u) := inferInstanceAs (AddCommGroup ↥(pIdealSub u))
instance : Module ℝ (PIdeal u) := inferInstanceAs (Module ℝ ↥(pIdealSub u))

/-- The inclusion `E_u → E`. -/
def PIdeal.val (v : PIdeal u) : E := Subtype.val (p := fun x => x ∈ pIdealSub u) v

theorem PIdeal.mem (v : PIdeal u) : v.val ∈ pIdealSub u :=
  Subtype.property (p := fun x => x ∈ pIdealSub u) v

/-- An element of `E_u` from an element of `E` in the ideal. -/
def PIdeal.mk (v : E) (hv : v ∈ pIdealSub u) : PIdeal u := (⟨v, hv⟩ : ↥(pIdealSub u))

@[simp] theorem PIdeal.val_mk (v : E) (hv) : (PIdeal.mk (u := u) v hv).val = v := rfl

@[ext] theorem PIdeal.ext {v w : PIdeal u} (h : v.val = w.val) : v = w :=
  Subtype.ext (p := fun x => x ∈ pIdealSub u) h

@[simp] theorem PIdeal.val_add (v w : PIdeal u) : (v + w).val = v.val + w.val := rfl
@[simp] theorem PIdeal.val_neg (v : PIdeal u) : (-v).val = -v.val := rfl
@[simp] theorem PIdeal.val_sub (v w : PIdeal u) : (v - w).val = v.val - w.val := rfl
@[simp] theorem PIdeal.val_smul (c : ℝ) (v : PIdeal u) : (c • v).val = c • v.val := rfl
@[simp] theorem PIdeal.val_zero : (0 : PIdeal u).val = 0 := rfl

theorem mem_pIdealSub {v : E} : v ∈ pIdealSub u ↔ ∃ α : ℝ, |v| ≤ α • u := Iff.rfl

instance : Lattice (PIdeal u) :=
  Subtype.lattice (P := fun x => x ∈ pIdealSub u)
    (fun v w ⟨α, hα⟩ ⟨β, hβ⟩ =>
      ⟨α + β, (abs_sup_le_add v w).trans (by rw [add_smul]; exact add_le_add hα hβ)⟩)
    (fun v w ⟨α, hα⟩ ⟨β, hβ⟩ =>
      ⟨α + β, (abs_inf_le_add v w).trans (by rw [add_smul]; exact add_le_add hα hβ)⟩)

@[simp] theorem PIdeal.val_sup (v w : PIdeal u) : (v ⊔ w).val = v.val ⊔ w.val := rfl
@[simp] theorem PIdeal.val_inf (v w : PIdeal u) : (v ⊓ w).val = v.val ⊓ w.val := rfl
theorem PIdeal.val_le_val {v w : PIdeal u} : v.val ≤ w.val ↔ v ≤ w := Iff.rfl
@[simp] theorem PIdeal.val_abs (v : PIdeal u) : (|v|).val = |v.val| := rfl

instance : IsOrderedAddMonoid (PIdeal u) where
  add_le_add_left a b hab c := by
    rw [← PIdeal.val_le_val] at hab ⊢
    simpa using add_le_add_left hab c.val

/-! ### The order unit norm -/

/-- The admissible constants for `v`. -/
def unitSet (u v : E) : Set ℝ := {α | 0 ≤ α ∧ |v| ≤ α • u}

/-- `‖v‖_u = inf {α ≥ 0 : |v| ≤ α u}`. -/
noncomputable def unitNorm (u v : E) : ℝ := sInf (unitSet u v)

theorem unitSet_nonempty {v : E} (hv : v ∈ pIdealSub u) (hu : 0 ≤ u) :
    (unitSet u v).Nonempty := by
  obtain ⟨α, hα⟩ := hv
  refine ⟨max α 0, le_max_right _ _, hα.trans (smul_le_smul_of_le' hu (le_max_left _ _))⟩

theorem bddBelow_unitSet (v : E) : BddBelow (unitSet u v) := ⟨0, fun _ h => h.1⟩

theorem isClosed_unitSet (v : E) : IsClosed (unitSet u v) :=
  (isClosed_le continuous_const continuous_id).inter
    (isClosed_le continuous_const (continuous_id.smul continuous_const))

theorem unitNorm_mem {v : E} (hv : v ∈ pIdealSub u) (hu : 0 ≤ u) : unitNorm u v ∈ unitSet u v :=
  (isClosed_unitSet v).csInf_mem (unitSet_nonempty hv hu) (bddBelow_unitSet v)

theorem abs_le_unitNorm {v : E} (hv : v ∈ pIdealSub u) (hu : 0 ≤ u) :
    |v| ≤ unitNorm u v • u := (unitNorm_mem hv hu).2

theorem unitNorm_nonneg (v : E) : 0 ≤ unitNorm u v := by
  unfold unitNorm
  rcases (unitSet u v).eq_empty_or_nonempty with h | h
  · rw [h, Real.sInf_empty]
  · exact le_csInf h fun _ hα => hα.1

theorem unitNorm_le {v : E} {α : ℝ} (hα : 0 ≤ α) (h : |v| ≤ α • u) : unitNorm u v ≤ α :=
  csInf_le (bddBelow_unitSet v) ⟨hα, h⟩

theorem norm_le_unitNorm {v : E} (hv : v ∈ pIdealSub u) (hu : 0 ≤ u) :
    ‖v‖ ≤ unitNorm u v * ‖u‖ := by
  have h := abs_le_unitNorm hv hu
  rw [← norm_abs_eq_norm v]
  refine (norm_le_of_nonneg_le (abs_nonneg v) h).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (unitNorm_nonneg v)]

section

variable (hu : 0 ≤ u)
include hu

theorem unitNorm_add_le {v w : E} (hv : v ∈ pIdealSub u) (hw : w ∈ pIdealSub u) :
    unitNorm u (v + w) ≤ unitNorm u v + unitNorm u w :=
  unitNorm_le (add_nonneg (unitNorm_nonneg v) (unitNorm_nonneg w))
    ((abs_add_le v w).trans (by
      rw [add_smul]; exact add_le_add (abs_le_unitNorm hv hu) (abs_le_unitNorm hw hu)))

theorem unitNorm_smul (c : ℝ) {v : E} (hv : v ∈ pIdealSub u) :
    unitNorm u (c • v) = |c| * unitNorm u v := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul, abs_zero, zero_mul]
    exact le_antisymm (unitNorm_le le_rfl (by simp)) (unitNorm_nonneg _)
  have hc' : 0 < |c| := abs_pos.2 hc
  apply le_antisymm
  · refine unitNorm_le (mul_nonneg hc'.le (unitNorm_nonneg v)) ?_
    rw [abs_smul', mul_smul]
    exact smul_le_smul_of_nonneg' (abs_le_unitNorm hv hu) hc'.le
  · have hcv : c • v ∈ pIdealSub u := (pIdealSub u).smul_mem c hv
    have h := abs_le_unitNorm hcv hu
    rw [abs_smul'] at h
    have h2 := smul_le_smul_of_nonneg' h (inv_nonneg.2 hc'.le)
    rw [smul_smul, inv_mul_cancel₀ hc'.ne', one_smul, smul_smul] at h2
    have := unitNorm_le (mul_nonneg (inv_nonneg.2 hc'.le) (unitNorm_nonneg _)) h2
    rw [le_inv_mul_iff₀ hc'] at this
    linarith

theorem unitNorm_eq_zero {v : E} (hv : v ∈ pIdealSub u) (h : unitNorm u v = 0) : v = 0 := by
  have h1 := abs_le_unitNorm hv hu
  rw [h, zero_smul] at h1
  have hp : v⁺ = 0 := le_antisymm ((posPart_le_abs' v).trans h1) (posPart_nonneg v)
  have hn : v⁻ = 0 := le_antisymm ((negPart_le_abs' v).trans h1) (negPart_nonneg v)
  rw [← posPart_sub_negPart v, hp, hn, sub_zero]

theorem unitNorm_le_one_iff {v : E} (hv : v ∈ pIdealSub u) : unitNorm u v ≤ 1 ↔ |v| ≤ u := by
  constructor
  · intro h
    exact (abs_le_unitNorm hv hu).trans (by simpa using smul_le_smul_of_le' hu h)
  · intro h; exact unitNorm_le zero_le_one (by simpa using h)

theorem unitNorm_mono {v w : E} (hw : w ∈ pIdealSub u) (h : |v| ≤ |w|) :
    unitNorm u v ≤ unitNorm u w :=
  unitNorm_le (unitNorm_nonneg w) (h.trans (abs_le_unitNorm hw hu))

end

section Instances

variable [hu : Fact (0 ≤ u)]

/-- The order unit norm on `E_u`. -/
noncomputable def pIdealNorm' : AddGroupNorm (PIdeal u) where
  toFun v := unitNorm u v.val
  map_zero' := le_antisymm (unitNorm_le le_rfl (by simp)) (unitNorm_nonneg _)
  add_le' v w := unitNorm_add_le hu.out v.mem w.mem
  neg' v := by
    show unitNorm u (-v.val) = unitNorm u v.val
    have := unitNorm_smul hu.out (-1) v.mem
    rwa [neg_one_smul, abs_neg, abs_one, one_mul] at this
  eq_zero_of_map_eq_zero' v h := PIdeal.ext (unitNorm_eq_zero hu.out v.mem h)

noncomputable instance : NormedAddCommGroup (PIdeal u) := pIdealNorm'.toNormedAddCommGroup

theorem PIdeal.norm_def (v : PIdeal u) : ‖v‖ = unitNorm u v.val := rfl

noncomputable instance : NormedSpace ℝ (PIdeal u) where
  norm_smul_le c v := by
    rw [PIdeal.norm_def, PIdeal.norm_def, PIdeal.val_smul, unitNorm_smul hu.out c v.mem,
      Real.norm_eq_abs]

instance : HasSolidNorm (PIdeal u) where
  solid v w h := by
    rw [PIdeal.norm_def, PIdeal.norm_def]
    exact unitNorm_mono hu.out w.mem (by simpa [← PIdeal.val_le_val] using h)

theorem PIdeal.norm_le_one_iff (v : PIdeal u) : ‖v‖ ≤ 1 ↔ |v.val| ≤ u :=
  unitNorm_le_one_iff hu.out v.mem

theorem PIdeal.norm_val_le (v : PIdeal u) : ‖v.val‖ ≤ ‖v‖ * ‖u‖ :=
  norm_le_unitNorm v.mem hu.out

/-- `u` as an element of `E_u`. -/
def PIdeal.unit : PIdeal u := PIdeal.mk u ⟨1, by rw [abs_of_nonneg hu.out, one_smul]⟩

theorem PIdeal.abs_le_norm_smul_unit (v : PIdeal u) : |v| ≤ ‖v‖ • PIdeal.unit := by
  rw [← PIdeal.val_le_val]
  exact abs_le_unitNorm v.mem hu.out

/-- **Thesis, Lemma 2.12 (M-space).** `‖v ∨ w‖_u = max(‖v‖_u, ‖w‖_u)` for `v, w ≥ 0`. -/
theorem PIdeal.norm_sup {v w : PIdeal u} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    ‖v ⊔ w‖ = max ‖v‖ ‖w‖ := by
  apply le_antisymm
  · rw [PIdeal.norm_def]
    refine unitNorm_le (le_max_of_le_left (norm_nonneg v)) ?_
    have hv' : |v.val| ≤ ‖v‖ • u := abs_le_unitNorm v.mem hu.out
    have hw' : |w.val| ≤ ‖w‖ • u := abs_le_unitNorm w.mem hu.out
    have h0v : 0 ≤ v.val := hv
    have h0w : 0 ≤ w.val := hw
    rw [PIdeal.val_sup, abs_of_nonneg (le_sup_of_le_left h0v)]
    rw [abs_of_nonneg h0v] at hv'; rw [abs_of_nonneg h0w] at hw'
    exact sup_le (hv'.trans (smul_le_smul_of_le' hu.out (le_max_left _ _)))
      (hw'.trans (smul_le_smul_of_le' hu.out (le_max_right _ _)))
  · refine max_le (norm_le_norm_of_abs_le_abs ?_) (norm_le_norm_of_abs_le_abs ?_)
    · rw [abs_of_nonneg hv, abs_of_nonneg (le_sup_of_le_left hv)]; exact le_sup_left
    · rw [abs_of_nonneg hw, abs_of_nonneg (le_sup_of_le_left hv)]; exact le_sup_right

/-- **Thesis, Lemma 2.12 (completeness).** -/
instance [CompleteSpace E] : CompleteSpace (PIdeal u) := by
  refine Metric.complete_of_cauchySeq_tendsto fun v hv => ?_
  -- Cauchy in `E`
  have hvE : CauchySeq fun n => (v n).val := by
    rw [Metric.cauchySeq_iff] at hv ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hv (ε / (‖u‖ + 1)) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    rw [dist_eq_norm] at h ⊢
    have := PIdeal.norm_val_le (v m - v n)
    rw [PIdeal.val_sub] at this
    calc ‖(v m).val - (v n).val‖ ≤ ‖v m - v n‖ * ‖u‖ := this
      _ ≤ ε / (‖u‖ + 1) * ‖u‖ := by gcongr
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg u]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hvE
  -- `|v n - x| ≤ ε u` eventually
  have hcontabs : Continuous fun z : E => |z| :=
    (LipschitzWith.of_dist_le_mul fun a b => by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
      exact norm_abs_sub_abs a b).continuous
  have hclose : ∀ ε : ℝ, ε > 0 → ∃ N, ∀ n ≥ N, |(v n).val - x| ≤ ε • u := by
    intro ε hε
    rw [Metric.cauchySeq_iff] at hv
    obtain ⟨N, hN⟩ := hv ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hlim : Tendsto (fun m => |(v n).val - (v m).val|) atTop (𝓝 |(v n).val - x|) :=
      (hcontabs.tendsto _).comp (tendsto_const_nhds.sub hx)
    refine le_of_tendsto hlim (eventually_atTop.2 ⟨N, fun m hm => ?_⟩)
    have h := hN n hn m hm
    rw [dist_eq_norm, PIdeal.norm_def, PIdeal.val_sub] at h
    exact (abs_le_unitNorm ((v n - v m).mem) hu.out).trans
      (smul_le_smul_of_le' hu.out h.le)
  obtain ⟨N₁, hN₁⟩ := hclose 1 one_pos
  have hxmem : x ∈ pIdealSub u := by
    refine ⟨‖v N₁‖ + 1, ?_⟩
    calc |x| = |(v N₁).val - ((v N₁).val - x)| := by rw [sub_sub_cancel]
      _ ≤ |(v N₁).val| + |(v N₁).val - x| := by
          have := abs_add_le (v N₁).val (-((v N₁).val - x)); rwa [← sub_eq_add_neg, abs_neg] at this
      _ ≤ ‖v N₁‖ • u + (1 : ℝ) • u := add_le_add (abs_le_unitNorm (v N₁).mem hu.out) (hN₁ N₁ le_rfl)
      _ = (‖v N₁‖ + 1) • u := (add_smul _ _ _).symm
  refine ⟨PIdeal.mk x hxmem, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hclose (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm, PIdeal.norm_def, PIdeal.val_sub, PIdeal.val_mk]
  exact (unitNorm_le (half_pos hε).le (hN n hn)).trans_lt (half_lt_self hε)

end Instances

end GM
