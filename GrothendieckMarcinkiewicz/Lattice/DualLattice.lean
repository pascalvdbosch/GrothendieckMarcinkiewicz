import GrothendieckMarcinkiewicz.Lattice.Theorem213

/-!
# The dual of a Banach lattice is a Banach lattice

Thesis §2.1: the dual `E'` of a Banach lattice, ordered by `f ≤ g` iff `f(x) ≤ g(x)` for `x ≥ 0`,
is a Banach lattice, with the Riesz–Kantorovich formulas
`(f ∨ g)(x) = sup_{0 ≤ y ≤ x} f(y) + g(x - y)` and `(f ∧ g)(x) = inf_{0 ≤ y ≤ x} f(y) + g(x - y)`
for `x ≥ 0`.

The type synonym `LDual E` carries this structure (so that no order is put on `StrongDual ℝ E`
itself). The positive part is `φ⁺ = idealFun φ univ`, `φ⁺(x) = sup_{0 ≤ y ≤ x} φ(y)`
(`Lattice/Theorem27.lean`); `f ⊔ g = g + (f - g)⁺` and `f ⊓ g = f - (f - g)⁺`.

* `LDual.instLattice`, `LDual.instIsOrderedAddMonoid`, `LDual.instHasSolidNorm`: `E'` is a normed
  lattice, complete (`LDual.instCompleteSpace`), hence a Banach lattice.
* `LDual.abs_apply_le`: `|f y| ≤ |f|(|y|)`; `LDual.abs_apply_le_norm`: `|f|(x) ≤ ‖f‖ ‖x‖`.
* Bridges to the value-based predicates used elsewhere: `LDual.nonneg_iff` (`IsPosFun`) and
  `LDual.inf_eq_zero_iff` (`FDisjoint` is disjointness in the dual lattice).
-/

open Filter Topology Set

namespace GM

variable (E : Type*) [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

/-- The dual of a Banach lattice, with its lattice order. -/
def LDual : Type _ := StrongDual ℝ E

namespace LDual

noncomputable instance : NormedAddCommGroup (LDual E) := inferInstanceAs (NormedAddCommGroup (StrongDual ℝ E))
noncomputable instance : NormedSpace ℝ (LDual E) := inferInstanceAs (NormedSpace ℝ (StrongDual ℝ E))
instance : CompleteSpace (LDual E) := inferInstanceAs (CompleteSpace (StrongDual ℝ E))
instance : FunLike (LDual E) E ℝ := inferInstanceAs (FunLike (StrongDual ℝ E) E ℝ)
instance : ContinuousLinearMapClass (LDual E) ℝ E ℝ :=
  inferInstanceAs (ContinuousLinearMapClass (StrongDual ℝ E) ℝ E ℝ)

variable {E}

/-- The identification with the dual. -/
def toDual (f : LDual E) : StrongDual ℝ E := f
/-- The identification with the dual. -/
def ofDual (f : StrongDual ℝ E) : LDual E := f

@[simp] theorem toDual_apply (f : LDual E) (x : E) : toDual f x = f x := rfl
@[simp] theorem ofDual_apply (f : StrongDual ℝ E) (x : E) : ofDual f x = f x := rfl
@[simp] theorem toDual_ofDual (f : StrongDual ℝ E) : toDual (ofDual f) = f := rfl
@[simp] theorem ofDual_toDual (f : LDual E) : ofDual (toDual f) = f := rfl
theorem norm_toDual (f : LDual E) : ‖toDual f‖ = ‖f‖ := rfl
theorem norm_ofDual (f : StrongDual ℝ E) : ‖ofDual f‖ = ‖f‖ := rfl

@[ext] theorem ext {f g : LDual E} (h : ∀ x, f x = g x) : f = g :=
  ContinuousLinearMap.ext (f := toDual f) (g := toDual g) h

@[simp] theorem add_apply (f g : LDual E) (x : E) : (f + g) x = f x + g x := rfl
@[simp] theorem sub_apply (f g : LDual E) (x : E) : (f - g) x = f x - g x := rfl
@[simp] theorem neg_apply (f : LDual E) (x : E) : (-f) x = -f x := rfl
@[simp] theorem zero_apply (x : E) : (0 : LDual E) x = 0 := rfl
@[simp] theorem smul_apply (c : ℝ) (f : LDual E) (x : E) : (c • f) x = c * f x := rfl

/-- Two functionals agreeing on the positive cone are equal. -/
theorem ext_of_nonneg {f g : LDual E} (h : ∀ x, 0 ≤ x → f x = g x) : f = g := by
  ext x
  rw [← posPart_sub_negPart x, map_sub, map_sub, h _ (posPart_nonneg x), h _ (negPart_nonneg x)]

/-- The positive part `φ⁺(x) = sup_{0 ≤ y ≤ x} φ(y)`. -/
noncomputable def pos (φ : LDual E) : LDual E := idealFun (toDual φ) isIdealSet_univ

theorem pos_apply (φ : LDual E) {x : E} (hx : 0 ≤ x) :
    pos φ x = idealSup (toDual φ) univ x := idealFun_apply isIdealSet_univ hx

theorem le_pos_apply (φ : LDual E) {x y : E} (hy : 0 ≤ y) (hyx : y ≤ x) : φ y ≤ pos φ x := by
  rw [pos_apply φ (hy.trans hyx)]; exact le_idealSup hy hyx (mem_univ y)

theorem pos_apply_nonneg (φ : LDual E) {x : E} (hx : 0 ≤ x) : 0 ≤ pos φ x := by
  rw [pos_apply φ hx]; exact idealSup_nonneg hx isIdealSet_univ

theorem pos_apply_le (φ : LDual E) {x : E} (hx : 0 ≤ x) {B : ℝ}
    (h : ∀ y, 0 ≤ y → y ≤ x → φ y ≤ B) : pos φ x ≤ B := by
  rw [pos_apply φ hx]; exact idealSup_le hx isIdealSet_univ fun y hy hyx _ => h y hy hyx

/-- The least positive majorant on the cone. -/
theorem pos_apply_le_of {φ h : LDual E} (hpos : ∀ x, 0 ≤ x → 0 ≤ h x)
    (hle : ∀ x, 0 ≤ x → φ x ≤ h x) {x : E} (hx : 0 ≤ x) : pos φ x ≤ h x :=
  pos_apply_le φ hx fun y hy hyx => (hle y hy).trans (by
    have := hpos (x - y) (sub_nonneg.2 hyx)
    rw [map_sub] at this; linarith)

/-! ### The order and the lattice operations -/

instance instPartialOrder : PartialOrder (LDual E) where
  le f g := ∀ x, 0 ≤ x → f x ≤ g x
  le_refl f x _ := le_rfl
  le_trans f g h hfg hgh x hx := (hfg x hx).trans (hgh x hx)
  le_antisymm f g hfg hgf := ext_of_nonneg fun x hx => le_antisymm (hfg x hx) (hgf x hx)

theorem le_def {f g : LDual E} : f ≤ g ↔ ∀ x, 0 ≤ x → f x ≤ g x := Iff.rfl

theorem nonneg_iff {f : LDual E} : 0 ≤ f ↔ IsPosFun (toDual f) := Iff.rfl

noncomputable instance instLattice : Lattice (LDual E) where
  sup f g := g + pos (f - g)
  le_sup_left f g x hx := by
    show f x ≤ (g + pos (f - g)) x
    have := le_pos_apply (f - g) hx le_rfl
    simp only [sub_apply] at this
    simp only [add_apply]; linarith
  le_sup_right f g x hx := by
    show g x ≤ (g + pos (f - g)) x
    simp only [add_apply]; linarith [pos_apply_nonneg (f - g) hx]
  sup_le f g h hf hg x hx := by
    show (g + pos (f - g)) x ≤ h x
    have := pos_apply_le_of (φ := f - g) (h := h - g)
      (fun y hy => by simp only [sub_apply, sub_nonneg]; exact hg y hy)
      (fun y hy => by simp only [sub_apply]; linarith [hf y hy]) hx
    simp only [sub_apply] at this
    simp only [add_apply]; linarith
  inf f g := f - pos (f - g)
  inf_le_left f g x hx := by
    show (f - pos (f - g)) x ≤ f x
    simp only [sub_apply]; linarith [pos_apply_nonneg (f - g) hx]
  inf_le_right f g x hx := by
    show (f - pos (f - g)) x ≤ g x
    have := le_pos_apply (f - g) hx le_rfl
    simp only [sub_apply] at this ⊢; linarith
  le_inf h f g hf hg x hx := by
    show h x ≤ (f - pos (f - g)) x
    have := pos_apply_le_of (φ := f - g) (h := f - h)
      (fun y hy => by simp only [sub_apply, sub_nonneg]; exact hf y hy)
      (fun y hy => by simp only [sub_apply]; linarith [hg y hy]) hx
    simp only [sub_apply] at this ⊢; linarith

theorem sup_def (f g : LDual E) : f ⊔ g = g + pos (f - g) := rfl
theorem inf_def (f g : LDual E) : f ⊓ g = f - pos (f - g) := rfl

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (LDual E) where
  add_le_add_left a b h c x hx := by
    have := h x hx
    simp only [add_apply]; linarith

/-! ### The solid norm -/

/-- `|f y| ≤ |f|(|y|)`. -/
theorem abs_apply_le (f : LDual E) (y : E) : |f y| ≤ |f| |y| := by
  have h0 : 0 ≤ |f| := abs_nonneg f
  have hp : ∀ x, 0 ≤ x → f x ≤ |f| x := fun x hx => (le_abs_self f) x hx
  have hn : ∀ x, 0 ≤ x → -f x ≤ |f| x := fun x hx => (neg_le_abs f) x hx
  have hy : |f| |y| = |f| y⁺ + |f| y⁻ := by rw [← map_add, posPart_add_negPart]
  have hfy : f y = f y⁺ - f y⁻ := by rw [← map_sub, posPart_sub_negPart]
  have h1 := hp _ (posPart_nonneg y)
  have h2 := hn _ (negPart_nonneg y)
  have h3 := hn _ (posPart_nonneg y)
  have h4 := hp _ (negPart_nonneg y)
  rw [abs_le]; constructor <;> linarith

/-- `|f|(x) ≤ ‖f‖ ‖x‖` for `x ≥ 0`. -/
theorem abs_apply_le_norm (f : LDual E) {x : E} (hx : 0 ≤ x) : |f| x ≤ ‖f‖ * ‖x‖ := by
  have habs : |f| = -f + pos (f - -f) := rfl
  rw [habs, add_apply, neg_apply]
  have : pos (f - -f) x ≤ ‖f‖ * ‖x‖ + f x := pos_apply_le _ hx fun y hy hyx => by
    have h2 : |2 • y - x| ≤ x := by
      refine abs_le'.2 ⟨?_, ?_⟩
      · rw [sub_le_iff_le_add, two_nsmul]; exact add_le_add hyx hyx
      · have : 0 ≤ 2 • y := by rw [two_nsmul]; exact add_nonneg hy hy
        rw [neg_sub, sub_le_self_iff]; exact this
    have h3 : ‖2 • y - x‖ ≤ ‖x‖ := norm_le_norm_of_abs_le_abs (by rwa [abs_of_nonneg hx])
    have h4 : f (2 • y - x) ≤ ‖f‖ * ‖x‖ :=
      (le_abs_self _).trans (((toDual f).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)))
    rw [map_sub, map_nsmul, two_nsmul] at h4
    simp only [sub_apply, neg_apply]
    linarith
  linarith

theorem norm_abs_le (f : LDual E) : ‖|f|‖ ≤ ‖f‖ := by
  refine (toDual |f|).opNorm_le_bound (norm_nonneg f) fun z => ?_
  rw [Real.norm_eq_abs, toDual_apply]
  calc |(|f|) z| ≤ |(|f|)| |z| := abs_apply_le _ z
    _ = |f| |z| := by rw [abs_abs]
    _ ≤ ‖f‖ * ‖|z|‖ := abs_apply_le_norm f (abs_nonneg z)
    _ = ‖f‖ * ‖z‖ := by rw [norm_abs_eq_norm]

instance instHasSolidNorm : HasSolidNorm (LDual E) where
  solid f g h := by
    refine (toDual f).opNorm_le_bound (norm_nonneg g) fun y => ?_
    rw [Real.norm_eq_abs, toDual_apply]
    calc |f y| ≤ |f| |y| := abs_apply_le f y
      _ ≤ |g| |y| := h _ (abs_nonneg y)
      _ ≤ ‖g‖ * ‖|y|‖ := abs_apply_le_norm g (abs_nonneg y)
      _ = ‖g‖ * ‖y‖ := by rw [norm_abs_eq_norm]

theorem norm_abs (f : LDual E) : ‖|f|‖ = ‖f‖ := norm_abs_eq_norm f

/-! ### Bridges to `FDisjoint` -/

/-- For positive `f`, `g`, the dual-lattice infimum is zero iff `f`, `g` are disjoint in the
Riesz–Kantorovich sense used elsewhere (`FDisjoint`). -/
theorem inf_eq_zero_iff {f g : LDual E} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    f ⊓ g = 0 ↔ FDisjoint (toDual f) (toDual g) := by
  constructor
  · intro h u hu ε hε
    have hu' : (f - pos (f - g)) u = 0 := by
      have := congrArg (fun φ : LDual E => φ u) h
      simpa [inf_def] using this
    rw [sub_apply, pos_apply _ hu] at hu'
    obtain ⟨_, ⟨y, ⟨hy, hyu, -⟩, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup
      (⟨(f - g) 0, 0, ⟨le_rfl, hu, mem_univ _⟩, rfl⟩ :
        ((fun y => toDual (f - g) y) '' {y | 0 ≤ y ∧ y ≤ u ∧ y ∈ univ}).Nonempty)
      (show idealSup (toDual (f - g)) univ u - ε < idealSup (toDual (f - g)) univ u by linarith)
    refine ⟨u - y, sub_nonneg.2 hyu, sub_le_self _ hy, ?_⟩
    simp only [toDual_apply, sub_apply, sub_sub_cancel] at hlt ⊢
    rw [map_sub]
    linarith
  · intro h
    refine ext_of_nonneg fun u hu => le_antisymm ?_ ((le_inf hf hg) u hu)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨x, hx0, hxu, hlt⟩ := h u hu ε hε
    have hp := le_pos_apply (f - g) (sub_nonneg.2 hxu) (sub_le_self u hx0)
    simp only [toDual_apply, map_sub] at hlt
    rw [inf_def, sub_apply, zero_apply]
    simp only [sub_apply, map_sub] at hp
    linarith

/-- Positive functionals in the sense of `IsPosFun`. -/
theorem nonneg_ofDual {f : StrongDual ℝ E} : 0 ≤ ofDual f ↔ IsPosFun f := Iff.rfl

end LDual

end GM
