import Mathlib

/-!
# Packing conditions for atomic traces

`research/atomic-packing.md`, §"Equivalence of the numerical conditions".

Atoms are indexed by a type `ι` with positive masses `w`. Equal masses at distinct atoms are
distinct atoms. For a gauge `Φ`, condition (1) is

  `Φ(∑ⱼ w(Fⱼ)) ≥ η · minⱼ Φ(w(Fⱼ))` for every `m` pairwise disjoint nonempty finite sets,

with some `m ≥ 2`, `η > 1`, and condition (2) is

  `(∑ⱼ Φ(w(Fⱼ))^q)^{1/q} ≤ A Φ(∑ⱼ w(Fⱼ))` for every finite disjoint family,

with some `1 < q < ∞`, `A < ∞`. We prove `(1) ⇔ (2)` (`packing_iff_powerPacking`).

The proof needs only that `Φ` is nonnegative and nondecreasing on `(0, ∞)`; concavity is not
used.

The "`k` sets with largest values" in the note are handled by a strict ranking of the family
(`rank`): the `r`-th ranked set has `r` sets of at least its value above it.
-/

open Finset

namespace GM.AtomicPacking

variable {ι : Type*} (w : ι → ℝ) (Φ : ℝ → ℝ)

/-- The trace `w(F) = ∑_{i ∈ F} wᵢ` of a finite set of atoms. -/
def mass (F : Finset ι) : ℝ := ∑ i ∈ F, w i

/-- A family of pairwise disjoint nonempty finite sets of atoms, indexed by `S`. -/
structure Admissible {κ : Type*} (S : Finset κ) (F : κ → Finset ι) : Prop where
  disj : (S : Set κ).PairwiseDisjoint F
  ne : ∀ j ∈ S, (F j).Nonempty

/-- Condition (1) of the note with parameters `m`, `η`. The minimum is expressed through a
common lower bound `c`. -/
def Packing (m : ℕ) (η : ℝ) : Prop :=
  ∀ F : Fin m → Finset ι, Admissible univ F → ∀ c : ℝ,
    (∀ j, c ≤ Φ (mass w (F j))) → η * c ≤ Φ (∑ j, mass w (F j))

/-- Condition (2) of the note with parameters `q`, `A`, raised to the power `q`, for nonempty
families (for the empty family the total trace is `0`, where `Φ` need not be defined). -/
def PowerPacking (q A : ℝ) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (F : Fin k → Finset ι), Admissible univ F →
    ∑ j, Φ (mass w (F j)) ^ q ≤ (A * Φ (∑ j, mass w (F j))) ^ q

variable {w Φ}

theorem mass_pos (hw : ∀ i, 0 < w i) {F : Finset ι} (hF : F.Nonempty) : 0 < mass w F :=
  sum_pos (fun i _ => hw i) hF

theorem Admissible.mono {κ : Type*} {S T : Finset κ} {F : κ → Finset ι} (h : Admissible S F)
    (hTS : T ⊆ S) : Admissible T F :=
  ⟨h.disj.subset (by simpa using hTS), fun j hj => h.ne j (hTS hj)⟩

theorem sum_mass_pos (hw : ∀ i, 0 < w i) {κ : Type*} {S : Finset κ} {F : κ → Finset ι}
    (hF : Admissible S F) (hS : S.Nonempty) : 0 < ∑ j ∈ S, mass w (F j) :=
  sum_pos (fun j hj => mass_pos hw (hF.ne j hj)) hS

/-- `n` pairwise disjoint subsets of size `N` inside a finset with at least `n N` elements. -/
theorem exists_blocks {κ : Type*} [DecidableEq κ] :
    ∀ (n N : ℕ) (S : Finset κ), n * N ≤ S.card →
      ∃ B : Fin n → Finset κ, (∀ i, B i ⊆ S) ∧ (∀ i, (B i).card = N) ∧
        Pairwise (Function.onFun Disjoint B)
  | 0, _, _, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, N, S, h => by
    obtain ⟨B₀, hB₀S, hB₀⟩ := exists_subset_card_eq (show N ≤ S.card by nlinarith)
    have hrest : n * N ≤ (S \ B₀).card := by
      rw [card_sdiff_of_subset hB₀S, hB₀]; rw [Nat.succ_mul] at h; omega
    obtain ⟨B, hBS, hBc, hBd⟩ := exists_blocks n N (S \ B₀) hrest
    refine ⟨Fin.cons B₀ B, fun i => ?_, fun i => ?_, ?_⟩
    · refine Fin.cases hB₀S (fun i => ?_) i
      simpa using (hBS i).trans sdiff_subset
    · refine Fin.cases (by simpa using hB₀) (fun i => by simpa using hBc i) i
    · have hdis : ∀ i, Disjoint B₀ (B i) := fun i =>
        disjoint_of_subset_right (hBS i) disjoint_sdiff
      intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => simpa [Function.onFun] using hdis j
      | succ i =>
        induction j using Fin.cases with
        | zero => simpa [Function.onFun] using (hdis i).symm
        | succ j =>
          simpa [Function.onFun] using hBd (fun h => hij (by rw [h]))

/-- Iterating condition (1): `m^l` disjoint sets with gauge values `≥ c` have total gauge value
`≥ η^l c`. -/
theorem iterate (hw : ∀ i, 0 < w i) (hmono : MonotoneOn Φ (Set.Ioi 0)) {m : ℕ} (hm : 1 ≤ m)
    {η : ℝ} (hP : Packing w Φ m η) {κ : Type*} [DecidableEq κ] (l : ℕ) :
    ∀ (S : Finset κ) (F : κ → Finset ι), Admissible S F → m ^ l ≤ S.card →
      ∀ c : ℝ, 0 ≤ c → (∀ j ∈ S, c ≤ Φ (mass w (F j))) →
        η ^ l * c ≤ Φ (∑ j ∈ S, mass w (F j)) := by
  classical
  induction l with
  | zero =>
    intro S F hF hcard c _ hc
    obtain ⟨j, hj⟩ : S.Nonempty := card_pos.1 (by simpa using hcard)
    have hle : mass w (F j) ≤ ∑ j ∈ S, mass w (F j) :=
      single_le_sum (fun j hj => (mass_pos hw (hF.ne j hj)).le) hj
    simpa using (hc j hj).trans
      (hmono (mass_pos hw (hF.ne j hj)) (lt_of_lt_of_le (mass_pos hw (hF.ne j hj)) hle) hle)
  | succ l ih =>
    intro S F hF hcard c hc0 hc
    obtain ⟨B, hBS, hBc, hBd⟩ := exists_blocks m (m ^ l) S (by rw [← pow_succ']; exact hcard)
    have hBne : ∀ i, (B i).Nonempty := fun i =>
      card_pos.1 (by rw [hBc i]; exact pow_pos (by omega) l)
    set G : Fin m → Finset ι := fun i => (B i).biUnion F with hG
    have hBdisj : ∀ i, ((B i : Set κ)).PairwiseDisjoint F := fun i =>
      hF.disj.subset (by simpa using hBS i)
    have hmassG : ∀ i, mass w (G i) = ∑ a ∈ B i, mass w (F a) := fun i =>
      sum_biUnion (hBdisj i)
    have hGadm : Admissible univ G := by
      refine ⟨fun i _ j _ hij => ?_, fun i _ => ?_⟩
      · simp only [Function.onFun, hG]
        rw [disjoint_biUnion_left]
        intro a ha
        rw [disjoint_biUnion_right]
        intro b hb
        have hab : a ≠ b := fun h => by
          subst h
          exact (disjoint_left.1 (hBd hij)) ha hb
        exact hF.disj (hBS i ha) (hBS j hb) hab
      · obtain ⟨a, ha⟩ := hBne i
        obtain ⟨x, hx⟩ := hF.ne a (hBS i ha)
        exact ⟨x, by simp only [hG]; exact mem_biUnion.2 ⟨a, ha, hx⟩⟩
    have hGval : ∀ i, η ^ l * c ≤ Φ (mass w (G i)) := by
      intro i
      rw [hmassG i]
      exact ih (B i) F (hF.mono (hBS i)) (by rw [hBc i]) c hc0
        (fun j hj => hc j (hBS i hj))
    have hstep := hP G hGadm (η ^ l * c) hGval
    -- compare the total of the blocks with the total of `S`
    have hsub : (univ.biUnion B) ⊆ S := biUnion_subset.2 fun i _ => hBS i
    have htot : ∑ i, mass w (G i) = ∑ a ∈ univ.biUnion B, mass w (F a) := by
      rw [sum_biUnion (fun i _ j _ hij => hBd hij)]
      exact sum_congr rfl fun i _ => hmassG i
    have hm0 : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    have hpos : 0 < ∑ i, mass w (G i) := sum_mass_pos hw hGadm hm0
    have hle : ∑ i, mass w (G i) ≤ ∑ j ∈ S, mass w (F j) := by
      rw [htot]
      exact sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => (mass_pos hw (hF.ne j hj)).le
    calc η ^ (l + 1) * c = η * (η ^ l * c) := by ring
      _ ≤ Φ (∑ i, mass w (G i)) := hstep
      _ ≤ Φ (∑ j ∈ S, mass w (F j)) := hmono hpos (lt_of_lt_of_le hpos hle) hle

/-! ### Ranking a finite family -/

section Rank

noncomputable section

variable {k : ℕ} (v : Fin k → ℝ)

/-- Sort key: larger values first, ties broken by index. -/
def key (j : Fin k) : Lex (ℝᵒᵈ × Fin k) := toLex (OrderDual.toDual (v j), j)

/-- The members ranked at or above `j`. -/
def above (j : Fin k) : Finset (Fin k) := univ.filter fun i => key v i ≤ key v j

/-- The strict rank of `j`: `1` for the largest value, `k` for the smallest. -/
def rank (j : Fin k) : ℕ := (above v j).card

theorem mem_above_self (j : Fin k) : j ∈ above v j := by simp [above]

theorem val_le_of_mem_above {i j : Fin k} (h : i ∈ above v j) : v j ≤ v i := by
  rw [above, mem_filter] at h
  replace h := h.2
  simp only [key] at h
  rcases (Prod.Lex.toLex_le_toLex).1 h with h | ⟨h, _⟩
  · exact (OrderDual.toDual_lt_toDual.1 h).le
  · exact (OrderDual.toDual_inj.1 h).ge

theorem rank_pos (j : Fin k) : 1 ≤ rank v j := card_pos.2 ⟨j, mem_above_self v j⟩

theorem rank_le (j : Fin k) : rank v j ≤ k := by
  unfold rank; simpa using card_le_univ (above v j)

theorem key_injective : Function.Injective (key v) := by
  intro i j h
  simp only [key] at h
  exact (Prod.ext_iff.1 (toLex.injective h)).2

theorem rank_injective : Function.Injective (rank v) := by
  intro i j h
  by_contra hij
  rcases lt_or_gt_of_ne ((key_injective v).ne hij) with hlt | hlt
  · have hss : above v i ⊂ above v j := by
      refine ssubset_iff_of_subset (fun x hx => ?_) |>.2 ⟨j, mem_above_self v j, ?_⟩
      · simp only [above, mem_filter, mem_univ, true_and] at hx ⊢
        exact hx.trans hlt.le
      · simp [above, not_le.2 hlt]
    exact absurd h (card_lt_card hss).ne
  · have hss : above v j ⊂ above v i := by
      refine ssubset_iff_of_subset (fun x hx => ?_) |>.2 ⟨i, mem_above_self v i, ?_⟩
      · simp only [above, mem_filter, mem_univ, true_and] at hx ⊢
        exact hx.trans hlt.le
      · simp [above, not_le.2 hlt]
    exact absurd h.symm (card_lt_card hss).ne

/-- Summing a nonnegative function of the rank is at most summing it over `1, …, k`. -/
theorem sum_rank_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (hs : Summable f) :
    ∑ j, f (rank v j) ≤ ∑' n, f n := by
  rw [← sum_image (fun i _ j _ h => rank_injective v h)]
  exact hs.sum_le_tsum _ (fun n _ => hf n)

end

end Rank

/-! ### The equivalence -/

theorem powerPacking_of_packing (hw : ∀ i, 0 < w i) (hmono : MonotoneOn Φ (Set.Ioi 0))
    (hΦ0 : ∀ t, 0 < t → 0 ≤ Φ t) {m : ℕ} (hm : 2 ≤ m) {η : ℝ} (hη : 1 < η)
    (hP : Packing w Φ m η) :
    ∃ q > 1, ∃ A > 0, PowerPacking w Φ q A := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast hm
  set θ := Real.log η / Real.log m with hθ
  have hlm : 0 < Real.log m := Real.log_pos hm1
  have hθpos : 0 < θ := div_pos (Real.log_pos hη) hlm
  have hmθ : (m : ℝ) ^ θ = η := by
    rw [Real.rpow_def_of_pos (by linarith), hθ, mul_div_cancel₀ _ hlm.ne',
      Real.exp_log (by linarith)]
  set q := 1 + 2 / θ with hq
  have hq1 : 1 < q := by have : 0 < 2 / θ := by positivity
                         linarith
  have hqθ : 1 < θ * q := by
    rw [hq, mul_add, mul_one, mul_div_cancel₀ _ hθpos.ne']; linarith
  set f : ℕ → ℝ := fun n => ((n : ℝ) ^ (θ * q))⁻¹ with hf
  have hfs : Summable f := Real.summable_nat_rpow_inv.2 hqθ
  have hf0 : ∀ n, 0 ≤ f n := fun n => inv_nonneg.2 (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  set Z := ∑' n, f n
  have hZ : 0 ≤ Z := tsum_nonneg hf0
  refine ⟨q, hq1, η * (Z + 1) ^ (1 / q), by positivity, fun k hk F hF => ?_⟩
  classical
  set T := ∑ j, mass w (F j)
  set v : Fin k → ℝ := fun j => Φ (mass w (F j)) with hv
  have hv0 : ∀ j, 0 ≤ v j := fun j => hΦ0 _ (mass_pos hw (hF.ne j (mem_univ j)))
  have hΦT : 0 ≤ Φ T := hΦ0 _ (sum_mass_pos hw hF ⟨⟨0, hk⟩, mem_univ _⟩)
  -- each value is at most `η Φ(T) rank^{-θ}`
  have hbound : ∀ j, v j * (rank v j : ℝ) ^ θ ≤ η * Φ T := by
    intro j
    set r := rank v j
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast rank_pos v j
    obtain ⟨l, hl1, hl2⟩ := exists_nat_pow_near hr1 hm1
    have hl1' : m ^ l ≤ (above v j).card := by exact_mod_cast hl1
    have hit := iterate hw hmono (by omega) hP l (above v j) F
      (hF.mono (subset_univ _)) hl1' (v j) (hv0 j) (fun i hi => val_le_of_mem_above v hi)
    have hsubT : ∑ i ∈ above v j, mass w (F i) ≤ T :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
        (mass_pos hw (hF.ne i (mem_univ i))).le
    have hpos : 0 < ∑ i ∈ above v j, mass w (F i) :=
      sum_mass_pos hw (hF.mono (subset_univ _)) ⟨j, mem_above_self v j⟩
    have hT : η ^ l * v j ≤ Φ T := hit.trans (hmono hpos (lt_of_lt_of_le hpos hsubT) hsubT)
    have hrθ : (r : ℝ) ^ θ ≤ η ^ (l + 1) := by
      calc (r : ℝ) ^ θ ≤ ((m : ℝ) ^ (l + 1)) ^ θ :=
            Real.rpow_le_rpow (by linarith) hl2.le hθpos.le
        _ = ((m : ℝ) ^ θ) ^ (l + 1) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_comm,
              Real.rpow_mul (by linarith), Real.rpow_natCast]
        _ = η ^ (l + 1) := by rw [hmθ]
    calc v j * (r : ℝ) ^ θ ≤ v j * η ^ (l + 1) := mul_le_mul_of_nonneg_left hrθ (hv0 j)
      _ = η * (η ^ l * v j) := by ring
      _ ≤ η * Φ T := mul_le_mul_of_nonneg_left hT (by linarith)
  have hv_le : ∀ j, v j ^ q ≤ (η * Φ T) ^ q * f (rank v j) := by
    intro j
    have hr : 0 < (rank v j : ℝ) ^ θ :=
      Real.rpow_pos_of_pos (by exact_mod_cast rank_pos v j) _
    have h1 : v j ≤ η * Φ T * ((rank v j : ℝ) ^ θ)⁻¹ := by
      rw [le_mul_inv_iff₀ hr]; exact hbound j
    calc v j ^ q ≤ (η * Φ T * ((rank v j : ℝ) ^ θ)⁻¹) ^ q :=
          Real.rpow_le_rpow (hv0 j) h1 (by linarith)
      _ = (η * Φ T) ^ q * f (rank v j) := by
          rw [Real.mul_rpow (by positivity) (by positivity), hf]
          congr 1
          rw [Real.inv_rpow hr.le, ← Real.rpow_mul (Nat.cast_nonneg _)]
  calc ∑ j, Φ (mass w (F j)) ^ q = ∑ j, v j ^ q := rfl
    _ ≤ ∑ j, (η * Φ T) ^ q * f (rank v j) := sum_le_sum fun j _ => hv_le j
    _ = (η * Φ T) ^ q * ∑ j, f (rank v j) := (mul_sum _ _ _).symm
    _ ≤ (η * Φ T) ^ q * (Z + 1) :=
        mul_le_mul_of_nonneg_left ((sum_rank_le v f hf0 hfs).trans (by linarith))
          (by positivity)
    _ = (η * (Z + 1) ^ (1 / q) * Φ T) ^ q := by
        rw [show η * (Z + 1) ^ (1 / q) * Φ T = (Z + 1) ^ (1 / q) * (η * Φ T) by ring,
          Real.mul_rpow (x := (Z + 1) ^ (1 / q)) (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity : (0:ℝ) ≤ Z + 1),
          one_div_mul_cancel (by linarith : q ≠ 0), Real.rpow_one]
        ring

theorem packing_of_powerPacking (hw : ∀ i, 0 < w i) (hΦ0 : ∀ t, 0 < t → 0 ≤ Φ t)
    {q A : ℝ} (hq : 1 < q) (hA : 0 < A) (hP : PowerPacking w Φ q A) :
    ∃ m ≥ 2, ∃ η > 1, Packing w Φ m η := by
  have hq0 : 0 < q := by linarith
  set m : ℕ := ⌈A ^ q⌉₊ + 2 with hm
  have hmA : A ^ q < m := by
    have := Nat.le_ceil (A ^ q)
    rw [hm]; push_cast; linarith
  have hmq : A < (m : ℝ) ^ (1 / q) := by
    have h := Real.rpow_lt_rpow (by positivity) hmA (show 0 < 1 / q by positivity)
    rwa [← Real.rpow_mul hA.le, mul_one_div_cancel hq0.ne', Real.rpow_one] at h
  refine ⟨m, by omega, (m : ℝ) ^ (1 / q) / A, (one_lt_div hA).2 hmq, fun F hF c hc => ?_⟩
  have hmpos : 0 < m := by omega
  have hT : 0 < ∑ j, mass w (F j) := sum_mass_pos hw hF ⟨⟨0, hmpos⟩, mem_univ _⟩
  have hΦT := hΦ0 _ hT
  rcases le_or_gt c 0 with hc0 | hc0
  · have : (m : ℝ) ^ (1 / q) / A * c ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hc0
    linarith
  have hsum := hP m hmpos F hF
  have hlow : (m : ℝ) * c ^ q ≤ ∑ j, Φ (mass w (F j)) ^ q := by
    calc (m : ℝ) * c ^ q = ∑ _j : Fin m, c ^ q := by simp
      _ ≤ ∑ j, Φ (mass w (F j)) ^ q :=
          sum_le_sum fun j _ => Real.rpow_le_rpow hc0.le (hc j) hq0.le
  have key : ((m : ℝ) ^ (1 / q) * c) ^ q ≤ (A * Φ (∑ j, mass w (F j))) ^ q := by
    rw [Real.mul_rpow (by positivity) hc0.le, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hq0.ne', Real.rpow_one]
    exact hlow.trans hsum
  have key' := (Real.rpow_le_rpow_iff (by positivity) (by positivity) hq0).1 key
  rw [div_mul_eq_mul_div, div_le_iff₀ hA]
  linarith

/-- **`atomic-packing.md`, equivalence of (1) and (2).** For a nonnegative nondecreasing gauge
on `(0, ∞)` and atoms with positive masses, the disjoint-group condition (1) holds for some
`m ≥ 2`, `η > 1` if and only if the power-sum condition (2) holds for some `q > 1`, `A > 0`. -/
theorem packing_iff_powerPacking (hw : ∀ i, 0 < w i) (hmono : MonotoneOn Φ (Set.Ioi 0))
    (hΦ0 : ∀ t, 0 < t → 0 ≤ Φ t) :
    (∃ m ≥ 2, ∃ η > 1, Packing w Φ m η) ↔ ∃ q > 1, ∃ A > 0, PowerPacking w Φ q A := by
  constructor
  · rintro ⟨m, hm, η, hη, hP⟩
    exact powerPacking_of_packing hw hmono hΦ0 hm hη hP
  · rintro ⟨q, hq, A, hA, hP⟩
    exact packing_of_powerPacking hw hΦ0 hq hA hP

end GM.AtomicPacking
