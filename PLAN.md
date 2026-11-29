# Lean formalization plan

Goal: a Lean 4 + Mathlib formalization of van den Bosch's thesis *(Grothendieck property of weak \(L^p\) and Marcinkiewicz spaces)* and of the research notes in `../research/`, built from elementary real analysis up to the noncommutative results.

## Ground rules

- **One Lean declaration per numbered statement.** Names carry their source, e.g. `Thesis.lemma_3_29`, `Notes.AtomicPacking.packing_iff_power`. The docstring quotes the number or the note anchor.
- **No `sorry` in finished stages.** Established theorems from the literature that Mathlib lacks (Eberlein–Šmulian, Grothendieck's \(C(K)\) theorem, Kakutani representation, Maharam, Kosaki interpolation, …) go in `Imported/` as explicitly named hypotheses (`structure … : Prop` passed as arguments, or clearly marked `axiom`s in one file), each with its reference. `STATUS.md` lists every one of them; replacing them by proofs is a later stage.
- **Statements first, proofs after.** Each stage starts by writing all statements with `sorry`, checks that they typecheck and say what the thesis says, then removes the sorries one by one.
- **Discrepancies are recorded.** If a proof in the thesis or a note fails as written (missing hypothesis, wrong constant), it goes in `FINDINGS.md` with the fix, and the note itself gets corrected.
- The `lean/` folder gets its own local git repository; each stage that builds cleanly is committed.

## What Mathlib already provides

Normed spaces, duals, `WeakSpace`/`WeakDual`, Banach–Alaoglu, Hahn–Banach, `NormedLatticeAddCommGroup`, measures, \(L^p\), weak-type seminorms (`wnorm`, `MemWLp`), concavity (`ConcaveOn`), real Riesz–Markov–Kakutani, \(C^*\)-algebras, matrices and their spectral theorem, a minimal `VonNeumannAlgebra`.

Not in Mathlib: the Grothendieck property, Eberlein–Šmulian, the Dunford–Pettis criterion, L-/M-space representation, decreasing rearrangements and Marcinkiewicz spaces, measure-algebra isomorphisms, traces on von Neumann algebras, noncommutative \(L^p\), real interpolation (\(K\)-functional), Kosaki/Haagerup \(L^p\).

## Stages

### Stage 0 – setup
Install elan and Mathlib (cache ≈ 6 GB), build an empty project `GrothendieckMarcinkiewicz`, check that the build fits the memory cap.

### Stage 1 – gauges (real analysis only; fully provable)
Concave gauges \(\psi\), dilation function \(M_\psi(s,t)\), lower and upper doubling gaps, slowly varying gauges.
- Thesis: Lemmas 3.29, 3.30, 3.32 (the numerical conditions; equivalence of the \(\liminf\) forms).
- `atomic-packing.md`: equivalence of the packing conditions (1) ⇔ (2); polygonal concave interpolation and the slope-drop representation (6); the shell sum (8).
- `tolerance-scales.md`: the Abel-summation pointwise criterion (S); concavity of \(\log\psi(e^{-u})\) for the standard gauges.
- `noncommuting-density-changes.md`: the scalar side of the sharpness condition \(\max(\eta,1-\eta)(1-\alpha)<1/2\).
- Lower power estimate ⇔ lower doubling gap (Matuszewska-type indices).

### Stage 2 – Banach spaces (thesis ch. 1)
`GrothendieckSpace E`: weak\* null sequences in \(E'\) are weakly null.
- Lemmas 1.9, 1.10, 1.25, 1.26, 1.28, 1.29, 1.30; reflexive ⇒ Grothendieck; Theorem 1.23 (reflexivity characterizations), via Goldstine.
- Imported: Eberlein–Šmulian (1.15), Gantmacher (1.19), Theorem 1.27, Grothendieck's \(C(K)\) theorem (1.31).

### Stage 3 – Banach lattices and Lotz's theorem (ch. 2)
- Lemmas 2.4–2.8, 2.27, 2.31, 2.32; Corollary 2.29; Proposition 2.33.
- L-spaces/M-spaces, principal ideals; `ca(Σ)` is an L-space (2.17).
- Imported at first: Kakutani–Bohnenblust–Nakano (2.13–2.15), Dunford–Pettis (2.26), Grothendieck's weak compactness criterion (2.24), Theorem 2.21.
- Targets: Proposition 2.22 and **Lotz's Theorem 2.34** (sufficient conditions for a Banach lattice to be Grothendieck).

### Stage 4 – rearrangement-invariant function spaces (ch. 3)
- Function norms, Fatou property ⇒ completeness (3.1–3.4).
- Distribution function, decreasing rearrangement \(f^*\), maximal function \(f^{**}\) and their properties (3.7–3.18); first check what the Marcinkiewicz-interpolation work in Mathlib already supplies.
- Weak \(L^p\): quasi-norm, normability, equivalence of norms (3.6, 3.14, 3.19, 3.20); Proposition 3.24 (non-atomic sets of prescribed measure), Theorem 3.25, Lemmas 3.26–3.27.
- Marcinkiewicz spaces \(M_\psi\) (3.28), Lemma 3.31.

### Stage 5 – the Lebesgue interval (ch. 4–5)
- Lemma 4.2 (measure-preserving rearrangement maps), **Theorem 4.3**: \(L^{p,\infty}(0,\gamma)\) is Grothendieck.
- Lemmas 5.2, 5.4, Proposition 5.3, **Theorem 5.5**: characterization of Grothendieck \(M_\psi(0,\gamma)\).
- Imported: the existence result on symmetric functionals ([19] in the thesis) and Theorem 5.1 (Lozanovskii).

### Stage 6 – arbitrary measure spaces (ch. 6)
- Fréchet–Nikodym metric, measure algebras, Boolean isomorphisms (6.1–6.5); Lemma 6.6.
- Imported first, proved later: Maharam/Carathéodory classification (6.2, 6.4).
- Proposition 6.7, **Theorem 6.8**, **Corollary 6.9**.
- End of thesis formalization.

### Stage 7 – commutative and atomic generalizations
- Atomic measures and sequence spaces: `atomic-packing.md`, `atomic-classification.md` (commutative part), clipping estimate (3), Lorentz-predual factorization, complemented \(\ell_1\) obstructions.
- Real interpolation: \(K\)-functional, weak interpolation spaces, `little-space.md` (M-ideal and bidual theorem).
- `quantitative.md`, `quantitative-kernels.md` (commutative case): quantitative Grothendieck constants, uniformly superreflexive products, Bochner \(L^\infty\).

### Stage 8 – finite-dimensional noncommutative theory
Matrix algebras with a weighted trace; singular values; matrix Marcinkiewicz spaces.

- Fixed tensor-power transitions. `Matrix/TensorTransition.lean` checks the scalar replication bounds and counts balanced blocks. The next finite piece is to connect those blocks and a fixed prefix to the shifted tensor eigenvalues. The later operator step is the contractive corner retraction and scaling identity.
- `atomic-block-products.md` (finite blocks, rank-growth, diagonal equivalence).
- The \(2\times2\) sharpness example in `noncommuting-density-changes.md`.
- The finite corner statements of `spectral-corners.md`, `weighted-spectral-bands.md`, `clustered-spectra.md`, `matching-mass-stability.md`.

### Stage 9 – semifinite von Neumann algebras
Library development: normal semifinite traces, \(\tau\)-measurable operators, generalized singular values, noncommutative \(L^p\) and Marcinkiewicz spaces.
- `atomic-packing.md` and `atomic-classification.md` in full, `semifinite-matching-stability.md`, `logarithmic-density-stability.md`, `modular-bands.md` (semifinite parts).
- Imported: Gao–Huang–Xu results (Theorem 1.1, Lemma 2.4, Proposition 3.16), Pfitzner's theorem that \(C^*\)-algebras are Grothendieck where needed.

### Stage 10 – states, Kosaki spaces, type III
Requires Haagerup \(L^p\) and Kosaki interpolation, which do not exist in any proof assistant. They are imported as hypotheses on an abstract interpolation couple, so the arguments of the notes can still be checked:
`one-sided-classification.md`, `two-state-obstruction.md`, `interpolation.md`, `logarithmic-state-spaces.md`, `diffuse-state-obstruction.md`, `state-endpoint-factorization.md`, `noncommuting-density-changes.md`, `centralizer-perturbations.md`, `tolerance-scales.md` (operator parts).

### Stage 11 – removing imports
Kühn’s sufficiency theorem is the remaining explicit literature input in the thesis build. Proposition 2.33 is proved in `Lattice/Prop233.lean`. Consult `STATUS.md` before extending this stage to operator-algebraic inputs.

## Order and size estimate

Stages 1–2 are the right first milestone: they are self-contained and fully provable, and they establish the conventions. Stages 3–6 complete the thesis modulo the imported classical theorems. Stages 7–8 are mostly provable with Mathlib's existing tools. Stages 9–10 need new library foundations and will rely on imported hypotheses for a long time. Stage 11 is open-ended.

## Files

```
lean/
  PLAN.md  STATUS.md  FINDINGS.md
  lakefile.toml  lean-toolchain
  GrothendieckMarcinkiewicz/
    Gauge/ …          stage 1
    Banach/ …         stage 2
    Lattice/ …        stage 3
    FunctionSpace/ …  stages 4–6
    Atomic/ … Interpolation/ …   stage 7
    Matrix/ …         stage 8
    Semifinite/ … State/ …       stages 9–10
    Imported/ …       named external theorems
```

### Stage 12 – full self-containment of the thesis (requested 2026-11-28)

Goal: every numbered statement of the thesis proved, and no imported hypotheses.

Roadmap for the original imports and supporting statements (thesis route, dependencies first):

1. **Proposition 2.33** (proved by the extraction route below):
   - Definitions 2.9–2.10 (M-/L-spaces).
   - Lemma 2.12: the principal ideal with the order unit norm is an M-space.
   - Lemma 2.27 and Corollary 2.29: finitely disjoint normalized sets in L-spaces.
   - Theorem 2.13: duals of L- and M-spaces.
   - Theorem 2.14: Kakutani's representation of M-spaces with unit as `C(K)`. Here `K` is the
     space of unital lattice homomorphisms; uses Krein–Milman and the lattice Stone–Weierstrass
     theorem from Mathlib.
   - Theorem 2.19: Riesz–Markov–Kakutani for `C(K)`. Mathlib has the positive case (`RealRMK`);
     the signed case goes through `idealFun`.
   - Lemma 2.23, Theorem 2.26 (Dunford–Pettis), Theorem 2.24 (Grothendieck's criterion).
2. **Theorem 2.21 (Kühn)**: no proof in the thesis.
   - For the interpolation property: weak* null ⇒ absolute values weak* null.
   - In a dual with order continuous norm: disjoint extraction (band projections in `E'`),
     weak compactness of order intervals.
3. **Background statements** the formal proofs bypassed:
   - Chapter 1: Lemmas 1.6–1.10, 1.14, Theorem 1.15 (Eberlein–Šmulian), Corollary 1.17,
     Theorem 1.19 (Gantmacher), Lemma 1.20, Theorem 1.22 (Goldstine), Theorem 1.23,
     Theorem 1.31.
   - Chapter 2: Lemma 2.31.
   - Chapter 3: Lemma 3.5 and 3.9, Lemmas 3.14, 3.20, 3.22, 3.23, Proposition 3.24,
     Theorem 3.25, Lemma 3.26.
   - Chapter 6: Lemmas 6.2, 6.5.

Order: 1 (bottom-up), then 2, then 3.

#### Route for Proposition 2.33 (worked out 2026-11-28)

Work in `C(K)` after Kakutani (`thesis_theorem_2_14`, done), with the Riesz–Markov measures
(`RealRMK`) of the positive functionals.

1. **Finite block lemma (lattice, elementary).** Pairwise disjoint positive `h_1..h_N` and `w ≥ 0`
   give disjoint `v_i ∈ [0, w]` with `h_i(v_i) ≥ h_i(w) - η`. Take `x_ij` from `FDisjoint` and
   `y_j = inf_{i≠j} x_ij`, then disjointify by `v_j = (y_j - Σ_{k≠j} y_k)⁺`.
2. **Infinite extraction in `C(K)`.**
   - Fix blocks `P_j` of mutually disjoint functionals with `|P_j| → ∞`. Let `ρ_j` be the block
     averages and `ρ` their ultralimit, a probability measure via Riesz–Markov.
   - For closed `Z`, `limsup_U ρ_j(Z) ≤ ρ(Z)`, by outer regularity and Urysohn.
   - Step `m`: the excluded closed set `Z_m` has `ρ(Z_m) ≤ 1/8`. So for U-many `j`, half of
     `P_j` has mass `≥ 1/2` in `K \ Z_m`. Take a Urysohn function `w`, zero on `Z_m`, carrying
     that mass on a compact set.
   - Apply the finite block lemma below `w`. Among the pieces, the closed sets
     `D_i = {v_i ≥ 1/4}` are disjoint, so some `i` has `ρ(D_i) ≤ 1/N`. Select `i` and
     `h = (v_i - 1/4)⁺`, and set `Z_{m+1} = Z_m ∪ D_i`.
   - The selected `h`'s are disjoint, and each is charged at least `1/8` by its owner functional.
3. Transfer back to `E` by `S⁻¹` and the inclusion `E_u → E`.

### Stage 13 – the thesis's own proof route (requested 2026-11-28)

Formalize the background statements and make the formal proofs use them as the thesis does,
keeping the current proofs as alternatives (`*_via_*` names for the thesis route).

1. Lemma 2.4 (Mazur) → Proposition 2.22. Done.
2. Chapter 1: Lemmas 1.8–1.10, 1.14, Alaoglu 1.16 / Corollary 1.17 (Mathlib), Goldstine 1.22,
   Theorem 1.23, Eberlein–Šmulian 1.15, Lemma 1.20, Gantmacher 1.19; then Theorem 1.27 along the
   thesis and Lemma 1.30 from it. Done (2026-11-28), also Lemma 1.28 / Corollary 1.29 via 1.27.
   Remaining in chapter 1: Lemma 1.25 in its compact-set form, Theorem 1.31 (item 4).
3. Chapter 2, measures:
   - Definition 2.16, Lemma 2.17 (`ca(Σ)` is an L-space).
   - Theorem 2.19, signed (`rca(K) ≅ C(K)'`), Corollary 2.20, Lemma 2.23.
   - Theorem 2.13 (done, functional form), dual Banach lattice `LDual` (done), dual of `E_u` is an
     L-space (done); Dunford–Pettis 2.26 and Corollary 2.29; Grothendieck's criterion 2.24.
   - Then Proposition 2.33 along the thesis (keeping the extraction proof).
   - Done 2026-11-29: `LDual` (dual Banach lattice), band projections in L-spaces, gliding hump,
     Dunford–Pettis 2.26 (rel. weakly compact ⇒ almost order bounded), Corollary 2.29.
   - Route for Grothendieck's criterion 2.24 on `C(K)'` (worked out 2026-11-29):
     a. Hilbert spaces are reflexive (Riesz); bounded sequences have weakly convergent subsequences.
     b. `i : C(K) → L²(μ)` is weakly compact, and `[-μ, μ] ⊆ i'(r · ball)` (Cauchy–Schwarz and
        Hahn–Banach on the range of `i`), so order intervals of `C(K)'` are weakly compact
        (Gantmacher).
     c. Grothendieck's lemma: a set within `ε` of a weakly compact set for every `ε` is
        relatively weakly compact (weak* closure in the bidual, closed range of `j`).
     d. Dunford–Pettis converse on `C(K)'`: almost order bounded ⇒ relatively weakly compact.
     e. Not almost order bounded ⇒ disjoint test functions: the disjointification of the DP proof
        gives disjoint `d_i ≤ b_i⁺`; the extraction lemma gives disjoint `h_m`; `FDisjoint(d, b⁻)`
        cuts `h_m` down so that `b⁻` is small on it.
     f. (iii) ⇒ (i) of 2.24 from d, e; (i) ⇒ (iii) from 2.26.
     g. Proposition 2.33 via Corollary 2.29, 2.24, Lemmas 2.5, 2.6.
     All done 2026-11-29 (`Lattice/CKDualCompact`, `Lattice/GrothendieckCriterion`,
     `Lattice/Prop233Thesis`); Theorem 5.5 now uses `thesis_prop_2_33_via_criterion` and
     Theorem 6.8 uses `thesis_lemma_1_30_via_gantmacher`.
     Remaining in item 3: ca(Σ) as an L-space (2.17), signed RMK (2.19), Corollary 2.20,
     Lemma 2.23, the open-set form (ii) of 2.24, and the converse direction of 2.26 in general
     L-spaces (done for `C(K)'`).
4. Theorem 2.15 (Kakutani–Bohnenblust–Nakano), Theorem 1.31 (Grothendieck: `C(K)`, `K` Stonean).
5. Chapter 3: Lemmas 3.2, 3.5, 3.9, 3.14, 3.20, 3.22, 3.23, Proposition 3.24, Theorem 3.25,
   Lemma 3.26.
   Done 2026-11-29: 3.5, 3.6, 3.9, 3.12, 3.14, 3.19, 3.20 (with `L^{p,∞} = M_{t^{1-1/p}}`), 3.22,
   3.23 (`Rearrangement/WeakLp`, `Space/WeakLpDual`). Definition 3.1/Lemma 3.2/Lemma 3.4 (`Space/FunctionNorm`), Sierpiński and Proposition 3.24
   done 2026-11-29; chapter 3 complete. Theorem 3.25 and Lemma 3.26 done 2026-11-29 without 3.24 (truncation formula,
   concavity, σ-finite exhaustion).
6. Chapter 6: Lemmas 6.2, 6.5 (measure algebras), and Theorem 6.8 along the thesis.
   The current proof of 6.8 avoids measure algebras (standard Borel spaces, Royden's point
   isomorphism, averaging retract on `X × (0,1]`). The thesis route needs Definition 6.1, Lemma
   6.2 (moderate), Theorem 6.4 (Carathéodory–Halmos–von Neumann, deep), Lemma 6.5 (moderate),
   Lemma 6.6 (conditional expectation; the product case is `Space/Product`).

### Stage 14 – last imported theorem (2026-11-29)

Theorem 2.21 (Kühn) proved (`Lattice/EquiL1`, `Lattice/KuehnLemmas`, `Lattice/Kuehn`), and
Theorem 2.34 is used unconditionally (`Lattice/LotzComplete`). Theorems 4.3, 5.5, 6.8 and
Corollary 6.9 no longer take any hypothesis beyond the thesis's. Remaining background items:
Definition 2.16 / Lemma 2.17 (`ca(Σ)` is an L-space), Theorem 2.15 (Kakutani–Bohnenblust–Nakano),
Lemmas 6.5, 6.6 and Theorem 6.4 in measure-algebra form.

Done later on 2026-11-29: Definition 2.16 / Lemma 2.17 (`Lattice/CaSpace`, `Lattice/CaComplete`),
Definition 2.18 / Theorem 2.19 in isometry form (`Lattice/RcaSpace`), Theorem 2.15 and
Corollary 2.20 (`Lattice/KBN`), Theorem 6.4 and Lemma 6.5 for measure algebras
(`Measure/MeasureAlgebra`, `Measure/Lemma65`), Lemma 6.6 in general (`Space/Lemma66`),
Proposition 6.7 step 1 (`Space/Prop67Step1`), Lemma 3.30 necessity and its finite-`γ` failure
(`Gauge/Lemma330`), the converse of Theorem 2.26 (`Lattice/DunfordPettisConverse`) and Lemma 5.4
(`Space/Lemma54`). Every numbered statement of the thesis now has a Lean counterpart without
`sorry`, axioms or imported hypotheses (see STATUS.md for the few stated in a different but
equivalent form).
