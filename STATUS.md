# Status

Lean 4.36.0, Mathlib v4.36.0. Build: `lake build` in this folder. No `sorry`, no `axiom` so far.

## Proved

| Source | Lean | File |
|---|---|---|
| §3.2 concave positive gauges are nondecreasing | `GM.IsGauge.monotoneOn` | Gauge/Basic |
| Lemma 3.29 (both parts; also literal `inf = 1` form) | `IsGauge.one_le_dil`, `thesis_lemma_3_29`, `thesis_lemma_3_29'` | Gauge/Basic |
| Condition (20) as `inf_t M_ψ(s,t) > 1` | `IsGauge.lowerGap_iff_iInf` | Gauge/Basic |
| Lemma 3.30, sufficiency: `∫₀ᵗ ψ(u)/u du ≤ (s-1)α/(α-1) ψ(t)` | `IsGauge.thesis_lemma_3_30` | Gauge/Basic |
| Lemma 3.32 (γ = ∞) | `IsGauge.thesis_lemma_3_32` | Gauge/Doubling |
| (20) ⇔ lower power estimate (used throughout the notes) | `IsGauge.lowerGap_iff_lowerPower` | Gauge/Doubling |
| `atomic-packing.md`: packing condition (1) ⇔ power condition (2) | `GM.AtomicPacking.packing_iff_powerPacking` | Gauge/Packing |
| Definition 1.24, Lemma 1.25 | `GM.IsGrothendieck`, `isGrothendieck_iff_convergent` | Banach/Grothendieck |
| Reflexive ⇒ Grothendieck | `IsReflexive.isGrothendieck` | Banach/Grothendieck |
| Lemma 1.26 | `IsGrothendieck.weaklySeqComplete_dual` | Banach/Grothendieck |
| Lemma 1.28 (direct proof via Hahn–Banach, without Theorem 1.27) | `IsGrothendieck.of_surjective` | Banach/Grothendieck |
| Corollary 1.29, isomorphism invariance, finite products | `of_retract`, `quotient`, `of_equiv`, `prod` | Banach/Grothendieck |
| Lemma 2.5 (disjoint order bounded ⇒ weakly null; no positivity of the functional needed) | `GM.thesis_lemma_2_5` | Lattice/Basic |
| Lemma 2.6 (sliding hump) | `GM.thesis_lemma_2_6` | Lattice/Basic |

## Imported (assumed, with reference)

None yet.

## Deviations from the thesis

- Gauges are taken on `(0, ∞)`. A gauge on `(0, γ)` with `γ < ∞` is extended constantly after `γ`; the finite-`γ` statements (Lemma 3.30 necessity, Lemma 5.4) will be stated for such extensions.
- Lemma 1.28 is proved without Theorem 1.27, so it does not depend on Eberlein–Šmulian or Gantmacher.
