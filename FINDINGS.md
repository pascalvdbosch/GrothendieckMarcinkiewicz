# Findings

Places where the thesis or the notes needed a correction or an extra hypothesis during formalization.

Lemmas 3.29, 3.30 (sufficiency), 3.32 and 1.25–1.29 went through as written.

## atomic-packing.md, equivalence of (1) and (2)

- The equivalence holds for every nonnegative nondecreasing `Φ` on `(0, ∞)`; concavity is not used. The note can say so.
- Condition (2) must be read for nonempty collections: for the empty collection the total trace is `0` and `Φ(0)` is not part of the data. Harmless, but the formal statement includes `k ≥ 1`.
- The step "apply the estimate to the `k` sets with largest values" needs ties handled; the formal proof ranks the sets strictly (value, then index), so the `r`-th ranked set has exactly `r` sets of at least its value at or above it.

## Chapter 2

- Lemma 2.5 holds without reducing to positive functionals: absorbing signs into the sequence gives `∑ |φ(uₙ)| ≤ ‖φ‖ ‖v‖` directly.
- Theorem 2.34 does not need Lemma 2.31 or `ℓ¹`-basic sequences. A functional `Ψ` on the dual with `Ψ(gₙ) ≥ ε` along a subsequence suffices for the norming vectors of Lemma 2.32, which can be proved by finite-dimensional Hahn–Banach separation instead of Goldstine's theorem.
- In Theorem 2.34 it is enough that the adjoints of the operators in `G` preserve disjointness of positive functionals.
- The thesis takes order continuity of the dual norm for sequences ("for Dedekind complete Banach lattices it suffices to check this for sequences"). The formal definition `DualOrderContinuous` follows this; the imported form of Kühn's theorem is stated with it.

## Chapter 3

- Lemma 3.17 (subadditivity of `∫₀ᵗ f*`), cited in the thesis from Bennett–Sharpley, follows on every s-finite measure space (atoms allowed) from the truncation formula `∫₀ᵗ f* = inf_λ (∫ (|f| - λ)⁺ dμ + tλ)`, with infimum attained at `λ = f*(t)`. This also covers the non-σ-finite-free setting of Chapter 6 without the non-atomic reduction.
- The trivial kernel of the Marcinkiewicz norm does not need any property of `ψ` beyond finiteness.
