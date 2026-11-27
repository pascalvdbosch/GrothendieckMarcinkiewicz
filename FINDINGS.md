# Findings

Places where the thesis or the notes needed a correction or an extra hypothesis during formalization.

Lemmas 3.29, 3.30 (sufficiency), 3.32 and 1.25–1.29 went through as written.

## atomic-packing.md, equivalence of (1) and (2)

- The equivalence holds for every nonnegative nondecreasing `Φ` on `(0, ∞)`; concavity is not used. The note can say so.
- Condition (2) must be read for nonempty collections: for the empty collection the total trace is `0` and `Φ(0)` is not part of the data. Harmless, but the formal statement includes `k ≥ 1`.
- The step "apply the estimate to the `k` sets with largest values" needs ties handled; the formal proof ranks the sets strictly (value, then index), so the `r`-th ranked set has exactly `r` sets of at least its value at or above it.
