# The Grothendieck property of weak Lᵖ and Marcinkiewicz spaces

This Lean 4 library formalizes Pascal van den Bosch’s 2019 TU Delft master’s thesis, [*The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*](https://resolver.tudelft.nl/uuid:fbb37593-56dd-46ce-af07-92689af74d77). It develops the theory of decreasing rearrangements and the Banach lattice results used to characterize the Grothendieck property on Lebesgue intervals and prove sufficient conditions on σ-finite measure spaces.

## Build

Install [Lean via Elan](https://lean-lang.org/install/), then run these commands from the repository root. The project pins Lean and Mathlib to v4.36.0.

```sh
lake exe cache get
lake build
```

## Main results

| Thesis result | Lean declarations | Source |
| --- | --- | --- |
| Theorem 4.3, the weak Lᵖ case on a Lebesgue interval | `GM.thesis_theorem_4_3` | [Corollaries.lean](GrothendieckMarcinkiewicz/Space/Corollaries.lean) |
| Theorem 5.5, characterization for Marcinkiewicz spaces on Lebesgue intervals | `GM.thesis_theorem_5_5_i`, `GM.thesis_theorem_5_5_ii` | [Corollaries.lean](GrothendieckMarcinkiewicz/Space/Corollaries.lean) |
| Theorem 6.8 and Corollary 6.9, sufficient conditions on σ-finite measure spaces | `GM.thesis_theorem_6_8`, `GM.thesis_corollary_6_9` | [Theorem68.lean](GrothendieckMarcinkiewicz/Space/Theorem68.lean) |

See [STATUS.md](STATUS.md) for a fuller index of thesis results and their Lean declarations. The [MarcinkiewiczSpaces roadmap](https://github.com/TauCetiProject/TauCetiRoadmap/pull/3474) describes related work planned for Tau Ceti.

## License

The code in this repository is licensed under the [Apache License 2.0](LICENSE).
