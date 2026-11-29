# Status

Lean 4.36.0, Mathlib v4.36.0. Build: `lake build` in this folder. No `sorry` and no `axiom`, and (since 2026-11-29) no imported hypotheses: every result about the thesis's spaces (Theorems 4.3, 5.5, 6.8, Corollary 6.9) is unconditional.

## Proved

| Source | Lean | File |
|---|---|---|
| **Definitions 1.2–1.5, 1.7, 1.11–1.13, 1.21, 2.1–2.3, 2.28, 3.15, 4.1**: correspondence with Mathlib and earlier files; Definition 1.3 (the dual is complete), Definition 1.4 (the evaluation map is an isometry), Definition 2.2 (Riesz–Kantorovich formula for `f ⊔ g`) | `GM.thesis_def_1_3_dual_complete`, `thesis_def_1_4`, `thesis_def_2_2_sup` | Basics/Definitions |
| §3.2 concave positive gauges are nondecreasing | `GM.IsGauge.monotoneOn` | Gauge/Basic |
| Lemma 3.29 (both parts; also literal `inf = 1` form) | `IsGauge.one_le_dil`, `thesis_lemma_3_29`, `thesis_lemma_3_29'` | Gauge/Basic |
| Condition (20) as `inf_t M_ψ(s,t) > 1` | `IsGauge.lowerGap_iff_iInf` | Gauge/Basic |
| Lemma 3.30, sufficiency: `∫₀ᵗ ψ(u)/u du ≤ (s-1)α/(α-1) ψ(t)` | `IsGauge.thesis_lemma_3_30` | Gauge/Basic |
| Lemma 3.32 (γ = ∞) | `IsGauge.thesis_lemma_3_32` | Gauge/Doubling |
| (20) ⇔ lower power estimate (used throughout the notes) | `IsGauge.lowerGap_iff_lowerPower` | Gauge/Doubling |
| `atomic-packing.md`: packing condition (1) ⇔ power condition (2) | `GM.AtomicPacking.packing_iff_powerPacking` | Gauge/Packing |
| `atomic-packing.md`: greedy grouping; clipping estimate (3) `d_s ≤ 3A^q (Φ(d)/Φ(s))^q s` | `AtomicPacking.exists_grouping`, `AtomicPacking.clip_le` | Gauge/Clipping |
| `atomic-packing.md`: shell summation (8) | `GM.shell_sum` | Gauge/Shell |
| `atomic-packing.md`: dyadic slope-drop representation (6) `F(t) = c∞ t + Σ bₖ min(t, 2ᵏ)` with `ψ/2 ≤ F ≤ ψ`; packing bound `Σ_{ψ(2ᵏ) ≤ r} bₖ 2ᵏ ≤ r`; estimate (8) for the drops | `GM.rep`, `half_le_poly`, `poly_le`, `sum_drop_le`, `dyadic_shell` | Gauge/Dyadic |
| `tolerance-scales.md`, pointwise criterion: (S) `ψ(s) ≤ K ψ(g(s))` and a lower power estimate give `Σₖ bₖ min(t, g(2⁻ᵏ)) ≤ (2 + 3K + 2K/(cα)) Φ(t)`, inequality (4) (Abel summation, Riemann sums of `ψ`) | `GM.tolerance_sum`, `tolerance_sum_range`, `integral_psi_le`, `abel_le` | Gauge/Tolerance |
| `tolerance-scales.md`, tolerance scales `m_C`, `ρ_C`, `g_C` (positivity, admissibility of `m_C`, monotonicity, `s ≤ g_C(s) ≤ 1`); power-comparable corollary: `ψ(u²) ≤ c₂ψ(u)` gives (S) for `g_C` with `K = c₂C`, hence (4) for `g_C` | `GM.mC_mem`, `rho_le`, `gC_mono`, `le_gC`, `toleranceS_of_sq`, `tolerance_sum_gC` | Gauge/ToleranceScale |
| `tolerance-scales.md`, power-comparable corollary completed: `ψ(u²) ≤ c₂ψ(u)` gives a lower power estimate for every `α < 1`, so (4) holds for `g_C` with no further hypothesis | `GM.lowerPower_of_sq`, `tolerance_sum_of_sq` | Gauge/RegularIncrements |
| `tolerance-scales.md`, regular increments (G): iteration of the upper half; lower power estimate for every `α < 1` when `w → ∞` (property 3); ratio bound (5); (S) for `g_C`; polygon bound `Σ bₖ min(t, 2⁻ᵏ) ≤ 3Φ(t)`; **(4) for `g_C` under (G), every `C ≥ 1`** (bounded and unbounded `w`) | `GM.iterate_upper`, `lowerPower_of_upper`, `rho_le_of_lower`, `toleranceS_of_G`, `polygon_sum_range_le`, `tolerance_sum_of_G` | Gauge/RegularIncrements |
| `noncommuting-density-changes.md`, threshold construction: Rudin–Shapiro polynomials (`±1` coefficients, `|P|² + |Q|² = 2^{n+1}` on the circle, `|P_n| ≤ √(2^{n+1})`), and the Wiener–`H^∞` gap | `GM.rs_norm_sq`, `rsP_norm_le`, `rs_coeff`, `rsP_coeff_abs_sum`, `wiener_gap` | Matrix/RudinShapiro |
| `atomic-classification.md`, commutative case: bounded-multiplicity estimate (multiplicity one, `‖Σ ψ(aᵢ)/aᵢ 1_{Aᵢ}‖ ≤ 3`, via the truncation formula); **orthogonal projection obstruction**: a geometric array of disjoint sets makes `M_ψ(μ)` fail the Grothendieck property | `GM.sum_le_of_sep`, `marcNorm_sepSum_le`, `not_isGrothendieck_of_array` | Space/Obstruction |
| Fixed tensor transition tests: binary and ternary central ratios, their divergence, the vanishing rounded-copy fraction, the two-sided bound for the effective transition, and at least two balanced word permutations per block | `GM.binaryTensorTransition_ratio`, `GM.tensorTransition_ratio`, `GM.binaryTensorTransition_ratio_tendsto`, `GM.tensorTransition_ratio_tendsto`, `GM.tensorTransition_ceiling_fraction`, `GM.tensorTransition_rounding`, `GM.tensorBalanced_block_count` | Matrix/TensorTransition |
| **Lemma 1.6** (weak topology: initial topology, neighbourhood basis of `0`, vector space topology, Hausdorff, convergence against functionals), **Lemma 1.9** | `GM.thesis_lemma_1_6_i`, `thesis_lemma_1_6_ii`, `thesis_lemma_1_6_v`, `thesis_lemma_1_9` | Banach/WeakBasics |
| **Lemmas 1.8, 1.10, 1.14** (weak* coarser than weak on the dual), **Theorem 1.16 (Alaoglu)**, **Corollary 1.17**, **Theorem 1.22 (Goldstine)** (from Helly's approximation) | `GM.thesis_lemma_1_8`, `thesis_lemma_1_10`, `thesis_lemma_1_14_weakStar_le_weak`, `thesis_theorem_1_16`, `thesis_corollary_1_17`, `thesis_theorem_1_22`, `goldstine_approx` | Banach/WeakTopology |
| **Theorem 1.23** (reflexive ⇔ unit ball weakly compact ⇔ weak = weak* on the dual), with the thesis's proof (evaluation map is a weak–weak* embedding; Alaoglu; Goldstine; reflexive dual ⇒ reflexive) | `GM.thesis_theorem_1_23`, `isReflexive_of_dual`, `isInducing_evalWeak` | Banach/Reflexive |
| **Theorem 1.15 (Eberlein–Šmulian)**: relatively weakly compact ⇔ relatively weakly sequentially compact; Šmulian via separable closed span and Mazur, Eberlein via Whitley's construction (finite norming sets, Banach–Steinhaus, Alaoglu) | `GM.thesis_theorem_1_15`, `isRelWeaklySeqCompact_of_isRelWeaklyCompact`, `isRelWeaklyCompact_of_isRelWeaklySeqCompact`, `exists_norming_finset` | Banach/EberleinSmulian |
| **Definition 1.18, Lemma 1.20** (weak*-to-weak* continuous ⇔ adjoint; weak* continuous functionals on `F'` are evaluations), **Theorem 1.19 (Gantmacher)**: `T` weakly compact ⇔ `T'` weakly compact ⇔ `T'` weak*-to-weak continuous; weakly compact operators agree with the sequential notion | `GM.adj`, `thesis_lemma_1_20`, `exists_eq_eval_of_continuous`, `thesis_theorem_1_19`, `isWeaklyCompactOperator_iff` | Banach/Gantmacher |
| **Theorem 1.27 (i) ⇔ (ii) ⇔ (iii), thesis proof** (Gantmacher, Lemma 1.20, Corollary 1.17, Eberlein–Šmulian, Lemma 1.10); `c₀` separable | `GM.thesis_theorem_1_27_via_gantmacher`, `c0_separableSpace` | Banach/Theorem127Thesis |
| **Lemma 1.28, Corollary 1.29, Lemma 1.30, thesis proofs** (through Theorem 1.27 and the open mapping theorem) | `IsGrothendieck.of_surjective_via_theorem_1_27`, `of_retract_via_theorem_1_27`, `quotient_via_theorem_1_27`, `thesis_lemma_1_30_via_gantmacher` | Banach/Ch1Thesis |
| **Lemma 1.25, set form** (weak* sequentially relatively compact ⇒ weakly relatively compact, via Eberlein–Šmulian and Lemma 1.10) | `GM.thesis_lemma_1_25_sets`, `tendsto_weak_of_isRelWeaklyCompact` | Banach/Ch1Thesis |
| Definition 1.24, Lemma 1.25 | `GM.IsGrothendieck`, `isGrothendieck_iff_convergent` | Banach/Grothendieck |
| Reflexive ⇒ Grothendieck | `IsReflexive.isGrothendieck` | Banach/Grothendieck |
| Lemma 1.26 | `IsGrothendieck.weaklySeqComplete_dual` | Banach/Grothendieck |
| Lemma 1.28 (direct proof via Hahn–Banach, without Theorem 1.27) | `IsGrothendieck.of_surjective` | Banach/Grothendieck |
| Corollary 1.29, isomorphism invariance, finite products | `of_retract`, `quotient`, `of_equiv`, `prod` | Banach/Grothendieck |
| Lemma 2.5 (disjoint order bounded ⇒ weakly null; no positivity of the functional needed) | `GM.thesis_lemma_2_5` | Lattice/Basic |
| Lemma 2.6 (sliding hump) | `GM.thesis_lemma_2_6` | Lattice/Basic |
| Norm monotone on positive functionals; `|f x| ≤ f |x|` | `IsPosFun.norm_mono`, `IsPosFun.le_abs` | Lattice/Dual |
| Proposition 2.22 (with Lemma 2.4 in the dual, by Hahn–Banach separation) | `GM.thesis_prop_2_22` | Lattice/Dual |
| **Lemma 2.4** (Dini, via Mazur's theorem as in the thesis; cone version for the dual) and **Proposition 2.22 by the thesis's proof** (Lemma 2.4 in the dual); used downstream | `GM.thesis_lemma_2_4`, `dini_cone`, `thesis_prop_2_22_via_lemma_2_4` | Lattice/Dini |
| Lemma 2.32, in the form used for Theorem 2.34 (finite-dimensional separation instead of Goldstine) | `GM.exists_norming` | Lattice/Dual |
| Definitions 3.7, 3.10; Lemmas 3.8, 3.11, 3.12 (equimeasurability), 3.13 | `distrib`, `rearr`, `distrib_anti`, `distrib_eq_iSup`, `rearr_anti`, `distrib_rearr`, `thesis_lemma_3_13` | Rearrangement/Basic |
| Basic duality `f*(t) ≤ s ↔ d_f(s) ≤ t`; layer cake for `ℝ≥0∞`-valued functions; `∫f* = ∫f` | `rearr_le_iff`, `lintegral_eq_lintegral_distrib`, `lintegral_rearr` | Rearrangement/Basic |
| Truncation formula `∫₀ᵗ f* = inf_λ (∫(f-λ)⁺ + tλ)` on any s-finite measure space | `lintegral_Ioc_rearr_eq_iInf` | Rearrangement/Truncation |
| Lemma 3.16 (`f* ≤ f**`), Lemma 3.17 (subadditivity of `∫₀ᵗ f*` and of `f**`) | `rearr_le_maxFun`, `thesis_lemma_3_17`, `maxFun_add_le` | Rearrangement/Truncation |
| **Theorem 3.5 (Chebyshev), Definition 3.6, Lemmas 3.9, 3.12, 3.14** (weak `Lᵖ` quasi-norm: inf form = `sup y d_f(y)^{1/p}` = `sup t^{1/p} f*(t)`; quasi-triangle with `2^{1/p}`), **Definition 3.19, Lemma 3.20** (`‖·‖' ≤ ‖·‖ ≤ p'‖·‖'`; `L^{p,∞} = M_ψ` for `ψ(t) = t^{1-1/p}`), **Lemma 3.23** ; Hardy–Littlewood inequality, **Theorem 3.25** (`‖f‖_{p,∞} = sup μ(A)^{-1/p'} ∫_A f`, σ-finite; the inequality `≤` by the truncation formula and concavity instead of Proposition 3.24 and the product with `[0,1]`) | `GM.thesis_theorem_3_5`, `weakLpQ`, `thesis_lemma_3_9`, `thesis_lemma_3_12`, `thesis_lemma_3_14`, `weakLpN`, `thesis_lemma_3_20`, `weakLpN_eq_marcNorm`, `thesis_lemma_3_23`, `setLIntegral_le_lintegral_rearr_of_le`, `thesis_theorem_3_25_le`, `thesis_theorem_3_25`; **Lemma 3.26** (any s-finite measure, from the truncation formula) `thesis_lemma_3_26` | Rearrangement/WeakLp |
| Sierpiński's theorem (non-atomic measures take all intermediate values); **Proposition 3.24** (`∫₀ᵗ f* = sup {∫_A f : μ(A) = t}` for σ-finite non-atomic `μ`) | `GM.IsNonAtomic`, `exists_subset_measure_eq`, `thesis_prop_3_24` | Measure/Sierpinski, Rearrangement/Prop324 |
| **Lemma 3.22** (dual of `L^{p,∞}` has order continuous norm; from Theorem 5.1) | `GM.thesis_lemma_3_22` | Space/WeakLpDual |
| Definition 3.28: Marcinkiewicz norm is a function norm (3.1) with the Fatou property (3.3); Lemma 3.18 | `marcNorm_add_le`, `marcNorm_const_mul`, `marcNorm_mono_ae`, `marcNorm_eq_zero_iff`, `rearr_iSup`, `marcNorm_iSup` | Rearrangement/Marcinkiewicz |
| Lemma 3.31 (both directions; explicit constant) | `weakNorm_le_marcNorm`, `marcNorm_le_weakNorm` | Rearrangement/Marcinkiewicz |
| Definition 3.28 / Lemma 3.2: `M_ψ(μ)` as a real normed lattice with solid norm (`MSp μ ψ`) | `GM.MSp`, instances | Space/Basic |
| **Definitions 3.1, 3.3, Lemmas 3.2, 3.4** in general: function norms, `M_ρ(μ)` is a normed lattice with solid norm and its elements are finite a.e.; the Fatou property gives completeness; the Marcinkiewicz norm is an instance | `GM.IsFunctionNorm`, `HasFatou`, `IsFunctionNorm.ae_lt_top_of_lt_top`, `FSp`, `FSp.completeSpace`, `isFunctionNorm_marcNorm`, `hasFatou_marcNorm` | Space/FunctionNorm |
| Lemma 3.4 for `M_ψ(μ)`: completeness via the Fatou property | `GM.MSp.instCompleteSpace` | Space/Complete |
| Countable interpolation property of `M_ψ(μ)` | `GM.MSp.countableInterpolation` | Space/Interpolation |
| Supergradients of gauges; Legendre bound `∫(u-λ)⁺ ≤ ψ(a) - λa` | `IsGauge.exists_supergradient`, `lintegral_tsub_le_legendre` | Space/Disjoint |
| Lemma 3.27 / estimate of Theorem 5.1 on any s-finite measure space: `∫₀ᵗ(u+v)* ≤ 2ψ(t/2)` for disjoint `u, v` | `lintegral_rearr_add_le_of_disjoint`, `MSp.norm_add_le_of_disjoint` | Space/Disjoint |
| Lemma 2.8 (conclusion: bounded disjoint sequences weakly null) | `GM.thesis_lemma_2_8` | Lattice/QuasiConvex |
| **Theorem 5.1, for every s-finite measure** (dual order continuity under (20); uses Theorem 2.7) | `MSp.disjointWeaklyNull`, `MSp.dualOrderContinuous` | Space/DualOC |
| **Definition 6.3** (measure algebras `Σ/μ` as the separation quotient of `MeasuredSets μ`; Boolean isomorphisms), **Theorem 6.4** in the thesis's form: a σ-finite non-atomic separable measure algebra is isomorphic to that of `(0, μ(X))` (pullback along the indicator map of a measure-dense family into `ℕ → ℝ`, then `isoTheoremStd`) | `GM.MAlg`, `BoolIso`, `BoolIso.ofPullback`, `ae_eq_preimage_of_dense`, `thesis_theorem_6_4` | Measure/MeasureAlgebra |
| **Lemma 6.5**: a Boolean isomorphism induces a linear order isomorphism `T : M₀(μ) ≃ M₀(ν)` with `φ[{f > a}] = [{T f > a}]` (Equation (24)), preserving distribution functions and rearrangements (Boolean isomorphisms preserve countable unions; functions are rebuilt from rational level sets; linearity from level-set identities) | `GM.thesis_lemma_6_5`, `transport`, `BoolIso.map_iUnion`, `exists_of_levels` | Measure/Lemma65 |
| **Definition 6.1, Lemma 6.2** (countably generated σ-finite measure spaces are separable for the Fréchet–Nikodym distance; Mathlib's `IsSeparable`) | `GM.thesis_lemma_6_2` | Measure/Separable |
| Measure-preserving isomorphisms mod null sets; countable gluing | `GM.AEIso`, `AEIso.exists_glue` | Measure/AEIso |
| **Lemma 4.2, repaired** (one-sided, all `γ ∈ (0,∞]`, bands of infinite measure handled) | `GM.thesis_lemma_4_2` | Measure/Lemma42 |
| Composition operators `T_Φ`: positive isometries with positive inverse; adjoints preserve disjointness | `MSp.compL`, `fDisjoint_comp_of_inverse` | Space/Composition, Lattice/Lotz |
| `ψ(t)/t` nonincreasing; `u₀ = ψ(t)/t ∈ M_ψ` under (20); `|u|* ≤ u₀` on the unit ball | `IsGauge.div_anti`, `u0`, `rearr_le_U0_of_norm_le_one` | Space/Theorem55 |
| Conditions 1 and 2 of Theorem 2.34 for `M_ψ(0,γ)` | `cond1`, `cond2` | Space/Theorem55 |
| **Theorem 5.5, sufficiency, every `γ ∈ (0,∞]`** (under (20)) | `GM.thesis_theorem_5_5_sufficiency` | Space/Theorem55 |
| **Theorem 5.5 (ii)**, sufficiency (`γ = ∞`, endpoint conditions (21)) | `GM.thesis_theorem_5_5_ii` | Space/Corollaries |
| **Theorem 5.5 (i)**, sufficiency (`γ < ∞`, condition (23) at `0` only; via the gauge `ψ(t)+t` and equivalent norms) | `GM.thesis_theorem_5_5_i`, `MSp.equivOfComparable` | Space/Corollaries |
| **Theorem 4.3** (weak `Lᵖ(0,γ)`, `1<p<∞`, every `γ ∈ (0,∞]`) | `GM.thesis_theorem_4_3` | Space/Corollaries |
| Hardy–Littlewood `∫_S |f| ≤ ∫₀^{μ(S)} f*`; integral functionals on `M_ψ` | `setLIntegral_le_lintegral_rearr`, `MSp.setIntegralL` | Space/Necessity |
| **Lemma 5.2** (both endpoints; explicit functionals instead of `ℓ¹`) | `thesis_lemma_5_2_zero`, `thesis_lemma_5_2_top` | Space/Necessity |
| Disjoint equimeasurable copies in `M_ψ(0,∞)` | `exists_copy`, `piece` | Space/Prop53 |
| Profile on `(0,∞)`; superadditivity `∑ ∫₀^τ hₙ* ≤ ∫₀^{Nτ} (∑hₙ)*` for disjoint `hₙ` | `profZ`, `sum_lintegral_rearr_le` | Space/Prop53Free |
| **Proposition 5.3**, without symmetric functionals | `GM.thesis_prop_5_3` | Space/Prop53Free |
| **Theorem 5.5 (ii)**: `M_ψ(0,∞)` Grothendieck ⇔ (21) | `GM.thesis_theorem_5_5_ii_iff` | Space/Prop53Free |
| Composition with measure-preserving maps between spaces | `MSp.compMPL` | Space/CompMP |
| Proposition 6.7 step 2 / Lemma 6.6: `M_ψ(μ)` is a retract of `M_ψ(μ ⊗ λ|(0,1])` (averaging is contractive by the truncation formula) | `MSp.avgL`, `MSp.isGrothendieck_of_prodI` | Space/Product |
| **Theorem 6.8** (both cases) and **Corollary 6.9**, for σ-finite measures on standard Borel spaces | `thesis_theorem_6_8`, `thesis_theorem_6_8_finite`, `thesis_corollary_6_9` | Space/Theorem68 |
| **Theorem 1.27 (i) ⇔ (iii)**: Grothendieck ⇔ every operator into `c₀` weakly (sequentially) compact; elementary proof (Helly-type approximation in `E''`, ultrafilter limits, gliding hump in `c₀`); replaces the former import | `GM.thesis_theorem_1_27` | Banach/Theorem127 |
| **Lemma 1.30** (from Theorem 1.27) | `GM.thesis_lemma_1_30` | Banach/Lemma130 |
| `ℓ¹` is not Grothendieck (tail functionals, ultrafilter limit of unit vectors); a space with `ℓ¹` as a retract is not Grothendieck | `GM.not_isGrothendieck_l1`, `not_isGrothendieck_of_l1`, `exists_ultralimit` | Banach/L1 |
| Proposition 6.7 step 3: reduction of an arbitrary σ-finite space to standard Borel pushforwards | `MSp.isGrothendieck_of_standard` | Space/Theorem68General |
| **Definition 3.21** (rearrangement invariant, fully symmetric function norms); **Equation (30)**: `E(μ)` with `‖f‖ = ρ₀(f*)` is a Banach function space with the Fatou property, and `∫₀ᵗ f* < ∞` on it | `GM.IsRearrInvariant`, `IsFullySymmetric`, `SymData`, `symNorm`, `isFunctionNorm_symNorm`, `ESp`, `lintegral_rearr_lt_top` | Space/Symmetric |
| **Proposition 6.7** for every fully symmetric `E(0, γ)` with the Fatou property (composition isometries; **Lemma 6.6** for `μ ⊗ λ`; Theorem 6.4 on standard Borel spaces; Lemma 1.30); `E(0, γ) = FSp ρ₀` | `GM.thesis_prop_6_7`, `ESp.isGrothendieck_of_prodI`, `ESp.isGrothendieck_of_standard`, `fnorm_symNorm_avg_le` | Space/Prop67 |
| **Lemma 6.6** in full generality: for a σ-finite sub-σ-algebra `Λ`, the conditional expectation (`∫_A E(f|Λ) = ∫_A f` on `Λ`-sets of finite measure) is a well-defined linear contraction on every fully symmetric `E(μ)` (pieces of the spanning sets of `μ|Λ`, conditional Jensen, truncation formula, full symmetry; uniqueness gives linearity) | `GM.thesis_lemma_6_6`, `exists_condExp_local`, `ESp.integrableOn` | Space/Lemma66 |
| **Proposition 6.7, step 1, by the thesis's route** (Theorem 6.4 and Lemma 6.5: `E(μ) ≅ E(0, γ)` for separable non-atomic σ-finite `μ`) | `GM.thesis_prop_6_7_step_1` | Space/Prop67Step1 |
| **Theorem 6.8 by the thesis's route** (Proposition 6.7 for the Marcinkiewicz norm, Theorem 5.5) | `GM.thesis_theorem_6_8_via_prop_6_7`, `isFullySymmetric_marcNorm` | Space/Theorem68Thesis |
| **Theorem 6.8** (both cases) and **Corollary 6.9**, every σ-finite measure space | `thesis_theorem_6_8_general`, `thesis_theorem_6_8_general_finite`, `thesis_corollary_6_9_general` | Space/Theorem68General |
| Dyadic profile of a gauge (decreasing stand-in for `ψ'` with `∫₀ᵗ ≤ 2ψ(t)`, `∫₀^τ ≥ ψ(τ)/2`) | `GM.prof`, `lintegral_prof_le`, `le_lintegral_prof` | Gauge/Profile |
| **Theorem 5.5 (i), necessity**, repaired and without symmetric functionals (translated profiles; convex combinations have norm `≥ 1/4`; Hahn–Banach separation) | `lowerGapAtZero_of_disjointWeaklyNull`, `thesis_theorem_5_5_i_necessity`, `thesis_theorem_5_5_i_iff` | Space/NecessityZero |
| **Royden's isomorphism theorem for subsets of `(0,∞)`** (distribution map, generalized inverse; replaces the former import) | `GM.isoTheorem_pos`, `isoTgt`, `AEIso.trans` | Measure/Royden |
| Isomorphism theorem on the line: an atomless measure on `(0,∞)`, finite on each `(-∞,x]`, is isomorphic to Lebesgue measure on `[0, ν(ℝ))` (cumulative function and its generalized inverse) | `GM.isoCum` | Measure/RoydenGeneral |
| **Thesis Theorem 6.4** (point-map form; Kechris 17.41): a nonempty standard Borel space with an atomless σ-finite measure is isomorphic to `(0, ρ(Z))`; replaces the former import `IsoTheoremStd` | `GM.isoTheoremStd` | Measure/IsoStd |
| **Theorem 2.7 (i) ⇔ (ii)**: dual order continuity ⇔ bounded disjoint sequences weakly null (restriction of functionals to ideals; disjointification); replaces the former import | `GM.thesis_theorem_2_7`, `idealFun`, `exists_pos_sub` | Lattice/Theorem27 |
| Scalar compatibility of the order (`c ≥ 0`, `x ≥ 0` ⇒ `c x ≥ 0`), derived from the closed cone | `GM.smul_nonneg_of_nonneg` | Lattice/Theorem27 |
| Definitions 2.9, 2.10 (M-/L-spaces); `|x + y| = |x| + |y|` for disjoint `x, y`; `|c x| = |c| |x|` | `GM.IsMSpace`, `IsLSpace`, `abs_add_of_disjoint`, `abs_smul'`, `abs_sum_smul_of_disjoint` | Lattice/LSpace |
| §2.1: **the dual of a Banach lattice is a Banach lattice** (type synonym `LDual E`; Riesz–Kantorovich `f ⊔ g = g + (f - g)⁺`, `f⁺(x) = sup_{0≤y≤x} f(y)`; solid norm, `‖|f|‖ = ‖f‖`); `FDisjoint` is lattice disjointness in `LDual` | `GM.LDual`, `LDual.instLattice`, `LDual.instHasSolidNorm`, `LDual.inf_eq_zero_iff`, `LDual.abs_apply_le` | Lattice/DualLattice |
| Lemma 2.12 + Theorem 2.13 (2) in `LDual`: the dual of `E_u` is an L-space; `‖f‖ = f(u)` for `f ≥ 0` | `GM.isLSpace_dual_pIdeal`, `norm_dual_pIdeal` | Lattice/DualPIdeal |
| **Theorem 2.13** (1) the dual of an L-space: the norm extends to a positive functional `e` and the dual unit ball is `[-e, e]` (order unit norm); (2) the dual of an M-space with order unit is an L-space (`‖f‖ = f u` for positive `f`) | `GM.thesis_theorem_2_13_i`, `lNormFun`, `thesis_theorem_2_13_ii`, `norm_eq_apply_unit` | Lattice/Theorem213 |
| Band projections in L-spaces (`P_x y = lim y ∧ n x`; monotone convergence); gliding hump lemma | `GM.bpPos`, `bpFun`, `exists_tendsto_of_monotone`, `sub_bpPos_inf_eq_zero`, `gliding_hump` | Lattice/BandProj, Lattice/GlidingHump |
| **Definition 2.25, Theorem 2.26 (Dunford–Pettis)**, direction used: in an L-space relatively weakly (sequentially) compact sets are almost order bounded; **Corollary 2.29** (normalized finitely disjoint sequences are not relatively weakly compact, from 2.26 and 2.27) | `GM.IsAlmostOrderBounded`, `thesis_theorem_2_26`, `thesis_theorem_2_26'`, `thesis_corollary_2_29` | Lattice/DunfordPettis |
| Hilbert spaces are reflexive; order intervals of `C(K)'` are relatively weakly compact (via `C(K) → L²(μ)`, Cauchy–Schwarz, Hahn–Banach, Gantmacher); **Grothendieck's lemma** (ε-approximation by weakly compact sets); **converse of Dunford–Pettis in `C(K)'`** (almost order bounded ⇒ relatively weakly compact) | `GM.isReflexive_of_inner`, `isRelWeaklyCompact_orderInterval`, `isRelWeaklyCompact_of_forall_approx`, `isRelWeaklyCompact_of_isAlmostOrderBounded` | Lattice/CKDualCompact |
| **Theorem 2.24 (Grothendieck's weak compactness criterion), (i) ⇔ (iii)** for bounded subsets of `C(K)'`: (i) ⇒ (iii) by Dunford–Pettis; (iii) ⇒ (i) by the converse of Dunford–Pettis and disjoint test functions (DP disjointification + extraction lemma + `FDisjoint` cut-down) | `GM.thesis_theorem_2_24`, `exists_testfun_of_not_isAlmostOrderBounded`, `isLSpace_dual_C` | Lattice/GrothendieckCriterion |
| **Proposition 2.33 by the thesis's proof**: Kakutani, Theorem 2.13, Corollary 2.29, Grothendieck's criterion 2.24, Lemmas 2.5 and 2.6; used downstream (Theorem 5.5 via Theorem 2.34) | `GM.thesis_prop_2_33_via_criterion` | Lattice/Prop233Thesis |
| Rosenthal's lemma; Phillips' lemma (diagonal form) for bounded finitely additive set functions on `𝒫(ℕ)` | `GM.rosenthal_lemma`, `phillips_diag`, `posVar` | Lattice/Phillips |
| **Theorem 1.31 (Grothendieck)**: `C(K)` is Grothendieck for `K` Stonean (more generally when `C(K)` is Dedekind σ-complete); via Theorem 2.24 / test functions, gluing by countable suprema, Phillips' lemma; Stone: extremally disconnected ⇒ countable suprema in `C(K)` | `GM.thesis_theorem_1_31`, `thesis_theorem_1_31_stonean`, `exists_isLUB_of_extremallyDisconnected` | Lattice/Theorem131 |
| **Theorem 2.19 (signed Riesz–Markov–Kakutani)**: `ν = ∫·dμ₁ - ∫·dμ₂` with `μ₁ ⟂ μ₂` finite regular, `‖ν‖ = μ₁(K) + μ₂(K)`; **Lemma 2.23** (1), (2); **Theorem 2.24 (i) ⇔ (ii) ⇔ (iii)** (open-set form via Lemma 2.23) | `GM.thesis_theorem_2_19`, `rcaPos`, `rcaNeg`, `rcaSet`, `thesis_lemma_2_23_i`, `thesis_lemma_2_23_ii`, `thesis_theorem_2_24_ii_iff_iii`, `thesis_theorem_2_24_tfae` | Lattice/SignedRMK |
| **Corollary 2.20** (dual of `E_u`: an L-space, represented by regular signed measures on the Kakutani space; the concrete `L¹` form needs Theorem 2.15, not formalized) | `GM.thesis_corollary_2_20` | Lattice/Cor220 |
| **Lemma 2.27** (disjoint norm one elements of `[-u, u] + ε ball` in an L-space) | `GM.thesis_lemma_2_27` | Lattice/LSpace |
| **Lemma 2.31** (bounded disjoint sequences: weakly convergent or `ℓ¹`-basic subsequence; Definition 2.30) | `GM.thesis_lemma_2_31`, `IsL1Basic` | Lattice/LSpace |
| Definition 2.11 and **Lemma 2.12**: the principal ideal `E_u` with the order unit norm is a Banach lattice and an M-space; `‖v‖_u ≤ 1 ↔ |v| ≤ u` | `GM.PIdeal`, `PIdeal.norm_sup`, `PIdeal.norm_le_one_iff`, `PIdeal.instCompleteSpace` | Lattice/PrincipalIdeal |
| **Theorem 2.14 (Kakutani)**: an M-space with order unit and the order unit norm is isometrically lattice isomorphic to `C(K)`, `K` compact Hausdorff (the unital real lattice homomorphisms; extreme states are lattice homomorphisms via `idealFun`; Krein–Milman; lattice Stone–Weierstrass) | `GM.thesis_theorem_2_14`, `isLatHom_of_extreme`, `exists_latHom_eq_norm`, `kakS_surjective` | Lattice/Kakutani |
| Finite block lemma (Proposition 2.33, finite part): pairwise disjoint positive `h_1..h_N` and `w ≥ 0` give disjoint `v_i ∈ [0, w]` with `h_i(v_i) ≥ h_i(w) - η` | `GM.exists_disjoint_block` | Lattice/FiniteBlock |
| Positive functionals on `C(X)` as regular measures (Riesz–Markov–Kakutani, Theorem 2.19 for positive functionals); solid norm on `C(X)` | `GM.exists_regular_rep`, `ContinuousMap.instHasSolidNorm` | Lattice/CKMeasures |
| Infinite disjoint extraction in `C(X)` (replaces Dunford–Pettis and Grothendieck's criterion in Proposition 2.33) | `GM.exists_disjoint_extraction`, `extraction_step` | Lattice/Extraction |
| **Proposition 2.33**, every Banach lattice; replaces the former import | `GM.thesis_prop_2_33` | Lattice/Prop233 |
| **Lemma 2.32 (thesis form)**: an `ℓ¹`-basic sequence in `E'` has uniform norming vectors on finite sets (coefficient-sum functional, Hahn–Banach, Goldstine); **Theorem 2.34 by the thesis's proof** (Lemma 2.31 in `LDual E`, Lemma 2.32, Proposition 2.33); used downstream (Theorem 5.5) | `GM.thesis_lemma_2_32`, `thesis_theorem_2_34_via_lemma_2_31`, `lotz_core` | Lattice/LotzThesis, Lattice/Lotz |
| **Theorem 2.34 (Lotz)**, assuming Kühn's theorem (Proposition 2.33 is proved) | `GM.thesis_theorem_2_34` | Lattice/Lotz |
| Seever / Polyrakis–Xanthos: under countable interpolation a bounded weak* null sequence tends to `0` uniformly on positive sequences with bounded partial sums (`φ`-minimal upper bounds, Phillips' lemma) | `GM.eventually_abs_lt_of_cip`, `exists_min_ub` | Lattice/EquiL1 |
| Disjoint positive `d_k ≤ |f_{n_k}|` are weak* null (Proposition 2.33 + Riesz–Kantorovich); **Dodds' theorem** for functionals dominated by `|·|(x)` (Kakutani, Grothendieck's criterion 2.24, Mazur) | `GM.tendsto_zero_of_disjoint_le_abs`, `tendsto_of_le_mul_abs_apply` | Lattice/KuehnLemmas |
| **Theorem 2.21 (Kühn)**: countable interpolation, order continuous dual, and weak* null positive disjoint sequences weakly null ⇒ Grothendieck (order density of `E` in `E''` from order continuity; uniform tails by Dunford–Pettis disjointification; Dodds); replaces the former import | `GM.thesis_theorem_2_21`, `kuehnSufficiency`, `exists_posPart_sub_jj_lt`, `exists_uniform_tail` | Lattice/Kuehn |
| **Definition 2.16, Lemma 2.17**: `ca(Σ)` is a vector lattice (`μ ⊔ ν = ν + (μ - ν)⁺`, Jordan positive part = restriction to a Hahn positive set), with the formulas `(μ ⊔ ν)(A) = max_{B ⊆ A} (μ(B) + ν(A \ B))`, `|μ|(A) = max_{B ⊆ A}(μ(B) - μ(A \ B))`; with `‖μ‖ = |μ|(X)` it is a complete L-space | `GM.CA`, `CA.isGreatest_sup`, `CA.isGreatest_abs`, `CA.norm_eq_abs_apply`, `CA.instCompleteSpace`, `CA.thesis_lemma_2_17` | Lattice/CaSpace, Lattice/CaComplete |
| **Definition 2.18**: `rca(K)` is a closed ideal of `ca(K)`; **Theorem 2.19 (Riesz–Markov–Kakutani)** in the thesis's form: `μ ↦ ∫ · dμ` is a bijective isometry `rca(K) → C(K)'`, an order isomorphism and a lattice homomorphism | `GM.CA.rca`, `CA.rca_solid`, `CA.isClosed_rca`, `CA.toFunL`, `CA.thesis_theorem_2_19_iso` | Lattice/RcaSpace |
| **Theorem 2.21 (Kühn)**, both directions | `GM.thesis_theorem_2_21_iff` | Lattice/Kuehn |
| **Theorem 2.34 (Lotz)** with no hypotheses beyond the thesis's; used by Theorem 5.5 and everything after it | `GM.thesis_theorem_2_34_complete` | Lattice/LotzComplete |

## Imported (assumed, with reference)

Imported results are `Prop`-valued definitions in `Imported/`, passed as explicit hypotheses.

None. `Imported/Lattice.lean` keeps the statements `KuehnSufficiency` and `Prop233` as
definitions; both are proved (`GM.kuehnSufficiency`, `GM.thesis_prop_2_33`,
`GM.thesis_prop_2_33_via_criterion`), and no theorem about the thesis's spaces takes them as
hypotheses any more.

## Deviations from the thesis

- Gauges are taken on `(0, ∞)`. A gauge on `(0, γ)` with `γ < ∞` is extended constantly after `γ`; the finite-`γ` statements (Lemma 3.30 necessity, Lemma 5.4) will be stated for such extensions.
- Lemma 1.28 is proved without Theorem 1.27, so it does not depend on Eberlein–Šmulian or Gantmacher.
