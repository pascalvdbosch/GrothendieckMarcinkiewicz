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

- Lemma 3.17 (subadditivity of `∫₀ᵗ f*`), cited in the thesis from Bennett–Sharpley, follows on every s-finite measure space (atoms allowed) from the truncation formula `∫₀ᵗ f* = inf_λ (∫ (|f| - λ)⁺ dμ + tλ)`, with infimum attained at `λ = f*(t)`. This covers measures with atoms (Chapter 6) without a reduction to the non-atomic case.
- The trivial kernel of the Marcinkiewicz norm does not need any property of `ψ` beyond finiteness.

## Chapter 5

- Theorem 5.1 holds on every s-finite measure space, with atoms: the disjoint-sum bound `∫₀ᵗ (u+v)* ≤ 2ψ(t/2)` follows from the truncation formula at the level of a supergradient of `ψ` at `t/2`, without the non-atomic resonance of Proposition 3.24 used for Lemma 3.27.
- Lemma 2.8 needs neither positivity of the elements nor normalization: summing over dyadic blocks and changing the sign of the functional suffices.
- Proof of Proposition 5.3, first line: "Suppose that the condition in Equation (20) is satisfied" should read "is not satisfied" (the argument derives a contradiction from its failure via the symmetric functional of [19]).

## Lemma 4.2 for γ = ∞ (repaired)

Lemma 4.2 maps each level band `Ω^f_i = f⁻¹[aⁱ, aⁱ⁺¹)` onto the band `Ω^{f*}_i` of the same measure. On `(0, ∞)` these bands can have infinite measure and need not match: for `f = 1_A + 2·1_B` with `A`, `B` of infinite measure, `f* ≡ 2`, so `Ω^{f*}` for the value `1` is empty while `Ω^f` is not. The lemma is fine when `d_f(λ) < ∞` for all `λ > 0` (`f*(∞) = 0`), in particular for finite `γ`.

Consequence for Theorems 4.3 and 5.5 with `γ = ∞`: the first condition of Theorem 2.34 is verified only for `f` with `f*(∞) = 0`. Every `f ∈ M_ψ(0, ∞)` has this property when `ψ(t)/t → 0` (since `f* ≤ ‖f‖ ψ(t)/t`), which covers weak `L^p`. When `lim ψ(t)/t > 0` (e.g. `ψ(t) = t`, `M_ψ = L^∞`), constants lie in the space and a different matching argument is needed (map bands of `f` into regions where `u₀` is larger, using `μ{f ≥ c} ≤ λ{u₀ ≥ c/‖f‖}`).

Also: Lemma 4.2 assumes `f` strictly positive. For Theorem 2.34 only `‖u‖ ≤ 1 ⇒ |u| ≤ T u₀` up to a fixed constant is used, so `f` can be replaced by a strictly positive majorant of slightly larger norm.

**Repair (formalized in `Measure/Lemma42.lean`).** Only `f ≤ 2 f*∘Φ` is needed. Let `mᵢ = μ{f > 2ⁱ}`. Map the band `{2ⁱ < f ≤ 2ⁱ⁺¹}` onto `[mᵢ₊₁, mᵢ)` whenever `mᵢ < ∞`; there `f* > 2ⁱ`. If some `mᵢ = ∞`, let `L` be the least index with `m_L < ∞`; all remaining points satisfy `f ≤ 2^L` (a.e.), form a set of infinite measure, and are mapped onto `[m_L, ∞)`, where `f* > 2^{L-1}` because `m_{L-1} = ∞`. For Theorem 2.34 apply this to `|u| + ψ(t)/t`, which is strictly positive and has rearrangement at most `4ψ(t)/t` on the unit ball (Lemma 3.13); this gives `|u| ≤ 8 (ψ/t)∘Φ`. With this, Theorem 5.5 (sufficiency under (20)) holds for every `γ ∈ (0, ∞]`, including `lim ψ(t)/t > 0`.

## Chapter 6

- Lemma 6.6 (contractivity of conditional expectations on `M_ψ`) follows from the truncation formula and Jensen's inequality, `∫ (|E f| - c)⁺ ≤ ∫ (|f| - c)⁺`, without the embedding into `L¹ + L^∞`.
- Step 3 of Proposition 6.7 can be done by factoring a sequence through one measurable map into the standard Borel space `(ℕ ⊕ Unit) → ℝ` (values of representatives, plus the index of the first spanning set to keep the pushforward σ-finite) instead of a countably generated sub-σ-algebra; then Theorem 6.4 is needed only in its point-map form for standard Borel spaces.

## Theorem 5.5 (i), necessity (Lemma 5.4): gap and repair

The thesis reduces to `(0, ∞)` via `M_ψ(0,γ) ≅ M_{ψ_δ}(0,γ) ↪ M_{ψ_δ}(0,∞)` and invokes Proposition 5.3. For necessity this is incomplete: (1) Proposition 5.3 needs order continuity of the dual of all of `M_{ψ_δ}(0,∞)`, but the hypothesis gives it only for the band of functions supported in `(0,γ)` — the property passes from a lattice to its bands, not upwards; (2) the copies in Proposition 5.3 need infinite measure; (3) on a finite interval `f ↦ ∫ f` is a nonzero positive symmetric functional for every `ψ`, so a *singular* symmetric functional (vanishing on `L^∞`) is what is needed.

Repair (formalized in `Space/NecessityZero.lean`, no symmetric functionals). By Lemma 5.2, `ψ(0+) = 0`. Suppose (23) fails. Let `f_ε` be the dyadic profile of `ψ` at scale `ε` (on `(ε2^{-k-1}, ε2^{-k}]` the slope of `ψ` there): it is decreasing, `∫₀ᵗ f_ε ≤ 2ψ(t)` for all `t`, and `∫₀^τ f_ε ≥ ψ(τ)/2` for `τ ≤ ε`. Translate `f_{εₙ}`, `εₙ = γ/2^{n+2}`, into `(γ/2^{n+1}, γ/2^{n+1} + εₙ]`: this gives disjoint `vₙ ≥ 0` with `‖vₙ‖ ≤ 2`. For a convex combination of `N` of them pick `τ` below their scales with `ψ(Nτ) ≤ 2ψ(τ)` (failure of (23), via the secant inequality of Lemma 3.29); integrating over the top `τ`-parts and using `∫_S |g| ≤ ∫₀^{μ(S)} g*` gives `‖g‖ ≥ 1/4`. Hahn–Banach separation of `0` from the closed convex hull gives a functional `≥ c > 0` on all `vₙ`, so the dual is not order continuous (Theorem 2.7), contradicting Proposition 2.22. The same argument works for `γ = ∞` at the endpoint `0`.

## Proposition 5.3 without symmetric functionals

The symmetric functional of [19] can be avoided. With `ψ(0+) = 0` (Lemma 5.2), the dyadic profile of `ψ` on all of `(0,∞)` (slopes on `(2^k, 2^{k+1}]`, `k ∈ ℤ`) has norm `≤ 2` and `∫₀^τ ≥ ψ(τ)/2` for every `τ > 0`. Disjoint copies with the same rearrangement exist by the isomorphism theorem. If (20) fails, then for each `N` some `τ > 0` has `ψ(Nτ) ≤ 2ψ(τ)`, and for disjoint `hₙ` the truncation formula gives `∑ₙ ∫₀^τ hₙ* ≤ ∫₀^{Nτ} (∑ hₙ)*`; hence convex combinations of `N` copies have norm `≥ 1/4`, and Hahn–Banach separation shows that the copies are not weakly null. This also shows that Lemma 5.2 at infinity is not needed for Proposition 5.3.

## Isomorphism theorem for standard Borel spaces (formerly imported)

- The imported statement `IsoTheoremStd` quantified over all standard Borel spaces, including the
  empty one, for which no map `ℝ → Z` exists. It was therefore false, and every theorem taking it
  as a hypothesis was vacuous. The proved version `isoTheoremStd` assumes `Nonempty Z`; Theorem 6.8
  treats empty `X` separately (then `M_ψ(μ) = 0`).
- Proof without descriptive set theory beyond Lusin–Souslin (in Mathlib): embed `Z` injectively
  and measurably into `(1, ∞)` by `z ↦ k(z) + 1 + h(g(z))`, where `k` is the first spanning set
  containing `z`, `g` a Borel embedding into `ℝ` and `h = arctan/π + 1/2`; the image measure is
  finite on every `(-∞, x]`, and its cumulative function with the generalized inverse gives the
  isomorphism with `[0, ρ(Z))`.

## Theorem 2.7 (formerly imported)

- Proved for complete normed lattice groups with solid norm; completeness is used only in
  (ii) ⇒ (i), for `w = Σ 2⁻ⁱ xᵢ`. Scalar compatibility of the order is not an axiom here; it
  follows from the closedness of the positive cone and `0 ≤ 2a ⇒ 0 ≤ a`.
- (i) ⇒ (ii) avoids the dual lattice and band projections: for positive `φ`, the restriction of
  `φ` to the ideal generated by `{xₙ : n ≥ k}` is built directly as
  `x ↦ sup {φ y : 0 ≤ y ≤ x, y ∈ I}` (additive by Riesz decomposition, linear by continuity), and
  its pointwise convergence to `0` follows from Lemma 2.5 by a block argument.

## Theorem 1.27 (formerly imported)

- With weak compactness of operators read sequentially (as in `WeaklyCompactOp`), Theorem 1.27
  needs neither Gantmacher's theorem nor Eberlein–Šmulian. (iii) ⇒ (i): approximate `Φ ∈ E''` on
  `f_{n₁}, …, f_{nₖ}` by elements of a fixed ball (finite-dimensional Hahn–Banach); the images
  under `x ↦ (fₙ(x))ₙ` then have coordinates bounded away from `0` along `n = nᵢ`, so no
  subsequence converges weakly in `c₀`. (i) ⇒ (iii): the limit along a free ultrafilter of a
  bounded `(xₙ)` is an element of `E''`; Grothendieck puts its values on the coordinate
  functionals in `c₀`, and a coordinatewise convergent bounded sequence in `c₀` converges weakly
  (gliding hump, without identifying `c₀'` with `ℓ¹`).

## tolerance-scales.md, regular increments (G)

- The proposition under (G) is proved for the summation estimate (4), which is what the abstract
  theorem uses, through the pointwise criterion: the ratio bound (5) and the upper half of (G)
  give (S) for `g_C` directly (no inverse of `V` is needed), and for unbounded `w` the upper half
  gives a lower power estimate. Neither the Lipschitz bound on `w` nor property 2 is needed. For
  bounded `w`, `g_C(s) ≤ R s` and the polygon bound `Σ bₖ min(t, 2⁻ᵏ) ≤ 3Φ(t)` suffice.
- The power-comparable corollary's claim that `ψ(u²) ≤ c₂ψ(u)` gives a lower power estimate for
  every `α < 1` holds with a uniform constant on all of `(0, 1]`: it is the upper half of (G) with
  `w(u) = u`, and the region near `u = 0` costs only the factor `ψ(e^{-U})/ψ(1)`.

## atomic-classification.md, orthogonal projection obstruction (commutative case)

- Formalized for an arbitrary s-finite measure space. Instead of complementing `ℓ¹`, the proof
  uses the same ingredients (columns `u_j`, the ultralimit `L` of `x ↦ b_k⁻¹ ∫_{E_k} x`, the
  multiplications `P_j` by the column supports) to write down weak* null functionals
  `f_n = Σ_{j ≥ n} L(P_j ·)/L(u_j)` that are not weakly null; this avoids summing the series
  `Σ αⱼ uⱼ` in `M_ψ`. The bounded-multiplicity estimate is needed only with multiplicity one
  (each column has at most one gauge value in each dyadic band), with constant `3`.

## Proposition 2.33 (formerly imported)

- Proved without Dunford–Pettis and without Grothendieck's weak compactness criterion. After
  Kakutani's representation `E_{u₀} ≅ C(K)` and Riesz–Markov, disjoint pieces are extracted
  directly. Fix blocks of mutually disjoint functionals of growing size, and let `ρ` be the
  ultralimit of their averages, a probability measure. Closed sets `Z` with `ρ(Z) ≤ 1/8` are
  excluded step by step. In a large block half of the functionals keep mass `1/2` off `Z`; the
  finite block lemma below an Urysohn function vanishing on `Z` gives disjoint pieces; and one of
  the disjoint closed level sets `{v ≥ 1/4}` has small `ρ`-measure and is added to `Z`.
- The thesis's own route is formalized as well (2026-11-29). Dunford–Pettis in an abstract L-space
  was proved with band projections `P_x y = lim y ∧ n x` (L-spaces have monotone convergence),
  a disjointification of the pieces `(aₙ⁺ - Nₙ Σ_{k<n} |a_k|)⁺`, and a scalar gliding hump; no
  representation theorem is needed. Grothendieck's criterion (iii) ⇒ (i) on `C(K)'` needs the
  converse of Dunford–Pettis, which goes through `L²(μ)`: order intervals of `C(K)'` are images
  of a Hilbert ball under the adjoint of `C(K) → L²(μ)` (Cauchy–Schwarz for positive functionals
  plus Hahn–Banach, no Radon–Nikodym), hence weakly compact by Gantmacher. The test functions
  for (iii) ⇒ (i) still use the extraction lemma, applied to the disjoint pieces of the
  Dunford–Pettis construction.
- A direct proof without the `C(K)` representation does not work. Finite blocks are elementary,
  but gluing them needs countable additivity of the representing measures: positive functionals
  on `E`, for instance on `M_ψ`, can be singular and only see tails.

## Kühn's theorem (thesis Theorem 2.21) — proved 2026-11-29

- No proof is given in the thesis or in de Pagter–Sukochev (arXiv:1912.01162), which cite Kühn,
  Arch. Math. 35 (1980), and Meyer-Nieberg, Theorem 5.3.13 (C). The survey of González–Kania
  states Kühn's result only for spaces with an order unit; the thesis's form (no unit, order
  continuous dual) is the one in de Pagter–Sukochev, Theorem 4.2.
- A tempting reduction is false: under the interpolation property, weak* null sequences in `E'`
  need not have weak* null moduli (`E = ℓ∞`, Josefson–Nissenzweig). The formal proof avoids
  moduli of the whole sequence:
  1. Seever's argument in the form of Polyrakis–Xanthos (Proc. AMS 2013, Theorem 6) needs no order
     unit: with `φ = Σ 2⁻ⁱ |bᵢ|`, `φ`-minimal upper bounds exist by countable interpolation, all
     `bᵢ` agree on them, and they make `S ↦ bᵢ(u_S)` finitely additive, so Phillips' lemma
     applies. Consequence: `fₙ → 0` uniformly on positive sequences with bounded partial sums.
  2. Disjoint positive `d_k ≤ |f_{n_k}|` are weak* null (Proposition 2.33 and 1). This is where
     the hypothesis on positive disjoint sequences enters.
  3. Dodds: `Ψ(fₙ) → 0` when `|Ψ| ≤ C |·|(x)` (on `E_x ≅ C(K)` the criterion 2.24 holds by 1).
  4. Order continuity of `E'` makes `E` order dense in `E''`: `(Ψ - j x)⁺(G)` is small for some
     `x` (a decreasing sequence argument; no weak compactness of order intervals needed).
  5. With 4, a Dunford–Pettis disjointification of pieces of `|fₙ|` and 2 give
     `(Ψ - j x)⁺(|fₙ|) ≤ ε` uniformly in `n`; split `Ψ = Ψ ⊓ j x + (Ψ - j x)⁺` and use 3.

## Theorem 3.25 and Lemma 3.26 without Proposition 3.24

- The thesis proves `≤` in Theorem 3.25 through non-atomic spaces and the product with `[0, 1]`.
  The formal proof uses the truncation formula at `λ = f*(t)`, a finite-measure set between
  `{f > λ}` and `{f > s}` (σ-finiteness), and concavity of `r ↦ r^{1/p'}`. Lemma 3.26 follows
  from the truncation formula and `(u - c)⁺ + (v - c)⁺ ≤ (u + v - c)⁺`, for every s-finite
  measure. Proposition 3.24 itself is proved too, via Sierpiński's theorem.

## Theorem 1.31

- Proved via Grothendieck's criterion (test functions in `[0, 1]`), gluing by countable
  suprema in `C(K)` and the diagonal form of Phillips' lemma (with Rosenthal's lemma). For
  Stonean `K` the countable suprema are the regularizations `g(x) = sup {r : x ∈ cl{h > r}}`.

## Lemma 5.4 and Lemma 3.30 (finite `γ`)

- Lemma 5.4 sufficiency: under (23) the gauge `ψ(t) + t` satisfies (20) and gives the same
  space on `(0, γ)` with norm equivalent to `‖·‖_ψ` (`ψ ≤ ψ + t ≤ (1 + γ/ψ(γ)) ψ`), so bounded
  disjoint sequences are weakly null by Theorem 5.1, and Theorem 2.7 gives dual order continuity.
  Lean pitfall: going through the general `MSp.equivOfComparable` or unfolding `|·| ⊓ |·|` by
  `show` made the kernel time out; transferring disjointness through the `coe_abs`/`coe_inf`
  rewrite lemmas avoids it (`MSp.disjointWeaklyNull_of_comparable`).
- Lemma 3.30's "necessary iff `γ = ∞`": for finite `γ` the counterexample is `min(√t, 1)`, where
  (20) fails at `t = 1` but `∫₀ᵗ ψ(u)/u du = 2ψ(t)` on `(0, 1]`.
