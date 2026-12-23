# Section 4 · reuse survey and decisions

This survey was done on 29 November 2026 and is read-only: no sibling repository and no other
section of this project was edited, and nothing was downloaded or built.
[TARGETS.md](TARGETS.md) lists the items of Section 4 and marks each prerequisite as imported,
bridged, cited or proved here.

## 1. What Section 4 needs from elsewhere

| Need | Used in | Where it is |
| --- | --- | --- |
| `TKVF`, `lg`, `av`, `KΔ`, `Λ₀`, `tkClosure`, `dclK` | throughout | Section 2 (**import**) |
| Dimension `dimDef` of definable sets (Remark 2.21 (a)), `K`-partitions (Lemma 2.18) | 4.1, 4.5, 4.6, 4.17, 4.23 | Section 2: `dimDef`, `remark_2_21_a_saturated`, `lemma_2_18` (**import**) |
| Subsets of `K^m` definable in `L_TK` are `L_exp(K)`-definable (Remark 2.14) | 4.2, paragraph after 4.1 | Section 2: `remark_2_14` (**import**, with its cited inputs) |
| `dim_K` well defined (Remark 2.21 (d)) | 4.2, 4.8 | Section 2: `remark_2_21_d`, cited `OminimalDimInvariant` (planned; **not used**: `dim_K` is the dimension of the cited `VdDEuler`) |
| Quantifier elimination; substructures are models | elementarity of `S` | Section 2: `eliminatesQuantifiers_TKVF`, `TKVF.substructure_models` (**import**) |
| Special bijections, `RV`-pullbacks, frozen coordinates, validity over `S` | 4.14 onwards | Section 3: `SComp`, `chainFun`, `Valid`, `AppendForm`, `IsRVPullback`, `frozen` (**import**) |
| Corollary 3.5 and the paragraph after it | 4.6, paragraph after 4.1, 4.25 | Section 3: `cor_3_5`, `cor_3_5_ambient`, `cor_3_5_dim_zero` (**import**) |
| Theorem 3.8 | 4.21 | Section 3: `theorem_3_8` (**import**; stated for an `S`-definable `RV`-polydisc, see U7) |
| Lemma 3.9 | 4.19 | Section 3: `lemma_3_9` (**import**) |
| Compactness schemes over a moving parameter, base change to `𝕊⟨a⟩` | 4.18, 4.21, 4.25 | Section 3: `Hyp38`, `Thm38Param`, `Thm38Sch`, `Thm38Comp`, `Thm38Glue` (**import**, possibly generalized, U7) |
| Dimension and Euler characteristic in the o-minimal field `K`; classification | 4.2, 4.8–4.12, 4.21 | van den Dries, *Tame topology* (**cited**, `VdDEuler`, U2) |
| [Yin I, Lemma 5.24] | 4.17 | **cited**, `YinLemma524` (U5) |
| [Yin I, Lemma 5.26] | 4.23 | **cited**, `YinLemma526` (U5) |
| [Yin I, Lemma 5.29] | 4.13 | proved here; its generic grid lemma is in generalized Euler (U4) |
| [Yin I, Lemma 5.38, Proposition 5.39] | 4.24, 4.25 | proved here, by the corrected route; generic induction lemmas in generalized Euler (U4) |

## 2. generalized Euler, section 5

Section 5 of generalized Euler formalizes Yin I, Section 5, including Lemma 5.38 and Proposition
5.39, without `sorry`. It is not a dependency of this project; Section 2 requires generalized Euler's
section 3 only (revision `b2682573` at the time of this survey; then release v1.0.2, `1a631ea`, and
from 30 November 2026 release v1.0.4, `fc88d5f`, and since 22 December 2026 commit `12da2d7`). v1.0.4 repairs `MMSBijectionDimension`, its
siblings and `RestrictedAnalyticHahnFacts.universal`, which Sections 1–4 do not reach; in section 5
it changes only `CanonicalRVProjectionLaws.lean`.

**The generic core** uses nothing but Mathlib:

- `ContractionOrderInduction.lean` (55 lines): `contraction_order_of_adjacent_exchange` (a relation
  that holds across every adjacent exchange after a common prefix holds across every permutation)
  and `contraction_class_along_unary_chain` (compare at each arrow of a chain through an order
  adapted to that arrow, and use order independence at its endpoints). These are exactly the two
  steps of the corrected proof of Proposition 4.25.
- `BlowupIteration.lean` (81 lines): `BlowupSteps`, `blowup_exact_grid` (exact complementary
  lengths from a one-step diamond, the formal content of [Yin I, Lemma 5.29], hence of Lemma 4.13),
  `CommonBlowup`, `commonBlowup_equivalence`.
- `BlowupCongruence.lean` (80 lines): `commonBlowupRingCon`.

**Not needed here.** In Yin I, `isp` has no simple description, so the common-blowup relation must
be shown to be an equivalence and a congruence by hand. In this paper, Lemma 4.10 shows that, in
positive top degree, two objects are `isp`-related exactly when their Euler characteristics agree.
So `isp` is an equivalence and a congruence by Remark 4.12, and `CommonBlowup`,
`commonBlowup_equivalence` and `commonBlowupRingCon` are not needed.

**The kernel theorem** `liftClassHom_eq_iff_common_blowup` (`IntegrationIsomorphism.lean`) is proved
for generalized Euler's two-sorted structure `canonicalStructure` (sorts `vf`, `rv`), from
`IntegrationHypotheses`. Using it would require translating the `K` sort, the cross-section, the
graded `KΔ`-coordinates, `Λ[≤ n]`, `isp` and our special bijections into its `RVObject`,
`RVSemiring` and `ElementaryClassStep`, and building the bridge from a model of `TKVF` to its
`CanonicalQEModel`, which Section 2 sketched but did not build. Its proof route (fieldwise
comparison, head preparation, two-coordinate exchange at field bases, unary recovery) is used as a
reference for the order of the steps only.

**The content of Yin I, Lemmas 5.24 and 5.26** is formalized inside generalized Euler's proof
(the factorization into relatively unary maps in `UnaryFactorizationInduction`; the two-coordinate
exchange through `TaggedTwoCellOrderComparison` and `TwoCoordinateOrderComparison`), again for
`canonicalStructure` and in its own formulation, with the same bridging problem.

## 3. Other siblings

- **integration-in-ACVF** (`lemma_6_17` and the closed versions in
  `section 7/Integration7/CompletedSection6*.lean`) and **diamond integral**
  (`section 7/OrderIndependence.lean`, `KernelDimOne.lean`, `Proposition724.lean`) carry out the
  same kernel argument for `ACVF`. They are references for the proof route only.
- **Mathlib** has `Algebra.GrothendieckAddGroup` (the groupification of an additive commutative
  monoid) but no Grothendieck ring of a semiring. generalized Euler's section 4 has
  `SemiringGroupification`, which is not a dependency.
- No sibling formalizes the o-minimal Euler characteristic or van den Dries's classification of
  definable sets up to definable bijection. generalized Euler's section 4 takes the classification
  as hypotheses on its residue semiring (`ResidueEulerClassification`).

## 4. Decisions

On 29 November 2026 the author approved all nine proposals below as stated.

| | Question | Decision |
| --- | --- | --- |
| **U1** | The categories and their Grothendieck semirings | Objects are `S`-definable sets in `𝕌`: `VF_n` has the sets with `dimDef ≤ n`; `Def^C_K` (and each `Λ[i]`) has the `S`-definable subsets of powers of `K`; morphisms are `S`-definable bijections. The Grothendieck semigroups and semirings are quotients of objects by "definably bijective", with `⊔` and `×` (not a free semiring modulo a generated congruence, as in generalized Euler). That `Def^C_K` agrees with the `K(𝕊)`-definable sets of the field `K` is proved, not assumed (paragraph after Definition 4.1), using that `S` is an elementary substructure. |
| **U2** | Theorem 4.2 and the o-minimal Euler characteristic | One cited hypothesis `VdDEuler`, from van den Dries, *Tame topology*, Chapter 4 (dimension and Euler characteristic, including their behaviour in definable families) and Chapter 8, (2.11) (classification), for the `T_exp`-model `K` and its `L_exp(K)`-definable sets: a function `χ` and the projection dimension, invariant under definable bijections, additive on disjoint unions, multiplicative on products, `χ(point) = 1`, `χ(open interval) = −1`, constant fiber invariants give the invariants of the total set, and equal dimension and `χ` give a definable bijection. These properties determine `χ` (cell decomposition), which the README records. Covered by decision D8 of Section 2 (results of van den Dries). |
| **U3** | Groupification (`ggk`) | State the groupification results through Mathlib's `Algebra.GrothendieckAddGroup` and the universal property (every additive map to an abelian group, or semiring map to a ring, factors uniquely through `χ` into `ℤ`). No dependency on generalized Euler's section 4. |
| **U4** | The generic lemmas of generalized Euler, section 5 | (a) **Recommended:** copy `contraction_order_of_adjacent_exchange`, `contraction_class_along_unary_chain` and `blowup_exact_grid` (about 100 lines, Mathlib only) into this section, with their source and revision named in the file and the README. (b) Require generalized Euler's section 5 at `b2682573`, which adds a dependency and a second clone of generalized Euler (a download, or a copy of the local clone). The kernel theorem itself is not reused (§2). |
| **U5** | Yin I, Lemmas 5.24 and 5.26 | Named cited hypotheses `YinLemma524`, `YinLemma526`, formulated in our representation for the `T_convex`-reduct over a set of parameters with nontrivial `Γ`, as Section 3 did for Corollary 5.6 and Lemma 3.24 (decision S1). Importing them from generalized Euler needs the bridge of §2 and is not recommended. Lemmas 5.29 and 5.38 and Proposition 5.39 are proved here. |
| **U6** | Proof routes that differ from the manuscript (statements unchanged) | (a) Lemma 4.21: assemble the fiberwise results on invariants (top degree and `χ`, or the class in top degree `0`), by Remark 4.12 (1) and the fiber properties of `VdDEuler`, instead of assembling blowups of bounded length. (b) Lemmas 4.17 and 4.23: if a `K`-partition definable over `S` is not available (Section 2's `lemma_2_18` then took parameters from all of `VF`; since 30 November 2026 its map is definable over the parameters of the set, see Section 2's README; cf. Section 3's decision S4), use local `L_TRV`-definability after Lemma 3.4 and compactness with partition schemes, as Section 3 did for Lemma 3.9. (c) Lemma 4.14: transport blowups along isomorphisms instead of using Lemma 4.13. Lemma 4.13 is still proved, as stated. |
| **U7** | Section 3 results in a more general form | Two forms are needed that Section 3 does not state: (i) Theorem 3.8 for an `S`-definable `RV`-pullback (all its polydiscs at once), with `KΔ`-parameters, used in Lemma 4.21; (ii) relatively special bijections in a given coordinate with `RV`-pullback fibers, made uniform over the fibers by compactness (existence of standard contractions). Proposal: prove both here, in Section 4's own modules, from Section 3's exported infrastructure (`Hyp38`, `Thm38Param`, `Thm38Sch`, `Thm38Comp`, `Thm38Glue`). Alternative: ask the Section 3 session to add them there. Both need `#(function symbols of L_TK) < κ`, as Section 3's `Hyp38`. |
| **U8** | Representation of standard contractions | The ambient arity is kept. A contraction step replaces the moved coordinate by `lg` of its image (a point of `KΔ`) and raises the degree where that coordinate is not frozen. A relatively special map is an `S`-definable map whose restriction to each fiber `A_a` is a chain valid over `tkClosure (S ∪ range a)`, all of one length (shorter chains padded with empty components). Graded `KΔ`-coordinates become objects of `Λ[≤ k]` through `av`. Intermediate stages are sets in `VF^n × KΔ^m` with graded `KΔ`-coordinates (Yin I's head start). |
| **U9** | Building against committed Section 3 | Section 4 requires `../section 3` by path, so `lake build` here also builds Section 3 in Section 3's own `.lake`, which the Section 3 session uses at the same time. Proposal: set up `section 4/.lake/packages` as Section 3 did (APFS clones of Section 3's packages, no download), and run Section 4's builds in a snapshot under `section 4/.scratch/` that holds the committed Section 3 (from `git archive HEAD`) with a clone of its build, until Section 3 is finished. Nothing outside `section 4` is written. |

Note of 30 November 2026 on U4 (option (a) was taken). Only `BlowupSteps`, `blowupSteps_trans` and
`blowup_exact_grid` are used (Lemma 4.13). The copies of `contraction_order_of_adjacent_exchange`
and `contraction_class_along_unary_chain` were removed: the independence of the order of
contraction (`OrderIndep`) and the chain step (`Hyp4X.contrVal_eq_of_chain`) are proved directly,
without them. The source file, `BlowupIteration.lean`, is the same at revision `b2682573` and at
releases v1.0.2 (`1a631ea`) and v1.0.4 (`fc88d5f`).

Note of 30 November 2026 on U1. The agreement of `Def^C_K` with the `K(𝕊)`-definable sets of the
field `K` is proved in both directions for objects, and for the isomorphism relation:
`Hyp4K.edef_over` and its converse `tkDef_ofK_kS` give `Hyp4K.tkDef_iff_edef_over` (for subsets of
`K^m`); `Hyp4K.iso_iff_edef_over` shows that two objects are `S`-definably bijective if and only if
their traces on `K` are bijective by a bijection definable in `K` over `K(𝕊)` (module `VF0`). The
bijections themselves are not matched one to one. That the Grothendieck semiring is also that of the
definable sets in any other o-minimal field is not formalized: the cited `VdDEuler` is stated for
`K` only (see the README).

## 5. Size

Section 3 needed about sixty modules for special bijections. Section 4 adds the concrete
semirings, blowups and `isp` (Theorem 4.2 to Lemma 4.14), which are moderate, and the kernel of
`𝕃` (Definition 4.15 to Proposition 4.25), which is the larger part: standard contractions with
graded `KΔ`-coordinates, uniform relatively special bijections, and the fiberwise arguments of
Lemmas 4.21 and 4.24.
