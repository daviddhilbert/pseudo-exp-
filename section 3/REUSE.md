# Section 3 · reuse survey and decisions

This survey was done on 28 November 2026 and is read-only: no sibling repository was edited and
nothing was downloaded. [TARGETS.md](TARGETS.md) lists the items of Section 3 and marks each
prerequisite as imported, bridged, cited or proved here.

## 1. What Section 3 needs from elsewhere

| Need | Source in the paper | Where it is |
| --- | --- | --- |
| `TKVF`, `lg`, `sn`, `KΔ`, `KΔ(A)`, `dcl_K`, Notation 2.16 (a) | Section 2 | this project, Section 2 (**import**) |
| Quantifier elimination, top terms, Corollary 2.15, Lemma 2.18 (`K`-partitions) | Section 2 | this project, Section 2 (**import**) |
| `rv`-contractible maps; the disc-to-disc property | Yin I, Definitions 3.23 and 3.27 | generalized Euler, section 3: `Contractible`, `DiscToDiscOn`, `openDisc` (**import**, already a dependency) |
| Special bijections on a polydisc, in the `L_TRV`-reduct | Yin I, Definitions 5.1, 5.2 | generalized Euler, section 5: `regularizeBy`, `CoordinatePreparation`, `SpecialChain` (not a dependency) |
| A special bijection making a definable `RV`-valued function contractible, with `RV`-pullback image | Yin I, Corollary 5.6 | generalized Euler, section 5: `preparedMap_of_definable`, `PreparedMap.graph_contracts` (not a dependency) |
| A finite partition into pieces with the disc-to-disc property | Yin I, Lemma 3.24 | generalized Euler, section 3: `mixed_discToDisc_partition` (abstract), `definable_mixed_discToDisc_partition`, and the canonical unary chart partition |
| The argument of Yin I, Lemma 5.10 | proof of Lemma 3.9 | generalized Euler, section 5: `definable_simultaneous_preparation_on_pullbacks` |

## 2. generalized Euler, sections 3 and 5

Section 5 of generalized Euler formalizes the special bijections of Yin I. It has two layers.

**The geometric layer** takes only a field `K` with a valuation subring `O`:
- `RV O`, `RV0 O`, `rv`, `openDisc`, `rvPolydisc`, `rvHull` (with `rvHull_eq_self_iff` as the
  pullback criterion);
- regularization `regularizeBy`, the centripetal transformation `CoordinatePreparation` (locus and
  focus), and `SpecialChain`, an inductive predicate with identity, translation, regularization,
  composition and congruence; restriction (`SpecialChain.restrict`), injectivity;
- `Contractible p q f` and `DiscToDiscOn` (section 3).

`RV`-coordinates are elements of `RV0 O`, not points of `K`, and every `rv`-fiber is one
`RV`-polydisc. In the present paper an `RV`-polydisc may have coordinates frozen at `sn(t_i)`, so an
`rv`-fiber contains several polydiscs, and Definition 3.2 asks each component to be
definable over `KΔ` of each polydisc. Neither is expressible in generalized Euler's `SpecialChain`.

**The definability layer** (Theorem 5.5, Corollary 5.6, Lemma 5.10, the definable form of Lemma 3.24)
is stated for generalized Euler's two-sorted `(VF, RV)` structure `canonicalStructure`, with
definability in its sorted syntax over a sorted substructure. The theorems themselves assume finite
saturation over the base (`sat`) and an immediate-type criterion (`immediate`). These are discharged
only for `CanonicalQEModel`, from generalized Euler's own cited inputs (`T_convex` QE, Wilkie
inequality, Tyne, residue sections, and others). Theorem 5.5 is formalized as a preparation of
`RV`-valued tests on all of `VF^n × RV^I`, not in the form "given `R : u^♯ → A`".

**Revision.** Everything named above exists at the revision `b2682573` of the survey, at the
release v1.0.2 (`1a631ea`) to which Section 2 moved the pin on 30 November 2026 (on the author's
instruction; the earlier revision's `IsOMinimalFieldTheory` could not be satisfied), and at the
release v1.0.4 (`fc88d5f`), to which all four sections moved later on 30 November 2026, again on
the author's instruction. The current pin, `12da2d7` (22 December 2026), has the same declarations. Between `b2682573` and v1.0.2 generalized Euler's sections 2
and 3 changed only by additions, edits inside proofs, and the corrected `IsOMinimalFieldTheory`,
which Section 3 does not use. v1.0.4 leaves generalized Euler's section 3 unchanged. It repairs
two literature inputs that had no instances up to v1.0.3: `MMSBijectionDimension` and its siblings
`MMSFiniteUnionDimension` and `MMSRankDimension` (the Macpherson–Marker–Steinhorn dimension
statements, which now assume a dense order without endpoints), and
`RestrictedAnalyticHahnFacts.universal`; it also removes the unused
`exists_qf_equivalent_of_canonical_representative_step`. None of these is reached from Sections
1–4. The blueprint of v1.0.2 lists the counterparts of Yin I, Lemma 3.24 and Corollary 5.6 given in
section 1 above; v1.0.4 changes it only in its links.

## 3. Options for the results of Yin I

**(A) Cite them (recommended).** Yin I, Corollary 5.6 and Lemma 3.24 enter as named hypotheses
(`YinCor56`, `YinLemma324`). They are stated in a model of `TKVF`, for the `T_convex`-reduct with
parameters (an `L_TRV`-definable set over `B` is one definable in `(VF, 𝒪)` over `S ∪ B`), and for
special bijections in the representation of Definition 3.2. Section 2 did the same with Yin I,
Lemma 3.28 (`Lemma328`), which is also formalized in generalized Euler. The reduct `(VF, 𝒪)` is a
model of `TCVF` (`T` is polynomially bounded, hence power-bounded), and the base generated by
`𝕊 ∪ KΔ(𝔭)` has nontrivial `Γ` [Yin I, Hypothesis 4.1], so the hypotheses describe the situation in
which Yin I proves the results.

**(B) Import them from generalized Euler.** This needs:
1. a new dependency on generalized Euler's section 5 (`subDir = "section 5"`, same revision), which
   brings in its section 4 by path;
2. a build of generalized Euler's sections 4 and 5 at the pinned revision (about 800 modules);
3. the bridge from a model of `TKVF` to `CanonicalQEModel` that Section 2 sketched but did not build,
   with generalized Euler's cited inputs then entering as well;
4. translation between `RV0 O`-coordinates and points of `KΔ`, between generalized Euler's sorted
   definability over a sorted substructure and `CDefOn (S ∪ KΔ(𝔭))`, and between its prepared maps
   on `VF^n × RV^I` and special bijections on a polydisc with frozen coordinates.

**(C) Instantiate generalized Euler's abstract theorems with the language `L_TK`.** The abstract
theorems do not use anything about `T`. One would build `canonicalStructure` over the full language
of `M`, translate sorted formulas into `L_TK`-formulas, and prove `sat` and `immediate` for `TKVF`.
`immediate` (the unary type over a base is determined by the `rv(x - c)`) is not proved in Section 2
or in the paper. Not recommended.

Option (A) can later be replaced by (B) without changing any statement of Section 3.

## 4. Decisions

The author approved decisions S1–S6 as proposed below on 28 November 2026. Section 6 records how
they were carried out.

| | Question | Decision (as proposed and approved) |
| --- | --- | --- |
| **S1** | Yin I, Corollary 5.6 and Lemma 3.24 | Option (A): named cited hypotheses, formulated in our setting and listed in the README; (B) remains possible later. |
| **S2** | Representation of special bijections | Our own definitions (`rvPolydisc` with frozen coordinates, `Component`, `SpecialChain`), with `KΔ`-coordinates as points of `VF`. Reuse generalized Euler's `Contractible`, `DiscToDiscOn` and `openDisc` from its section 3, which is already a dependency. No new dependency. |
| **S3** | Regularization (Convention 3.1) | Each component appends `lg` of the coordinate it moves. Appending `lg` of the other coordinates only adds coordinates determined by the others, and changes no statement. |
| **S4** | Parameter base of Lemma 2.18 and of `CDef` | Section 3 needs the `K`-partition `p` definable over the parameters of the defining formula (Lemma 3.9), and `T_convex`-definability over a given base. Section 2's `lemma_2_18` states the definability of `p` over all of `VF`, and `CDef` uses all of `VF` as parameters. Decision: `T_convex`-definability over a base, `CDefOn`, is defined in Section 3. For Lemma 2.18, either Section 2 adds a based form of `lemma_2_18` (its proof seems to give it), or Section 3 proves one; a change to Section 2 needs the author's go-ahead. (In the end the proof of Lemma 3.9 uses no `K`-partition; Section 2's `lemma_2_18` now states `p` definable over the parameters of the formula.) |
| **S5** | The paragraph after Corollary 3.5 (`dim A = 0` ⇒ `A^♯` lies in `KΔ`) | A target, under the cited hypotheses of Remark 2.21 (a) in Section 2. The converse there is Remark 2.21 (c); decision D7 of Section 2 was later reversed and Section 2 proves it, so the second clause of the paragraph is now formalized too (`Cor35DimIff`). |
| **S6** | Saturation | An explicit hypothesis `IsSat M κ` with `κ` regular and larger than `|S| + |L| + ℵ₀`, as in Section 2. Theorem 3.8 changes the base to `𝕊⟨a⟩`, which stays small. |

## 5. Proof details that differ from the paper (statements unchanged)

- **Lemma 3.6.** The paper uses that `T(A_{i+1})` has dimension `0`. Within the polydisc `𝔮` of the
  proof, `T(A_{i+1}) ∩ 𝔮` is a single point: the focus `λ_{i+1}` is a function of the
  `KΔ`-coordinates, and these are constant on `(R̂_i ∘ T⁻¹)(𝔮)`. An `RV`-disc minus one point is
  neither empty, nor a point, nor the disc. No dimension theory is needed.
- **Compactness and gluing.** The paper appeals to compactness and glues special bijections without
  further detail. These steps are formalized once, as general lemmas: a compactness cover in a
  saturated model, schemes of special
  bijections given uniformly by formulas with parameters from `KΔ` of the polydisc, and gluing with
  padding by identities.

## 6. How the decisions were carried out

- **S2.** The representation is our own, as proposed: `rvPolydisc` with frozen coordinates, `SComp`
  components and chains (`GeoComp`, `IsComp`, `GeoValid`, `Valid`) instead of the names `Component`
  and `SpecialChain` of the proposal. generalized Euler's `Contractible`, `DiscToDiscOn` and
  `openDisc` were not reused: `rv`-contractibility is stated inline (and as `RvContr`), and the
  disc-to-disc property and open discs are `Dtdp` and `oDisc`, written with the signed valuation
  `vv`. generalized Euler writes discs with a valuation subring and its value group, and the
  translation between `vv` and that valuation is not built. `RvContr` is generalized Euler's
  `Contractible` read on the subtype of the domain (`rvContr_iff_contractible`, in `Reuse`).
- **S4.** `T_convex`-definability over a base is `CDefOn P` (`Definability`); Lemma 3.9 does not use
  a based form of Lemma 2.18 (see the README).
