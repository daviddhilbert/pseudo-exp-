# Section 2 · reuse survey and dependency recommendation

This survey was done on 28 November 2026 and is read-only: nothing was built or downloaded, and
no sibling repository was edited. [TARGETS.md](TARGETS.md) says, item by item, what is imported,
what is bridged, what is cited and what is proved here.

## 1. What the sibling projects offer for Section 2

### generalized Euler (Yin I, arXiv:1509.07695)

It is the only sibling project in the T-convex setting. It is on GitHub as
`daviddhilbert/generalized-Euler` and has four packages, `generalized_euler_section2`–`5`. Each
requires the previous one by path. They use the same Lean and Mathlib pins as this project and
the module system. They contain no `sorry` and no `axiom`, and every cited input is an explicit
hypothesis listed in their READMEs.

**Usable as is.** These are one-sorted, or valued-field level without the sorted syntax:

| Need here | Declarations |
| --- | --- |
| Hypotheses on `T` | `EliminatesQuantifiers`, Mathlib `Theory.IsUniversal`, `IsOMinimalFieldTheory` (not used; corrected at v1.0.2 to tie the order to `L`, and then it implies the predicate used here, `isOMinimalOrderedFieldTheory_of_isOMinimalFieldTheory`; see the README), `IsPowerBoundedTheory` (not used; tied to the order named by `L` at v1.0.3), `OrderedFieldTerms` / `InterpretsOrderedFieldTerms` (field operations as `L`-terms, with order as the one relation) |
| Field of exponents | `NamedFieldPowers` (powers given by `graph : E → L.Formula (Fin 2)`), `AgreesWithFieldPower`, `existsUnique_leadingTermPowerFamily`, `RVVectorSpace.unsignedValueModule` |
| T-convexity, RV, residue field | `convexLanguage` (= `L.sum ringPredicateLanguage`), `IsTConvex`, `RV0`, `Residue`, `canonicalStructure`, `SignedValue` |
| Consequences of QE | `elementaryEmbeddingOfQE`, `partialElementaryOfQE` |
| Universal theory with QE: terms and dcl | `exists_term_of_uniquely_definable`, `mem_termClosure_iff_definable_singleton`, `termClosure_exchange` |
| Saturated models | `SaturatedExtension.exists_saturated_homogeneous_extension`: κ-saturated, strongly homogeneous elementary extensions for any regular κ, in any universe; elementary chains through `DirectLimit` |
| One-generator extensions of `T_convex`-embeddings | `FieldTypeLift.exists_simpleFieldLift_of_QE`, `PrescribedLift`, `PrescribedRVStep.exists_fixedRVExtension_*`, `RelativeValueSubspace` |
| Section `Γ → RV` and splitting | `RVValueSection`, `RVSplitCoordinates.coordinates`, `ValueSplitting` |
| `dim_VF`, `dim_RV` | `vfDimension`, `projectionDimensionWithBot`, `vfDimension_eq_max_fiber_rank` |
| Yin I, Lemma 3.28 and Cor. 3.16 (section 3) | `Contraction.Contractible`, `DefinableContraction.definable_almost_contraction`, `DiscPartitionFormula.partition_polydisc_images` |
| Cited inputs, as hypothesis structures | `ConvexTheoryFacts` (vdD–L Thm. 3.10, Cor. 3.13), `TConvexResidueModel`, `ResidueSectionsOnElementaryPullbacks`, `OneGeneratorWilkieBounds` (vdD 1997, Cor. 5.6), `HasInducedResidueDefinability` (vdD 1997, Thm. A) |

**Not usable directly.** generalized Euler's many-sorted syntax (`SortedSyntax`, `SortedQE`,
`Tagged*`) and its quantifier elimination theorem (`exists_qf_equivalent_of_proper_tconvex_inputs`)
are hard-coded to the sorts `vf`, `rv` and to the signature "`L_T` on `VF`, `L_T` and powers on
`RV`".
- A `Γ`-sort, or the symbols `K`, `ac`, `π`, `exp`, `log`, cannot be added without new sort and
  symbol types.
- Adding them to `L` by `Language.sum` would wrongly make them `L_T`-symbols, which would also be
  copied to `RV` and fall under the hypotheses on `T`.

So `TCVF^♭` needs its own proof of quantifier elimination. That proof reuses generalized Euler's
ingredients, not its theorem, which is also what the paper does.

**Revision.** Several of the declarations above are absent at revision `1c96cfe3` (26 Nov 2026):
`SaturatedElementaryExtension` (all of it), `TConvexResidueModel`, `OneGeneratorWilkieBounds`,
`ResidueSectionsOnElementaryPullbacks` and `mem_termClosure_iff_definable_singleton`. They are all
present at revision `b2682573` (28 Nov 2026), the pinned revision until 30 November 2026, and at
releases v1.0.2 (commit `1a631ea`) and v1.0.4 (commit `fc88d5f`), pinned in turn on 30 November
2026; v1.0.4 was the pinned revision until 22 December 2026, when the pin moved to
commit `12da2d7`, which has the same declarations (see D3).

### hilbert-mathlib and the ACVF projects

- **hilbert-mathlib** has a generic Shoenfield test, `CountableQECriterion.hasQEb_of_saturatedExtension`
  and `fullQE_of_saturatedExtension`, together with ℵ₁-saturated extensions and back-and-forth.
  All of these are for `Language.{0,0}` with countably many symbols. `L_T` extends `L_an`, which
  has a symbol for every restricted analytic function, so it is uncountable. **These tools do not
  apply.** Its Johnson prime-model criterion is not needed here.
- **ACVF-QE and special-transformations** have angular component maps into the residue field
  (`AngularComponent.Data`) and Denef–Pas QE. They are a template only: here `ac` maps into a
  lifted subfield `K ⊆ VF`.
- **integration-in-ACVF, diamond integral, Fubini theorems and Fourier ACVF** contain no
  cross-section `π`, no `sn`/`lg`, no syntactic complexity function, no o-minimality, no `exp` and
  no Marker–Steinhorn.
- **Nothing anywhere** proves:
  - completeness from QE plus a prime model;
  - "definable functions are piecewise terms" (DMM 1994, Cor. 2.15) in uniform form;
  - stable embeddedness of an o-minimal predicate;
  - Marker–Steinhorn;
  - van den Dries 1997, Prop. 5.8.

## 2. Recommendation (adopted)

**Reuse generalized Euler and build the new language here. Do not depend on hilbert-mathlib or on
the ACVF projects.** (The part on hilbert-mathlib was reversed by the author on 22 December 2026;
see D3.) In more detail:

1. **Dependency** (approved, D3). generalized Euler is required by `git` at release v1.0.4, commit
   `fc88d5f` (at revision `b2682573` until 30 November 2026, then briefly at release v1.0.2,
   commit `1a631ea`),
   with `subDir = "section 3"`. This brings in its section 2 through the path requirement inside
   the same clone, so there is only one copy of `generalized_euler_section2`. The plan was to use
   generalized Euler's section 2 throughout, and its section 3 for Proposition 2.9 (Lemma 3.28)
   and Lemma 2.20 (Cor. 3.16). As built, Section 2 imports only modules of generalized Euler's
   section 2 (`Section2.*`): Lemma 3.28 enters as the cited `Lemma328` (the author's decision of
   30 November 2026), and Cor. 3.16 is not used, since the discs in the proof of (\*) are chosen
   by saturation (see the README; the paper was corrected to argue the same way, with the author's
   approval of 30 November 2026). The requirement on the section 3 package is kept; it changes
   nothing that Section 2 imports.
2. **Interface for `T`.** generalized Euler's interface is adopted directly:
   `EliminatesQuantifiers`, `OrderedFieldTerms`, `NamedFieldPowers`, and the others.
3. **Language architecture.** Use the same semantic core for both theorems.
   - The embedding-extension theorem is proved once, for presented models: a `T`-model `VF` with
     `O`, `K`, `Γ₀`, `ac`, `π`, `exp` and `log` as functions.
   - Theorem 2.5 follows from it by a sorted Shoenfield test for `L_TΓ^♭`.
   - Theorem 2.13 follows by a one-sorted Shoenfield test for `L_TK` together with the
     interpretation `M ↦ M^♭`, as in the paper.
   - The one-sorted test is written here for an arbitrary Mathlib language. generalized Euler's
     `SortedQE.exists_qf_equivalent` is the template, and its `SaturatedExtension` supplies the
     saturated models.
4. **Build afresh**, the alternative, would duplicate about 50,000 lines of generalized Euler's
   sections 2–3 that are already checked: T-convex embedding steps, dimension, and Lemma 3.28 with
   its supporting results. Or it would turn Yin I's Lemma 3.28 and Cor. 3.16 into cited hypotheses
   here, although they are already formalized. **Not recommended.**

## 3. Decisions

On 28 November 2026 the author approved the dependency on generalized Euler (D3) and left the
other decisions to the formalization's judgement. They are settled as follows.

| | Question | Decision |
| --- | --- | --- |
| **D1** | How to formalize "hypogenous" | A structure holding exactly the properties Section 2 uses: complete, universal, QE, o-minimal, polynomially bounded, functional language, and the field of exponents with its power formulas. Every Section 2 theorem is stated for it. The full definition, with `T_an` and the `T`-model `ℝ`, is added with Section 1 together with the lemma "full ⇒ used". The theorems carry fewer hypotheses than the paper's, never more. |
| **D2** | How to formalize `T_exp` | An `L_exp`-theory extending `T`, epigenous (complete, universal, QE, o-minimal), whose models satisfy: `exp` is an ordered-group isomorphism `(K, +) → (K⁺, ·)`, `log` is its inverse on `K⁺`, and `log x = 0` for `x ≤ 0`. The paper leaves `log` on `x ≤ 0` open; the choice affects no result. |
| **D3** | Dependency | Approved by the author. generalized Euler at revision `b2682573`, required with `subDir = "section 3"`; its section 2 comes through the path requirement inside the same clone. No hilbert-mathlib. **Pin moved on 30 November 2026** (author's instruction) to release v1.0.2, commit `1a631ea`: it corrects `IsOMinimalFieldTheory` and `ResidueSectionsOnElementaryPullbacks`, which at `b2682573` quantify over field orders not tied to the language, so that no theory satisfies them. Same Mathlib revision and toolchain; no Section 2 statement changed. **Moved again on 30 November 2026** (author's instruction) to release v1.0.4, commit `fc88d5f`: it repairs `MMSBijectionDimension`, `MMSFiniteUnionDimension` and `MMSRankDimension`, which lacked a density premise, and `RestrictedAnalyticHahnFacts.universal`, which had no instances up to v1.0.3, and it removes the unused `exists_qf_equivalent_of_canonical_representative_step`. No declaration of Sections 1–4 reaches any of these (checked over statements, definition bodies and constructors). Same Mathlib revision and toolchain; no Section 2 statement changed. **"No hilbert-mathlib" reversed by the author on 22 December 2026.** The survey's reason stands: its quantifier-elimination tools need countable languages and are still not used. The dependency is for shared ownership of generic code: six modules written here (`Universal` of Section 1, `Relativize` of Section 2, `DimEuler`, `GradedAlg`, `Groupification` and `GroupRing` of Section 4) were extracted to hilbert-mathlib, and the files here import them, with names and types unchanged. generalized Euler did the same with seven modules of its section 2, so its pin moves to commit `12da2d7`, which differs from v1.0.4 in Lean only by that; both use hilbert-mathlib at commit `cc6cace`. Same Mathlib revision and toolchain. |
| **D4** | Build | generalized Euler and Mathlib are set up from copies of builds already made at the same revisions, so nothing is rebuilt that is already built. |
| **D5** | The expansion of `ℝ((t^ℝ))` satisfying the power scheme (paragraph after Definition 2.2) | Formalized with Section 1 and the Hahn field. **Superseded on 30 November 2026** by Section 1's decision S3 (the author's): the field of exponents is `ℚ`, so the power scheme follows from the other axioms (`power_scheme_of_rat`), and the expansion for a field of exponents larger than `ℚ` is not formalized. |
| **D6** | Universality (Remark 2.3, last sentence; the claim after Definition 2.11) | Formalized as "every substructure of a model is a model", which is what the proofs use. |
| **D7** | Remark 2.21 (b) and the direction "`dim = 0` ⇒ definably bijective to a set in `K`" in (c), which the paper does not prove | Recorded as open and not scheduled. Remark 2.21 (a) and (d) are targets. They are revisited if a later section needs (b) or (c). **Reversed by the author on 29 November 2026**, since Section 4 needs them: (b), (c) and the behaviour of `dim` are proved (README, modules `DimensionRank`, `DimensionTheory`, `DimensionUpper`). |
| **D8** | Results of van den Dries | Decided by the author on 28 November 2026: any work by van den Dries, including joint work (van den Dries–Lewenberg, van den Dries–Macintyre–Marker, van den Dries–Speissegger), may be taken as given. Such results enter as named cited hypotheses. |
