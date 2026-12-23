# Section 1 · reuse survey and decisions

This survey was done on 30 November 2026, before the work. It was read-only: no sibling
repository and no other section of this project was edited, and nothing was downloaded or built.
The outcome is recorded in [TARGETS.md](TARGETS.md) and the README: every target is proved except
what the author left out. Sections 1–3 and 5 below are kept as the plan was written, with the
build notes of §5 brought up to date; the decisions of §4 are the author's.
[TARGETS.md](TARGETS.md) lists the claims of Section 1 and marks each prerequisite as imported,
bridged, cited or proved here.

## 1. What Section 1 needs from elsewhere

| Need | Used in | Where it is |
| --- | --- | --- |
| `Hypogenous`, `Epigenous`, `ExpLogLaws`, `Lexp`, `IsOMinimalOrderedFieldTheory`, `IsPolynomiallyBoundedTheory` | M1, M2 | Section 2, `Setting` (**import**) |
| `TKVFModel`, `SignedValuedData`, `expStructureOn` | M3 | Section 2, `TKVFModel`, `SignedValuedData` (**import**) |
| `power_scheme_of_rat` (the power scheme when `E = ℚ`) | M3 | Section 2, `PowerRemarks` (**import**) |
| `TKVFModel.isSatisfiable` | M4 | Section 2, `PrimeModel` (**import**) |
| `TKVFModel.flat_modelsTheory` | M5 | Section 2, `FlatModels` (**import**) |
| `models_TKVF_iff`, `hasOrderedFieldStructure_of_models_TKVF` | M6 | Section 2, `TKVFModels` (**import**) |
| `PowersMatchOrder`, `TCVFΓModel`, `exists_canonical_TCVF` | M1, P5 | Section 2, `TCVFGamma` (**import**, with its cited `TConvexQE`, `TCVFExpansionInputs`) |
| `eliminatesQuantifiers_TKVF`, `isComplete_TKVF`, `TKVF.substructure_models` | P16 | Section 2, `QECore`, `Completeness`, `Substructures` (**import**, with `TConvexQE`, `ResidualStep`, `ValuationalStep`) |
| `range_ac_div_vv` | P10 | Section 2, `SignedValuedData` (**import**) |
| Theorem 4.26: `Hyp4X.integralRingYin`, `groupEquivYin`, `ggkRingEquivYin` | P17 | Section 4, `MainYin`, `MainYinRing` (**import**, with Section 4's cited hypotheses) |
| `OrderedFieldTerms`, `InterpretsOrderedFieldTerms`, `NamedFieldPowers`, `IsOMinimal`, `IsTConvex`, `EliminatesQuantifiers` | throughout | generalized Euler, section 2 (**import**, through Section 2) |
| `RV`, `RV0`, `rv`, `rvLinearOrder`, `SignedValueGroup`, `signedValueQuotientEquiv` | P4, P5 | generalized Euler, section 2, `LeadingTerm`, `LeadingTermOrder`, `SignedValue` (**import**) |
| `ConvexHullOfElementarySubstructureIsTConvex` (vdD–L 1995, (2.7)) | M3, P3 | generalized Euler, section 2, `HahnCanonicalExample` (**cited** there; **import**) |
| `SaturatedExtension.IsSat`, `exists_extension` | M6, P17 | generalized Euler, section 2, `SaturatedElementaryExtension` (**import**) |
| `HasOrderDerivativeAt` | P11 | generalized Euler, section 2, `TorsorDerivative` (**import**) |
| Hahn series: field, `C`, `single`, `orderTop`, `leadingCoeff`, `addVal`, the lexicographic order and `IsStrictOrderedRing` | P2, P4, M3 | Mathlib, `RingTheory/HahnSeries/` (`Summable`, `Multiplication`, `Valuation`, `Lex`) (**import**) |
| `IsRealClosed`, `HenselianLocalRing` | P2.5 | Mathlib (definitions only; the Hahn field facts are not in Mathlib) |
| The ℚ-specific Hahn computations of Yin I, Example 2.10 | P2–P5 | generalized Euler, section 2, `HahnExample`, `HahnCanonicalExample`: proofs to be **generalized** from `HahnSeries ℚ ℝ` to `HahnSeries ℝ ℝ` (§2) |

No new dependency is needed. generalized Euler's section 2 is already available through
generalized Euler's section 3, which Section 2 requires (its section 3 requires its section 2 by
path inside the same clone). Section 2 already imports `Section2.*` modules this way.

## 2. generalized Euler, section 2: the Hahn example (Yin I, Example 2.10)

`HahnExample.lean` and `HahnCanonicalExample.lean` formalize Example 2.10 of Yin I for
`ℝ((t^ℚ)) = HahnSeries ℚ ℝ` (`RealRationalHahn`). This is the nearest existing work.

- **Reusable by generalization.** These proofs use nothing specific to `ℚ` beyond its being a
  linearly ordered field, and are to be redone for `HahnSeries ℝ ℝ` in Section 1:
  - the valuation ring (`mem_realRationalHahnRing_iff`);
  - `rv` and leading pairs (`hahn_rv_eq_iff_leading_pair`, `hahnRVEquiv`);
  - the residue field (`hahnConstantCoefficient`, `hahnResidueEquiv`, `hahnResidueEquiv_le_iff`);
  - the order (`hahnLinearOrder`, `hahnIsStrictOrderedRing`, `hahnRing_iff_between_real_constants`);
  - the order on `RV` (`hahn_rv_single_lt_iff`, which is exactly the corrected order of P4);
  - the elementary-extension packaging (`HahnAnalyticInterpretation`, `.models`, `.real_le`,
    `.constant_maximal`, `.tConvex`).

  In the event they were written afresh for `HahnSeries ℝ ℝ`, along the same lines: leading
  coordinates and the kernel of the leading-term map for `RV`, the constant coefficient for the
  residue field (here through Section 2's `resK`), the convex hull of `ℝ` for the valuation ring.
  The module docstrings of `HahnField`, `HahnRV` and `HahnRealClosed` name the generalized Euler
  result each part corresponds to.
- **Not reused: `RestrictedAnalyticHahnFacts`.** At v1.0.2 its field
  `universal : (L.completeTheory ℝ).IsUniversal` could not hold. Mathlib's `Theory.IsUniversal` asks
  every sentence of the theory to be universal, and a complete theory contains `∃x, x = x`. This
  was checked in Lean (`not_isUniversal_completeTheory`, axioms clean). So
  `existsUnique_restrictedAnalyticHahnExpansion` held vacuously. The headline
  `restrictedAnalyticHahn_canonicalModel` uses `HahnAnalyticInterpretation` instead and is not
  affected. This was reported to the author, and nothing there is edited from here; v1.0.4, the
  present pin, repairs the field. The same defect would make the intended `T` fail
  `Hypogenous.universal`; see decision S1.
- **The `TCVF`-model of P5.** Rather than port `restrictedAnalyticHahn_canonicalModel` and its
  ℚ-specific inputs, P5 applies Section 2's `exists_canonical_TCVF` to the proper `T`-convex pair
  `(𝕄, 𝒪)`, which the `TKVFModel` provides. The cited inputs are Section 2's (`TConvexQE`,
  `TCVFExpansionInputs`), already approved by the author.

## 3. Other siblings and Mathlib

- **Mathlib `HahnSeries`** (pinned revision):
  - `HahnSeries ℝ ℝ` is a field (`instField`);
  - `Lex (HahnSeries ℝ ℝ)` is a linear order and a strict ordered ring, positive exactly when the
    leading coefficient is (`leadingCoeff_pos_iff`), with `orderTop_abs` and
    `abs_lt_abs_of_orderTop_ofLex`;
  - the valuation is `addVal`, with `addVal_apply`, and `C` is the embedding of `ℝ`;
  - `powers` and `PowerSeries.heval` evaluate single-variable power series at elements of
    positive order. The multivariate evaluation is a TODO in Mathlib, which is one reason not to
    build the natural interpretation (S2).

  Real closedness and henselianity of Hahn fields are not in Mathlib.
- **ACVF-QE** `Proofs/ACVFModelExistence.lean`: models of ACVF from an abstract algebraically
  closed valued field (`exists_model_ACVF`). Only the pattern applies: a model by a valued field
  with given data, then `Theory.Model`. Not a dependency.
- **diamond integral**, `section 8` (`JetSeries`, `PuiseuxUniformizer`, …): Puiseux series
  `ℂ((t^ℚ))` for ACVF. Its `rvOfField_eq_iff` is the analogue of `hahn_rv_eq_iff_leading_pair`.
  Not a dependency.
- **Pins.** generalized Euler was pinned at v1.0.2 (`1a631ea`) when this survey was written. On
  the author's instruction of 30 November 2026 the pin was moved to v1.0.4 (`fc88d5f`), together
  with Sections 2–4. v1.0.4 repairs `RestrictedAnalyticHahnFacts.universal` (the misreading of
  DMM94, Thm. 2.14, described in §2) and the Macpherson–Marker–Steinhorn statements without
  density. Neither is reached from Sections 1–4. Mathlib and the toolchain are unchanged. On
  22 December 2026 the pin moved to `12da2d7`, and hilbert-mathlib became a dependency
  (`section 2/REUSE.md`, D3).

## 4. Decisions (settled by the author on 30 November 2026)

**S1. The intended `T` and `T_exp` are universal axiomatizations** (approved). In Lean:
- `T` is the set of universal `L_an^D`-sentences true in `ℝ_an^D`;
- `T_exp` is the set of universal `L_an^D ∪ {exp, log}`-sentences true in `(ℝ_an^D, exp, log)`.

`Hypogenous.universal` and `Epigenous.universal` are syntactic, and no complete theory satisfies
them. DMM94's universal axiomatization is the cited input behind `complete`. The README's line on
`T` is corrected accordingly; the model does not change.

**S2. The `L_an^D`-structure on `ℝ((t^ℝ))` is cited, not constructed** (approved). The hypothesis
`HahnExpansion` asks for an `L`-structure on `𝕄` that interprets the ordered-field terms as the
Hahn operations and order, together with an elementary embedding `ℝ ↪ₑ 𝕄` equal to `C`
(vdD–S, Cor. 10.3; for `T_an`, DMM94, Cor. 2.11). The natural interpretation by Taylor expansion
(P2.6) is not formalized unless the author asks for it.

**S3. The field of exponents is `ℚ`** (the author's decision, 30 November 2026). In Section 1
the field of exponents is `ℚ`. Section 1 formalizes the example for hypogenous `T` with field of
exponents `ℚ`, and in particular for `T_an^D`. Statements about a general hypogenous `T` are stated
with `Hypogenous T ℚ`: M3's `hahnTKVFModel`, S7's `HypogenousPaper.toHypogenous` and the generic
part of `HahnVF`. The special expansion for a field of exponents larger than `ℚ`, from the
paragraph after Definition 2.2 (Kaplansky, the Wilkie inequality, vdD–S Lemma 10.2), is not
formalized. For `E = ℚ` the power scheme is automatic (`power_scheme_of_rat`).

**S4. `T`-convexity of `𝒪`** is cited: van den Dries–Lewenberg 1995, (2.7), through generalized
Euler's `ConvexHullOfElementarySubstructureIsTConvex` (the author: citing van den Dries is
enough).

**S5. Saturation and the base for Section 4** (approved, amended). `𝕌` is a `κ`-saturated
elementary extension of `𝕄` with `κ = (#𝕄 + #L_TK)⁺` (`kappaHahn`), and `S = 𝕄`. Then `#S < κ` and
`#(L_TK symbols) < κ`, as `Hyp4`/`Hyp4X` ask. `𝕄`-definable sets and `𝕄`-definable bijections of
`𝕌` correspond to definable sets and definable bijections of `𝕄` (proved: `Definable`, `HahnVF`),
so that P17 is the diagram for the paper's `VF_*` (proved: `highlight_2_hahn`).

**S6. Not formalized** (approved):
- the closing Remark (weak o-minimality, dp-minimality);
- "`exp` cannot be extended to a total function on `ℝ((t^ℝ))`" (Kuhlmann–Kuhlmann–Shelah 1997;
  unused);
- the "ample supply" of epigenous theories (vdD–S, Thm. B);
- the natural interpretation (S2).

Henselianity of `𝒪` (P2.5) is derived from real closedness, which is proved, and the cited
theorem "a convex valuation ring of a real closed field is henselian" (Engler–Prestel,
Thm. 4.3.7).

**S7. The paper's definition of "hypogenous"** as `HypogenousPaper`, with the lemma that it gives
Section 2's `Hypogenous` (approved: after the main goal, low priority).

**S8. Sources** (approved). Citations come from the paper's bibliography wherever it covers the
need: van den Dries 1997 (*T-convexity and tame extensions II*), van den Dries 1998 (*Tame
topology*), van den Dries–Lewenberg 1995, DMM94, van den Dries–Speissegger 2000, Kaplansky 1942,
Marker–Steinhorn 1994, Miller 1994 (*Expansions of the real field with power functions*), and Yin's
papers. Outside it, and approved where the list does not cover the need:
- Knight–Pillay–Steinhorn 1986 (o-minimality passes to all models of the theory), since added to
  the paper's bibliography together with van den Dries 1986, when the paper's sources for `T_an`
  were corrected with the author's approval on 30 November 2026;
- Engler–Prestel (S6).

Sources for o-minimality and polynomial boundedness (the author's decision, 30 November 2026):
o-minimality of `ℝ_an` and of its models is cited from van den Dries–Lewenberg 1995, Introduction,
Example 2, with Knight–Pillay–Steinhorn 1986; polynomial boundedness from van den Dries–Lewenberg
1995, Remark 4.3(2) with Prop. 4.2. DMM94 is not cited for either property, and Miller 1996 is not
needed.

The DMM94 numbers were checked against the paper on 30 November 2026: Cor. 2.11 (the Hahn field),
Thm. 2.14 and the paragraph after it (the axiomatization of `T_an`, universal in `L_an^D`; QE from
Denef–van den Dries 1988, §4), Cor. 2.15 (definable functions are piecewise given by
`L_an^D`-terms), Cors. 4.5 and 4.6 (QE, completeness and universal axiomatization of `T_an(exp)`
in `L_an(exp, log)`), Cor. 5.13 (`(ℝ_an, exp)` is o-minimal). DMM94 does not prove that `ℝ_an` is
o-minimal or polynomially bounded.

## 5. The package and the build

- `section 1/lakefile.toml`: the package `pseudo_exp_section1`, which requires
  `pseudo_exp_section4` by path `../section 4`; the library `PseudoExpSection1`. `lean-toolchain`
  is `v4.35.0`, copied from Section 4; the Mathlib pin comes through Section 2, unchanged.
- **Local setup without downloads** (approved).
  - `section 1/.lake/packages`: an APFS clone (`cp -c -R`) of `section 2/.lake/packages`, which
    already holds Mathlib, generalized Euler and their dependencies at the pinned revisions.
  - `lake-manifest.json`: written from Section 4's, with the paths rebased, so `lake update` is
    not run.
- **What a build compiles.** Path dependencies build in their own folders (`section N/.lake/build`,
  ignored by git); no tracked file of another section changes.
  - Steps 1–4 of TARGETS import Section 2 only, whose build is present, so they compile Section 1's
    own modules.
  - P17 imports Section 4. Its first build compiled Section 4 in place (`section 4/.lake/build`),
    as approved.
- **CI.** The workflow builds Section 1 and runs the axiom audit on it now that its lakefile is
  tracked and pushed.
- **Size.** Estimated in the plan at about 8,000 lines for all targets; the library has about 5,800.
