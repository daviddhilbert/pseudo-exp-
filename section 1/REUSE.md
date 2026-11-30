# Section 1 · reuse survey and decisions to make

This survey was done on 30 November 2026. It was read-only: no sibling repository and no other
section of this project was edited, and nothing was downloaded or built.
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

  They are copied and adapted (same author, Apache 2.0), with the source recorded in each module.
- **Not reused: `RestrictedAnalyticHahnFacts`.** Its field
  `universal : (L.completeTheory ℝ).IsUniversal` cannot hold. Mathlib's `Theory.IsUniversal` asks
  every sentence of the theory to be universal, and a complete theory contains `∃x, x = x`. This
  was checked in Lean (`not_isUniversal_completeTheory`, axioms clean). So
  `existsUnique_restrictedAnalyticHahnExpansion` holds vacuously. The headline
  `restrictedAnalyticHahn_canonicalModel` uses `HahnAnalyticInterpretation` instead and is not
  affected. This is worth an erratum in generalized Euler; it is reported to the author, and
  nothing there is edited from here. The same defect would make the intended `T` fail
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
- **Pins.** generalized Euler is pinned at v1.0.2 (`1a631ea`). Upstream has v1.0.3 (`4347d96`,
  30 November 2026). It adds errata and an example, `OMinimalFieldTheoryExample`, and repairs the
  unused `IsPowerBoundedTheory`. No theorem changes, and nothing Section 1 uses changed. **No
  reason to move the pin.** Its errata (the pre-v1.0.0 order predicates, `IsPowerBoundedTheory`)
  do not affect anything listed above. `OMinimalFieldTheoryExample` is a useful template for the
  language of M1, but it is not available at the pin, and it is not needed.

## 4. Decisions to make (proposed)

**S1. The intended `T` and `T_exp` are universal axiomatizations.** In Lean:
- `T` is the set of universal `L_an^D`-sentences true in `ℝ_an^D`, not `Th(ℝ_an)`;
- `T_exp` is the set of universal `L_an^D ∪ {exp, log}`-sentences true in `(ℝ_an^D, exp, log)`.

Reason: `Hypogenous.universal` and `Epigenous.universal` are syntactic, and no complete theory
satisfies them. The paper asks `T` to be universally axiomatized, so this is the precise reading.
The cited DMM94 result (universal axiomatizability) becomes the input for `complete`. The README's
line `T = Th(ℝ_an)` is read this way; the model itself does not change. *Recommended.*

**S2. The `L_an^D`-structure on `ℝ((t^ℝ))` is cited, not constructed.** The hypothesis
`HahnExpansion` asks for an `L`-structure on `𝕄` that interprets the ordered-field terms as the
Hahn operations and order, together with an elementary embedding `ℝ ↪ₑ 𝕄` equal to `C`. This is
how the paper itself proceeds for a general hypogenous `T`: it cites vdD–S, Cor. 10.3, and fixes
such an expansion. The text of vdD–S (§10: Lemma 10.2, Cor. 10.3, Prop. 10.4) was read for this.

The natural interpretation by Taylor expansion at standard parts (P2.6) would need multivariate
summable families in Hahn series, which Mathlib lacks, and it would still need DMM94, Cor. 2.11
cited for elementarity. It is left out unless the author asks for it. *Recommended.*

**S3. Only `E = ℚ`.** The intended `T_an^D` has `E = ℚ`, and then the power scheme is automatic
(`power_scheme_of_rat`). The special expansion for `ℰ ≠ ℚ` (the paragraph after Definition 2.2)
is a proof plan checked by hand only. It would cite Kaplansky's embedding theorem, the Wilkie
inequality and vdD–S, Lemma 10.2. It is optional. *Recommended: not now.*

**S4. `T`-convexity of `𝒪`** has two routes:
- (a) cite vdD–L (2.7) through generalized Euler's existing
  `ConvexHullOfElementarySubstructureIsTConvex`;
- (b) prove the case of elementary extensions of `ℝ` directly. A continuous `∅`-definable `f`
  is bounded on `[-r, r]` in `ℝ` by compactness, and the bound transfers by elementarity. This
  is roughly 200 lines and removes one cited input from the model witness.

*Recommended: (a) first, (b) afterwards if the author wants the witness with fewer citations.*

**S5. Saturation and the base for Section 4.** Use `𝕌`, a `κ`-saturated elementary extension of
`𝕄` with `κ = (2^ℵ₀)⁺`, and `S = 𝕄`. Then `#S < κ` and `#(L_TK symbols) < κ`, as `Hyp4`/`Hyp4X`
ask. With this base, `S`-definable sets of `𝕌` are the definable sets of `𝕄`, which is the
paper's `VF_*`. Proving that correspondence is optional. *Recommended.*

**S6. Not formalized**, unless the author asks:
- the closing Remark (weak o-minimality, dp-minimality);
- "`exp` cannot be extended to a total function on `ℝ((t^ℝ))`" (Kuhlmann–Kuhlmann–Shelah 1997;
  unused);
- the "ample supply" of epigenous theories (vdD–S, Thm. B);
- the natural interpretation (S2).

Henselianity of `𝒪` (P2.5) is stated "well known" and used nowhere else. It is derived from real
closedness, which is proved, and the general theorem "a convex valuation ring of a real closed
field is henselian" (Engler–Prestel, Thm. 4.3.7), which is cited.

**S7. The paper's definition of "hypogenous"** (with "extends `T_an`" and "`ℝ ⊨ T`") as
`HypogenousPaper`, and the lemma that it gives Section 2's `Hypogenous`. Section 2's `Setting`
announces this lemma for Section 1. The lemma needs the data that Section 2 adds:
- a functional language;
- an inverse term (not available from the paper's definition alone);
- `E` with `graph`.

*Recommended: after the main goal; low priority.*

**S8. Cited sources outside van den Dries.** The author's standing rule admits van den Dries's
results. These also enter and need approval:
- Knight–Pillay–Steinhorn 1986 (o-minimality passes to all models of the theory);
- Miller 1994 (the field of exponents of `ℝ_an` is `ℚ`; it also follows from DMM94's Puiseux
  expansions);
- Miller 1996 (growth dichotomy, for polynomial boundedness of all models);
- Engler–Prestel (S6).

The numbering of DMM94 (Cor. 2.11; the universal axiomatizations and QE of `T_an` in `L_an^D` and
of `T_an(exp, log)`) has not been checked against the paper yet. generalized Euler cites
"Corollary 2.11 and Theorem 2.14". The numbers are fixed in the README once checked.

## 5. The package and the build

- `section 1/lakefile.toml`: the package `pseudo_exp_section1`, which requires
  `pseudo_exp_section4` by path `../section 4`; the library `PseudoExpSection1`. `lean-toolchain`
  is `v4.35.0`, copied from Section 4; the Mathlib pin comes through Section 2, unchanged.
- **Local setup without downloads.**
  - `section 1/.lake/packages`: an APFS clone (`cp -c -R`) of `section 2/.lake/packages`, which
    already holds Mathlib, generalized Euler and their dependencies at the pinned revisions.
  - `lake-manifest.json`: written from Section 4's, with the paths rebased, so `lake update` is
    not run.
- **What a build compiles.** Path dependencies build in their own folders (`section N/.lake/build`,
  ignored by git); no tracked file of another section changes.
  - Steps 1–4 of TARGETS import Section 2 only, whose build is present, so they compile Section 1's
    own modules.
  - P17 imports Section 4, which has no local build yet (`section 4/.lake` is absent), so the
    first build of P17 compiles Section 4 (CI builds it in about 7 minutes).
- **CI.** The workflow finds the new lakefile once it is tracked and pushed. The Section 1 job
  builds Sections 2–4 and Section 1 from scratch: about the Section 4 job (7 minutes on 30 November
  2026) plus Section 1, far below the 150-minute timeout.
- **Size.** M1–M5 (the main goal): about 3,000–4,000 lines. All targets: about 8,000.
