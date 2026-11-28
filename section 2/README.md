# Section 2 · Quantifier elimination

Lean 4 formalization of Section 2 of the paper, in progress. Run the following from this
directory.

```sh
lake build
```

The package uses the Lean and Mathlib revisions of the sibling projects. Import
`PseudoExpSection2` for the public declarations.

## Status

[TARGETS.md](TARGETS.md) lists every numbered item with its intended Lean statement and its
prerequisites. [REUSE.md](REUSE.md) holds the reuse survey and the decisions D1–D7, all settled on
28 November 2026.

The package requires generalized Euler (sections 2 and 3) at revision `b2682573`.

### Proved

Each result below compiles without `sorry`, and `#print axioms` shows only `propext`,
`Classical.choice` and `Quot.sound`. They are stated for `SignedValuedData M`, which consists of
the axioms (Ax. 2)–(Ax. 4) of Definition 2.11, without the power scheme, on an ordered field `M`.
They use no other axiom.

| Manuscript | Lean (`PseudoExp.Section2.SignedValuedData`) | Module |
| --- | --- | --- |
| Remark 2.3: `vv` is onto `K^×`, `VF` is nontrivially valued | `vv_surjOn`, `exists_abs_vv_ne_one` | `SignedValuedData` |
| Paragraph after Remark 2.3: `ac(VF⁺) = K⁺`; `ac a`, `vv a` have the same sign | `pos_ac_iff`, `sign_ac_eq_sign_vv` | `SignedValuedData` |
| Remark 2.12: the equalizer `π(K^×)·(1 + 𝔪)`; the quotients `ac x / vv x` form `K⁺` (coequalizer `sgn`) | `equalizer_eq`, `range_ac_div_vv` | `SignedValuedData` |
| Remark 2.17: `K(x) ↔ ac x = x` | `mem_K_iff_ac_eq` | `SignedValuedData` |
| Before Remark 2.4: `π` induces `RV ≅ Γ ⊕ 𝕜⁺`, as `RV ≃* K^× × K⁺`, `rv(x) ↦ (vv x, ac x / vv x)` | `rvSplitting`, `rvSplitting_mk`, `ker_rvCoords` | `RVSplitting` |
| Notation 2.16, for `dcl_K(A) = K`: `lg(VF) = KΔ`, `lg a = a ↔ a ∈ KΔ`, `rv(lg a) = rv a`, `av : KΔ → Λ₀` bijective, `sn` unique | `range_lg`, `lg_eq_self_iff`, `abs_vv_lg_div_sub_one_lt`, `bijOn_av`, `existsUnique_sn` | `KDelta` |

The ultrametric inequality is derived from monotonicity of the signed valuation
(`abs_vv_add_le`). The paragraph after Remark 2.3 is proved through the decomposition
`x = π(vv x) · u` with `vv u = 1`. The paper proves it with squares, which would need real
closedness.

### Definitions in place

| Manuscript | Lean (`PseudoExp.Section2`) | Module |
| --- | --- | --- |
| Section 2, setting (D1): hypogenous `T`, field of exponents `E` | `Hypogenous`, `IsPolynomiallyBoundedTheory` | `Setting` |
| Section 2, setting (D2): epigenous `T_exp`, `L_exp` | `Epigenous`, `Lexp`, `ExpLogLaws` | `Setting` |
| Definition 2.10: the language `L_TK` | `LTK`, `tkExtra`, `expToTK` | `LanguageTK` |
| Definition 2.11: the theory `TKVF`, as first-order sentences | `TKVF` (with `closedAx`, `singleAx`, `relTexpAx`, `tconvexAx`, `powerAx`) | `TKVFTheory` |
| Definition 2.11, semantic form: a model of `TKVF` given by its data | `TKVFModel` (extends `SignedValuedData`) | `TKVFModel` |

### Proved about `TKVF`

Each result below compiles without `sorry`, and `#print axioms` shows only `propext`,
`Classical.choice` and `Quot.sound`.

| Manuscript | Lean (`PseudoExp.Section2`) | Module |
| --- | --- | --- |
| Definition 2.11: the models of the sentences `TKVF` are exactly the `TKVFModel`s | `models_TKVF_iff`, `TKVFModel.models_TKVF`, `hasOrderedFieldStructure_of_models_TKVF` | `TKVFModels` |
| Claim after Definition 2.11 (D6): every substructure of a model of `TKVF` is a model | `TKVF.substructure_models` | `Substructures` |
| (Ax. 2): the valuation ring `𝒪 = {x \| \|vv x\| ≤ 1}` is proper and order convex | `valuationSubring_ne_top`, `ordConnected_valuationSubring` | `TKVFModel`, `TKVFModels` |
| Remark 2.3: `K` is an elementary `L_T`-substructure of `VF` | `TKVFModel.kSubstructure_isElementary` | `KResidue` |
| Remark 2.3: `𝒪 = K + 𝔪`, and `𝒪` is the convex hull of `K` | `exists_mem_K_abs_vv_sub_lt`, `valuationSubring_eq_convexHull` | `KResidue` |
| Remark 2.3: `res` restricted to `K` is a ring isomorphism onto `𝒪/𝔪` | `bijective_residue_K`, `resK` | `KResidue` |
| Lemma 2.7: the trace on `K^m` of a quantifier-free formula of `L_T + K`, with parameters from `VF`, is `L_T(K)`-definable in `K`; it assumes the cited Marker–Steinhorn theorem | `TKVFModel.lemma_2_7` (with `MarkerSteinhornTame`) | `KTraces` |
| Proof of Lemma 2.7: `K` is tame in `VF` (standard parts exist) | `isTameIn_K` | `KTraces` |
| Lemma 2.8: the trace on `K^m` of a quantifier-free formula of `L_T + K + exp + log`, with parameters from `VF`, is `L_exp(K)`-definable in `K`; it assumes the cited Marker–Steinhorn theorem | `TKVFModel.lemma_2_8` | `ExpTraces` |
| Proof of Lemma 2.8: every term of `L_T + K + exp + log` is, on `K^m`, an `L_T`-term at `(x, g(x))` with `g` `L_exp(K)`-definable | `nonempty_termDecomp`, `definable_eval`, `defFun_snoc` | `ExpTraces` |

### The quantifier-elimination core (in progress)

| Manuscript | Lean (`PseudoExp.Section2`) | Module |
| --- | --- | --- |
| Proof of Theorem 2.5, last paragraph (in `TKVF`): if a substructure contains `K(N)`, every embedding of it into a saturated model extends to `N`; assumes the cited QE of `T_convex` | `extension_of_K_subset` (with `TConvexQE`) | `QEFinalStage` |
| Its algebraic core: a map preserving the valuation ring and agreeing with `π` on `K` preserves `vv`, `ac`, `K`, `π` | `preserves_of_finalStageMap` | `FinalStage` |
| Saturation passes to the `T_convex`-reduct | `isSat_convex_of_isSat`, `realize_convexToTK` | `ConvexTranslation` |

Still open: the stages that add new points of `K` (the first two paragraphs of the proof of
Theorem 2.5). They need the Wilkie inequality and the one-generator `T_convex` extensions; see the
hand-over.

### General model theory

| Use in the paper | Lean (`PseudoExp.Section2`) | Module |
| --- | --- | --- |
| The Shoenfield test, used for Theorems 2.5 and 2.13: if embeddings of substructures into sufficiently saturated models extend, the theory eliminates quantifiers | `eliminatesQuantifiers_of_extension` (with `HasExtensionProperty`) | `Shoenfield` |
| Quantifier-free types determine types under the extension property | `realize_iff_of_sameQFType` | `Shoenfield` |
| Compactness: a formula determined by quantifier-free types is equivalent to a quantifier-free one | `exists_qf_equivalent_of_determined` | `Shoenfield` |
| The converse of the Shoenfield test: quantifier elimination gives the extension property, used for `T_convex` and `T_exp` in the QE core | `hasExtensionProperty_of_eliminatesQuantifiers` | `ExtensionFromQE` |
| Relativization of sentences to a predicate | `relativizeMap`, `model_relativizeMap_iff` | `Relativize` |
| Corollary 2.15, general form: if substructures of models are models and the theory eliminates quantifiers, a parameter-free definable function is given piecewise by finitely many terms | `exists_terms_cover` | `PiecewiseTerms` |
| Corollary 2.15, second sentence, pointwise: an element uniquely defined over a tuple lies in the substructure the tuple generates | `exists_term_eq_of_unique` | `PiecewiseTerms` |

The Shoenfield test is stated for `L : Language.{u, u}` and models in `Type u`, the setting of
generalized Euler's saturated extensions. The saturation needed there is
`SaturatedExtension.IsSat V (max ℵ₀ |N|)⁺`. Theorems 2.5 and 2.13 will therefore be stated for a
language `L_T` whose symbols and formulas live in the same universe.

The proof of Lemma 2.8 differs from the paper's. The paper inducts on the nesting depth of
`exp` and `log`; the Lean proof inducts on terms. Since `exp` and `log` take values in `K`
everywhere (they vanish off `K`), each `exp(t)` and `log(t)` becomes one new `K`-valued coordinate
with an `L_exp(K)`-definable graph. No case split by the set of terms with values in `K` is needed.
The statement is unchanged.

Remarks on the encoding of Definition 2.11:

* (Ax. 1) The sentences of `T_exp` are relativized to `K` (`relativizeMap`). They are read in
  `L_TK` through `expToTK : L_exp → L_TK`. The closure of `K` under `exp` and `log` follows from
  them, but it is also listed as an axiom for convenience; this changes no model.
* (Ax. 2) "Signed valuation map" includes T-convexity of the valuation ring. It is the scheme
  `tconvexAx` over the parameter-free `L_T`-formulas `φ(x, y)`: if `φ` defines a total continuous
  function, that function maps `𝒪` into `𝒪`. Totality and continuity are `L_T`-sentences, with
  continuity in the form of the order topology. `isTConvex_iff` shows that the scheme says exactly
  generalized Euler's `IsTConvex`.
* (Ax. 4) The power scheme uses the formulas `graph e` of the field of exponents.
* The proof of the claim after Definition 2.11 uses that `T` and `T_exp` are universal, and that
  `T` eliminates quantifiers. The latter makes the `L_T`-reduct of a substructure elementary, which
  transfers the two schemes that contain arbitrary `L_T`-formulas.
* generalized Euler's `IsTConvex` has no exposed body. The module `TKVFModels` therefore reads it
  with `import all Section2.ConvexLanguage`. This changes nothing in generalized Euler.

## Cited hypotheses (planned)

Each published result that is used but not formalized will be an explicit, named hypothesis.
Some come from generalized Euler, which already states them as hypothesis structures.

| Source | Used in | Planned Lean hypothesis |
| --- | --- | --- |
| van den Dries–Lewenberg 1995, Theorem 3.10 (QE of `T_convex`) | Theorem 2.5, final stage | `TConvexQE` (stated in `QEFinalStage`; used by `extension_of_K_subset`) |
| van den Dries–Lewenberg 1995, Theorem 2.12 and Remark 2.16 (residue field and sections) | Remark 2.3, Theorem 2.5 | `TConvexResidueModel`, `ResidueSectionsOnElementaryPullbacks` (generalized Euler) |
| van den Dries 1997, Corollary 5.6 and Remark 5.7 (Wilkie inequality) | Theorem 2.5 | `OneGeneratorWilkieBounds` (generalized Euler) |
| van den Dries 1997, Theorem A (induced structure on the residue field) | Proposition 2.9 | `HasInducedResidueDefinability` (generalized Euler) |
| van den Dries 1997, Proposition 5.8 (definable maps between residue field and value group have finite image) | Proposition 2.9 | `ResidueValueFiniteImages` (new) |
| Marker–Steinhorn 1994 (definable types over a tame elementary submodel) | Lemmas 2.7, 2.8 | `MarkerSteinhornTame` (stated in `KTraces`; used by `lemma_2_7`) |
| van den Dries 1998, Chapter 4 (invariance of o-minimal dimension) | Remark 2.21 | `OminimalDimInvariant` (new) |

Yin I, Lemma 3.28, Corollary 3.16 and Definition 2.25 are formalized in generalized Euler and will
be imported, together with the hypotheses they carry there.

## Hand-over

- **Next steps:**
  - Remark 2.3: that `res : K → 𝕜` respects the `L_T`-structure of the residue field. This is a
    bridge to generalized Euler's residue structure (`TConvexResidueModel`);
  - Theorem 2.13 through the semantic core: extend embeddings of `TKVF`-substructures into
    saturated models (the construction in the proof of Theorem 2.5, with the Wilkie inequality
    as a cited input), then apply `eliminatesQuantifiers_of_extension`;
  - Corollary 2.15 for `TKVF` itself follows from `exists_terms_cover`, `TKVF.substructure_models`
    and quantifier elimination (Theorem 2.13). The version with parameters needs the expansion of
    `TKVF` by constants for a substructure;
  - a sorted syntax over an arbitrary sort type for `L_TΓ` and `L_TΓ^♭` (Definitions 2.1 and 2.2).
- **Local setup:**
  - `.lake/packages` was filled from builds already made at the same revisions. Only one module
    of generalized Euler had to be rebuilt.
  - A fresh checkout fetches Mathlib's cache and the generalized Euler clone with `lake update`,
    then builds generalized Euler's sections 2 and 3.
- **QE core, remaining part (open).** With decision D8 (results of van den Dries are given), the
  extension property for `TKVF` reduces to one claim (★):
  - Extend `σ` on `K` to a `T_exp`-embedding `ρ : K(N) → K(V)`, by QE of `T_exp` and
    saturation of `K(V)`.
  - (★) The map `σ ∪ ρ ∪ (π(c) ↦ π(ρ c))` extends to a `T_convex`-embedding of the `L_T`-closure
    of `S ∪ K(N) ∪ π(K(N))`. The proof is Zorn's lemma over `T_convex`-embeddings with
    invariants. Each step is a residual or valuational one-generator extension: van den
    Dries–Lewenberg 1995, §3, and the Wilkie inequality, van den Dries 1997, §5, both cited.
  - Extend to `N` by QE of `T_convex`. By `preserves_of_finalStageMap` the result is an
    `L_TK`-embedding, as in `extension_of_K_subset`.
- **Plan for Theorems 2.5 and 2.13.** One semantic core serves both.
  - Statement: let `𝕊 ⊆ 𝕄` be a `TKVF`-substructure and `σ : 𝕊 ↪ 𝕌` an embedding into a model
    `𝕌` that is `(max ℵ₀ |𝕄|)⁺`-saturated. Then `σ` extends to `𝕄`.
  - With `TKVF.substructure_models`, this is `HasExtensionProperty (TKVF hT Texp)`, and
    `eliminatesQuantifiers_of_extension` gives quantifier elimination in Theorem 2.13.
  - The extension itself follows the three stages of the proof of Theorem 2.5, read in `TKVF`,
    where `Γ = K` and `acπ = id`. Its inputs are generalized Euler's T-convex embedding steps
    (`FieldTypeLift`, `PrescribedRVStep`, `RelativeValueSubspace`), the Wilkie inequality
    (`OneGeneratorWilkieBounds`, cited), and `T_exp`-embeddings of `K` (QE and universality of
    `T_exp`). The `ℰ`-subspace step uses the power scheme.
  - The bridge to generalized Euler's sorted world starts from `SignedValuedData.valuationSubring`
    and `canonicalStructure`; `D.tconvex` is generalized Euler's `IsTConvex`.
  - Theorem 2.5 for `TCVF^♭` itself also needs the two-sorted language `L_TΓ^♭` and a sorted
    Shoenfield test, ported from generalized Euler's `SortedQE` to a sort type with `Γ`.
- **Arguments checked by hand only, to be treated as proof plans:**
  - in the proof of Theorem 2.5, the `ℰ`-subspace step;
  - the finiteness claim at the end of the proof of Proposition 2.9;
  - statement (\*) in the proof of Lemma 2.20, with its use there and in Remark 2.21;
  - the expansion of the Hahn field after Definition 2.2.

  A failure of any of these in Lean is reported to the author. The target is not changed.
