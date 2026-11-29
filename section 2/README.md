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
prerequisites. [REUSE.md](REUSE.md) holds the reuse survey and the decisions D1–D8, all settled on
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
| Remark 2.3: `res` restricted to `K` is an `L_T`-isomorphism onto the residue field, for the residue structure of a T-convex residue model (cited, generalized Euler's `TConvexResidueModel`); `K` is a maximal `L_T`-substructure inside `𝒪` | `TKVFModel.exists_resK_equiv`, `TKVFModel.maximal_kSubstructure` | `ResidueBridge` |
| Lemma 2.7: the trace on `K^m` of a quantifier-free formula of `L_T + K`, with parameters from `VF`, is `L_T(K)`-definable in `K`; it assumes the cited Marker–Steinhorn theorem | `TKVFModel.lemma_2_7` (with `MarkerSteinhornTame`) | `KTraces` |
| Proof of Lemma 2.7: `K` is tame in `VF` (standard parts exist) | `isTameIn_K` | `KTraces` |
| Lemma 2.8: the trace on `K^m` of a quantifier-free formula of `L_T + K + exp + log`, with parameters from `VF`, is `L_exp(K)`-definable in `K`; it assumes the cited Marker–Steinhorn theorem | `TKVFModel.lemma_2_8` | `ExpTraces` |
| Proof of Lemma 2.8: every term of `L_T + K + exp + log` is, on `K^m`, an `L_T`-term at `(x, g(x))` with `g` `L_exp(K)`-definable | `nonempty_termDecomp`, `definable_eval`, `defFun_snoc` | `ExpTraces` |

### Theorem 2.13 and Corollary 2.15 for `TKVF`

Each result below compiles without `sorry`, and `#print axioms` shows only `propext`,
`Classical.choice` and `Quot.sound`. The cited hypotheses are listed below.

| Manuscript | Lean (`PseudoExp.Section2`) | Module |
| --- | --- | --- |
| Theorem 2.13, quantifier elimination: `TKVF` eliminates quantifiers; assumes the cited `TConvexQE`, `ResidualStep` and `ValuationalStep` | `eliminatesQuantifiers_TKVF` | `QECore` |
| Theorem 2.13, completeness: any two models are elementarily equivalent; `TKVF` is complete once it has a model; same cited hypotheses | `elementarilyEquivalent_TKVF`, `isComplete_TKVF` | `Completeness` |
| Theorem 2.13, prime model: the substructure generated by `∅` is a model that embeds elementarily into every model; same cited hypotheses | `prime_TKVF` | `Completeness` |
| Every model embeds into every `(max ℵ₀ \|M\|)⁺`-saturated model | `exists_embedding_TKVF` | `Completeness` |
| Remark 2.17: every atomic `L_TK`-formula is equivalent in `TKVF` to `F = 0` or `F ≤ 0` for its top term `F`; so is every quantifier-free formula, atom by atom | `remark_2_17`, `remark_2_17_qf` (with `IsTopAtomic`, `IsTopQF`) | `TopTerms` |
| Notation 2.16 (a): for `A ⊆ KΔ`, `K(dcl(A)) = dcl_K(A)` and `KΔ(dcl(A)) = KΔ(A)`; assumes only the cited `ValuationalStep` | `notation_2_16_a` (with `tkClosure`, `dclK`, `KΔrel`) | `LemmaP` |
| Lemma P, the construction behind Notation 2.16 (a): for a `T_exp`-submodel `K₀ ⊆ K`, the `L_T`-closure of `K₀ ∪ π(K₀)` is closed under `L_TK`, its `K`-points are `K₀`, and `vv`, `ac` map it into `K₀`; assumes only `ValuationalStep` | `lemma_P` | `LemmaP` |
| Corollary 2.15 for `TKVF` with parameters: if `φ(x, a, y)` defines `f` on a model, with parameters `a`, then finitely many terms `t(x, z)` cover `f` at `z = a`; same cited hypotheses | `terms_cover_params_TKVF` | `DefinableFunctions` |
| Corollary 2.15 for `TKVF`, parameter-free: definable functions are given piecewise by terms; an element uniquely defined over `x` is a term at `x` (so `dcl` is the generated substructure); same cited hypotheses | `terms_cover_TKVF`, `exists_term_eq_TKVF` | `Completeness` |
| The Shoenfield test for `TKVF`: embeddings of substructures into `(max ℵ₀ \|N\|)⁺`-saturated models extend (the proof of Theorem 2.5, read in `TKVF`) | `hasExtensionProperty_TKVF` | `QECore` |
| Proof of Theorem 2.5, the `T_exp`-part: `σ` on `K(𝕊)` extends to a `T_exp`-embedding `ρ` of `K(N)`; more generally, any partial elementary map between `K(N)` and `K(V)` does | `exists_rho`, `exists_rho_of_relPE` | `KEmbedding` |
| Saturation passes to `K` with its `T_exp`-structure (relativization) | `isSat_of_relativize` | `KEmbedding` |
| Proof of Theorem 2.5, the stages that add points of `K` and of `π(K)`: the construction (★) | `star_construction` (with `Good`, `KElem`, `Good.residual`, `Good.valuational`) | `Star` |
| Proof of Theorem 2.5, last paragraph: QE of `T_convex` finishes the extension | `extension_of_partial`, `extension_of_K_subset` | `QECore`, `QEFinalStage` |
| Its algebraic core: a map preserving the valuation ring and agreeing with `π` on `K` preserves `vv`, `ac`, `K`, `π` | `preserves_of_finalStageMap` | `FinalStage` |
| Saturation passes to the `T_convex`-reduct | `isSat_convex_of_isSat`, `realize_convexToTK` | `ConvexTranslation` |
| (Ax. 4) as an equation, `π(c^e) = π(c)^e`; `L_T`-closed sets are closed under the powers | `TKVFModel.π_pw`, `pw_mem_of_closed` | `StarPrelim` |
| Closed partial elementary relations: the field operations, the order and the powers are respected; such a relation is the graph of an embedding | `Closed2`, `domEmb`, `closed2_graphOf` | `StarRelations` |

The paper proves Theorem 2.13 by interpreting `TKVF` in `TCVF^♭` and applying Theorem 2.5. The
Lean proof runs the proof of Theorem 2.5 directly in `TKVF`, where `Γ = K` and `acπ = id`, so
this theorem does not need the two-sorted language. The order of the stages differs:

1. `σ` on `K(𝕊)` is first extended to all of `K(N)` at once, as a `T_exp`-embedding `ρ`, by QE of
   `T_exp` and the saturation of `K(V)`.
2. One Zorn argument then covers both stages of the paper. A maximal relation with the invariants
   `Good` contains `K(N)` in its domain, by the residual step, and `π(K(N)⁺)`, by the valuational
   step. The invariants say that the relation is a partial elementary `L_T`-map that preserves the
   valuation ring and agrees with `ρ` on `K` and with `π ∘ ρ` along `π`, that the residues of its
   domain `D` come from `K ∩ D`, and that `π(|vv y|) ∈ D` for `y ∈ D \ {0}`.
3. QE of `T_convex` extends the result to `N`. The final-stage algebra makes it an
   `L_TK`-embedding.

The `ℰ`-subspace step of the proof of Theorem 2.5, which was checked by hand only, is now part of
the Lean proof, under `ValuationalStep`. If `c ∈ K⁺` and `c^e` is the absolute value of a value of
`D` for some `e ≠ 0`, then `π(c) ∈ D`, by the power scheme and the closure of `D` under powers. The
values of `⟨D, π(c)⟩` are lifted by `π` into `⟨D, π(c)⟩`, again by the power scheme. The
compatibility `f(π(c₀)) = π(ρ(c₀))` on the new values also follows from the power scheme.

For completeness, the same construction starts from the empty relation between `K(M)` and `K(V)`.
It is partial elementary because `T_exp` is complete. The graph of the resulting `ρ` satisfies the
invariants (`KElem.good_graphK`), so every model embeds into every sufficiently saturated model.
Quantifier elimination makes the embedding elementary. The prime model is the substructure
generated by `∅`, which is a model because `TKVF` is universal. The paper describes it as the
structure generated by the prime model `ℝ` of `T_exp` in `K` and by `π(ℝ)`; that description is
not formalized.

Corollary 2.15 with parameters is reduced to the parameter-free form. The defining formula is made
total in every model, sending the points without a unique output to a fixed closed term. The
parameters are then variables, specialized to the given tuple.

In Notation 2.16 (a), `dcl(A)` is read as the substructure generated by `A`, as a set
(`tkClosure`: the least set containing `A` and closed under the symbols of `L_TK`). By Corollary
2.15 it is the definable closure. `dcl_K(A)` is read as the `L_exp`-closure in `K` of the `ȧ`, `ä`
(`dclK`); since `T_exp` is universal with QE, that is the `T_exp`-definable closure. The proof
runs the invariants of (★) inside one model with `ρ = id`, from the diagonal of `K₀`. Only the
valuational step is used, and it adds no points of `K` and only values in `K₀`.

### General model theory

| Use in the paper | Lean (`PseudoExp.Section2`) | Module |
| --- | --- | --- |
| The Shoenfield test, used for Theorems 2.5 and 2.13: if embeddings of substructures into sufficiently saturated models extend, the theory eliminates quantifiers | `eliminatesQuantifiers_of_extension` (with `HasExtensionProperty`) | `Shoenfield` |
| Quantifier-free types determine types under the extension property | `realize_iff_of_sameQFType` | `Shoenfield` |
| Compactness: a formula determined by quantifier-free types is equivalent to a quantifier-free one | `exists_qf_equivalent_of_determined` | `Shoenfield` |
| The converse of the Shoenfield test: quantifier elimination gives the extension property, used for `T_convex` and `T_exp` in the QE core | `hasExtensionProperty_of_eliminatesQuantifiers` | `ExtensionFromQE` |
| A partial elementary relation into a `(max ℵ₀ \|N\|)⁺`-saturated structure extends to an elementary embedding | `exists_elementaryEmbedding_of_PE2` | `ExtensionFromQE` |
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

## Cited hypotheses

Each published result that is used but not formalized is an explicit, named hypothesis. Some come
from generalized Euler, which already states them as hypothesis structures. Decision D8: results of
van den Dries (including joint work) may be taken as given.

| Source | Used in | Lean hypothesis | State |
| --- | --- | --- | --- |
| van den Dries–Lewenberg 1995, Theorem 3.10 (QE of `T_convex`) | Theorem 2.13, final stage | `TConvexQE` (`QEFinalStage`) | stated, used |
| van den Dries–Lewenberg 1995, §3 (proof of Theorem 3.10), with van den Dries 1997, §5 (Wilkie inequality): the residual one-generator extension | Theorem 2.13, construction (★) | `ResidualStep` (`StarPrelim`) | stated, used |
| Same sources: the valuational one-generator extension | Theorem 2.13, construction (★) | `ValuationalStep` (`StarPrelim`) | stated, used |
| Marker–Steinhorn 1994 (definable types over a tame elementary submodel) | Lemmas 2.7, 2.8 | `MarkerSteinhornTame` (`KTraces`) | stated, used |
| van den Dries–Lewenberg 1995, Theorem 2.12 and Remark 2.16 (residue field and sections) | Remark 2.3 | `TConvexResidueModel` (generalized Euler) | stated there, used |
| van den Dries 1997, Theorem A (induced structure on the residue field) | Proposition 2.9 | `HasInducedResidueDefinability` (generalized Euler) | planned |
| van den Dries 1997, Proposition 5.8 (definable maps between residue field and value group have finite image) | Proposition 2.9 | `ResidueValueFiniteImages` (new) | planned |
| van den Dries 1998, Chapter 4 (invariance of o-minimal dimension) | Remark 2.21 | `OminimalDimInvariant` (new) | planned |

The formulations of `ResidualStep` and `ValuationalStep` are ours. **The author should check
them.** Both are stated in models of `TKVF`, for an `L_T`-substructure `D` of `N` and an
`L_T`-embedding `f : D ↪ V` that preserves and reflects the valuation ring. `K` serves as the lift
of the residue field.

* `ResidualStep`. Assume that the residues of `D` come from `K ∩ D` and that `f` maps `K ∩ D` into
  `K`. Let `c ∈ K` have a residue outside the residues of `D`. Let `d ∈ K(V)` have the `L_T`-type
  over `f(K ∩ D)` that corresponds to the type of `c` over `K ∩ D`. Then `f` extends to `⟨D, c⟩`
  with `c ↦ d`, preserving the valuation ring. `⟨D, c⟩` has no new values, and its residues come
  from `⟨K ∩ D, c⟩`.
* `ValuationalStep`. Let `x > 0` have a value outside the `ℰ`-span of the values of `D`. Let
  `y > 0` be such that `|vv d|·vv(x^e) < 1 ↔ |vv f(d)|·vv(y^e) < 1` for all `d ≠ 0` in `D` and
  `e ∈ ℰ`. Then `f` extends to `⟨D, x⟩` with `x ↦ y`, preserving the valuation ring. `⟨D, x⟩` has
  no new residues, and its values are `|vv d|·vv(x^e)`.

The Wilkie inequality enters only through these two statements. generalized Euler's
`OneGeneratorWilkieBounds` is not used.

Yin I, Lemma 3.28, Corollary 3.16 and Definition 2.25 are formalized in generalized Euler and will
be imported, together with the hypotheses they carry there.

## Hand-over

- **Done in this round (28 November 2026):** Theorem 2.13 in full (QE, completeness, prime model),
  Corollary 2.15 for `TKVF` (with and without parameters), Notation 2.16 (a) with Lemma P,
  Remark 2.17 (top terms), and Remark 2.3 (a) as an `L_T`-isomorphism. All rest on the cited
  hypotheses listed above. The author should check the formulations of `ResidualStep` and
  `ValuationalStep`.
- **Next steps, each a larger piece of work:**
  - Proposition 2.9 (`K` is stably embedded) and Remark 2.14. QE is available (Theorem 2.13), and
    the base case of the induction is Lemma 2.8. The inductive step needs Yin I, Lemma 3.28, which
    generalized Euler formalizes in its sorted `(VF, RV)` setting
    (`DefinableContraction.definable_almost_contraction`, with hypotheses of its own). It also
    needs a bridge from a model of `TKVF` to generalized Euler's canonical `(VF, RV)` structure, and
    the cited Theorem A and Proposition 5.8 of van den Dries 1997. The finiteness claim at the end
    of the proof is about `L_TRV`-definable maps, so it also lives in that setting.
  - Lemma 2.18 and Definition 2.19 use `L_TΓ`-formulas, so they need the two-sorted language
    (or the `L_TΓ`-reduct of `M^♭`) and the complexity `μ` over all five symbols. Remark 2.17,
    which they use, is done.
  - Lemma 2.20 rests on statement (\*), checked by hand only. Remark 2.21 (a) and (d) follow
    Lemmas 2.18 and 2.20. For (b) and (c), the author's decision D7 is still needed: are they
    targets?
  - A sorted syntax over an arbitrary sort type for `L_TΓ` and `L_TΓ^♭` (Definitions 2.1 and
    2.2), for Theorem 2.5 and Corollary 2.6 themselves. Since `TKVF` and `TCVF^♭` are
    interpretable in each other (`Γ ≅ K` via `acπ`), Theorem 2.5 may be derived from Theorem 2.13
    instead of rerunning its proof.
- **Local setup:**
  - `.lake/packages` was filled from builds already made at the same revisions. Only one module
    of generalized Euler had to be rebuilt.
  - A fresh checkout fetches Mathlib's cache and the generalized Euler clone with `lake update`,
    then builds generalized Euler's sections 2 and 3.
- **Theorem 2.5 for `TCVF^♭` itself** needs the two-sorted language `L_TΓ^♭` and a sorted
  Shoenfield test, ported from generalized Euler's `SortedQE` to a sort type with `Γ`. Its proof is
  the one formalized for `TKVF` (`QECore`), read with `Γ` and `acπ`.
- **Arguments checked by hand only, to be treated as proof plans:**
  - in the proof of Theorem 2.5, the `ℰ`-subspace step (now formalized in `TKVF`, under
    `ValuationalStep`; see above);
  - the finiteness claim at the end of the proof of Proposition 2.9;
  - statement (\*) in the proof of Lemma 2.20, with its use there and in Remark 2.21;
  - the expansion of the Hahn field after Definition 2.2.

  A failure of any of these in Lean is reported to the author. The target is not changed.
