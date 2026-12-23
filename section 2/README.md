# Section 2 · Quantifier elimination

Lean 4 formalization of Section 2 of the paper. Every item is formalized, on the cited hypotheses
listed below, except the parts recorded as not formalized or as motivation only (see "Recorded on
30 November 2026" and [TARGETS.md](TARGETS.md)). Run the following from this directory.

```sh
lake build
```

The package uses the Lean and Mathlib revisions of the sibling projects. Import
`PseudoExpSection2` for the public declarations.

## Status

[TARGETS.md](TARGETS.md) lists every numbered item with its intended Lean statement and its
prerequisites. [REUSE.md](REUSE.md) holds the reuse survey and the decisions D1–D8, settled on
28 November 2026; the author reversed D7 on 29 November 2026.

The package requires generalized Euler (sections 2 and 3). Until 22 December 2026 it was at
release v1.0.4 (commit `fc88d5f`), pinned on 30 November 2026 on the author's instruction. Earlier that day the pin had
been moved, also on the author's instruction, from revision `b2682573` to release v1.0.2 (commit
`1a631ea`): v1.0.2 corrects `IsOMinimalFieldTheory` and `ResidueSectionsOnElementaryPullbacks`,
which at `b2682573` quantify over field orders not tied to the language, so that no theory
satisfies them. Section 2 states none of its results with either predicate (see "Definitions in
place"); its statements are unchanged. v1.0.3 ties `IsPowerBoundedTheory` to the order named by the
language; Section 2 does not use it. v1.0.4 repairs literature inputs that had no instances up to
v1.0.3: `MMSBijectionDimension`, `MMSFiniteUnionDimension` and `MMSRankDimension`, which lacked a
density premise (they now assume a dense order without endpoints), and
`RestrictedAnalyticHahnFacts.universal`. It also removes the unused
`exists_qf_equivalent_of_canonical_representative_step`. A reachability check over statements,
definition bodies and constructors shows that no declaration of Sections 1–4 reaches any of these,
so again no statement of Section 2 changes. Mathlib and the toolchain are the same.

On 22 December 2026, on the author's instruction, the pin moved to commit `12da2d7`, which differs
from v1.0.4 in Lean only in that seven generic modules of its section 2 are imported from
hilbert-mathlib, and hilbert-mathlib (commit `cc6cace`) became a dependency here too: it owns
`Relativize` of this section and five modules of Sections 1 and 4, whose files here only import
them (REUSE.md, D3).

Lean names in the tables below are relative to the namespace in the table's header. A name with
an explicit prefix (`SignedValuedData.`, `TKVFModel.`) is relative to `PseudoExp.Section2`.
Declarations about a `SignedValuedData` or a `TKVFModel` `D` are used with dot notation
(`D.range_lg`).

### Proved

Each result below compiles without `sorry`, and `#print axioms` shows only `propext`,
`Classical.choice` and `Quot.sound`. They are stated for `SignedValuedData M`, on an ordered field
`M`. It consists of the algebraic part of the axioms (Ax. 2)–(Ax. 4) of Definition 2.11: `vv` a
signed valuation with values in a subfield `K ⊆ 𝒪`, `ac` an angular component map, and `π` a
cross-section on `K`. It omits the `T`-convexity of `𝒪`, the power scheme, and the `L_T`- and
`T_exp`-structures. The results below use nothing else.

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
| Section 2, setting (D1): hypogenous `T`, field of exponents `E` | `Hypogenous`, `IsOMinimalOrderedFieldTheory`, `IsPolynomiallyBoundedTheory` | `Setting` |
| Section 2, setting (D2): epigenous `T_exp`, `L_exp` | `Epigenous`, `Lexp`, `ExpLogLaws` | `Setting` |
| Definition 2.10: the language `L_TK` | `LTK`, `tkExtra`, `expToTK` | `LanguageTK` |
| Definition 2.11: the theory `TKVF`, as first-order sentences | `TKVF` (with `closedAx`, `singleAx`, `relTexpAx`, `tconvexAx`, `powerAx`) | `TKVFTheory` |
| Definition 2.11, semantic form: a model of `TKVF` given by its data | `TKVFModel` (extends `SignedValuedData`) | `TKVFModel` |

**`T` and `T_exp` (decisions D1, D2, and the universal reading).** `Hypogenous T E` (D1) holds
exactly the properties of a hypogenous theory that Section 2 uses: `T` is complete, universal, has
quantifier elimination, is o-minimal and polynomially bounded, its language is functional with the
order as its one relation, every model is an ordered field through terms of `L_T`, and the field of
exponents `E` comes with the formulas `graph e` of the power functions. `Epigenous T Texp` (D2)
asks that `T_exp` extend `T` and be complete, universal, with quantifier elimination and o-minimal,
and that in every model `M` the function `exp` be an isomorphism of ordered groups
`(M, +) → (M⁺, ·)` with inverse `log` on `M⁺`, and `log x = 0` for `x ≤ 0` (the paper leaves `log`
there open; the choice affects no result). `Hypogenous.universal` and `Epigenous.universal` are
Mathlib's `Theory.IsUniversal`, which is syntactic: every sentence of the theory is universal. So
`T` and `T_exp` are read as universal axiomatizations, sets of universal sentences that decide
every sentence, and not as complete theories in the sense of the set of all sentences true in a
model: such a set contains
`∃ x, x = x`, which is not universal (Section 1, `not_isUniversal_completeTheory`). In the paper's
example `T` is the set of universal sentences true in `ℝ_an^D`, and `T_exp` that of
`(ℝ_an^D, exp, log)`; by van den Dries–Macintyre–Marker 1994 they axiomatize the complete
theories. The author approved this reading on 30 November 2026 (Section 1, decision S1).

O-minimality and polynomial boundedness of `T`, and o-minimality of `T_exp`, are asked of the
models whose field and order are the ones that the terms of `L_T` define
(`InterpretsOrderedFieldTerms`), as in every other quantification over models in this package.
Until 29 November 2026 `Hypogenous.ominimal` was generalized Euler's `IsOMinimalFieldTheory T`,
which allows any field and order on the carrier of a model, unrelated to `L`. That predicate fails
for every theory with a model that is an ordered field through terms of `L` (move the
`L`-structure along a permutation of the carrier that is not monotone, and keep the field and the
order). So no `TKVFModel` existed, and the theorems that assume one held vacuously. The two uses
of the field (`isOMinimal_K`, `pw_strictMonoOn_or_strictAntiOn`) have the interpretation of the
terms at hand, and nothing else changed. Generalized Euler's release v1.0.2 corrects
`IsOMinimalFieldTheory` in the same way (the pinned release v1.0.4 keeps that form), but asks for
o-minimality under every family of ordered-field terms of `L`; it implies
`IsOMinimalOrderedFieldTheory T F`
(`isOMinimalOrderedFieldTheory_of_isOMinimalFieldTheory`, module `KModel`). `Hypogenous` keeps its
own predicate, for the terms of `L_T` only, so its statement is that of 29 November 2026.

### A model of the setting

Section 1 shows that the setting has a model, for the theories of the paper's example: `T` the
universal part of `Th(ℝ_an^D)`, with `E = ℚ`, `T_exp` the universal part of
`Th(ℝ_an^D, exp, log)`, and the model on the Hahn field `ℝ((t^ℝ))` (Section 1's README).

* `isSatisfiable_TKVF_an`: `TKVF` is satisfiable for these theories. It assumes only Section 1's
  own cited facts about `ℝ_an` and `ℝ((t^ℝ))`, and goes through `TKVFModel.isSatisfiable` (module
  `PrimeModel`).
* `exists_model_TCVFflat_an`: `TCVF^♭` has a model, the `M^♭` of the Hahn model.
* `isComplete_TKVF_an` (and `exists_prime_model_TKVF_an`): `TKVF` is complete and has a prime
  model. These also assume Section 2's cited `TConvexQE`, `ResidualStep` and `ValuationalStep`, as
  `isComplete_TKVF` and `exists_prime_model_TKVF` do.

So the results below about models of `TKVF` or `TCVF^♭` are not vacuous, at least for these
theories. Theorem 2.13, quantifier elimination (`eliminatesQuantifiers_TKVF`), is generalized
Euler's `EliminatesQuantifiers`, an equivalence in all models (`⊨ᵇ`), and would be empty without a
model; so would Theorem 2.5, Corollary 2.6 and the description and uniqueness of the prime model
(`corollary_2_6_description`, `corollary_2_6_unique`). Completeness and the prime model of
Theorem 2.13 assume a model explicitly (`isComplete_TKVF`, `exists_prime_model_TKVF`), and Section 1
supplies it. More generally, Section 1's `hahnTKVFModel` gives a model of `TKVF` on `ℝ((t^ℝ))` for
every `T` with `Hypogenous T ℚ`, from an `L_T`-structure on `ℝ((t^ℝ))` that is an elementary
extension of the `T`-model `ℝ` and the other inputs listed in Section 1's README. For a field of
exponents larger than `ℚ` no model is built (Section 1, decision S3; see D5). Section 2 itself
builds no model.

Earlier on 30 November 2026 this subsection recorded that no model was built. The author then
decided that Section 1 builds it, and Section 1 has done so.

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
| Paragraph after Definition 2.2 (a): when `ℰ = ℚ` (every exponent a quotient of integers), the power scheme follows from the other axioms | `power_scheme_of_rat` | `PowerRemarks` |
| Paragraph after Definition 2.2 (b): `vv(x^r) = vv(x)^r` and `ac(x^r) = ac(x)^r` for `x ∈ VF⁺`, `r ∈ ℰ` | `TKVFModel.vv_pw`, `TKVFModel.ac_pw` | `PowerRemarks` |
| Proof of (b): each named power with `r ≠ 0` is strictly monotone on `VF⁺` (o-minimality of `T`); the powers map `1 + 𝔪` into `1 + 𝔪`, that is, `res(u^r) = res(u)^r` | `pw_strictMonoOn_or_strictAntiOn`, `TKVFModel.abs_vv_pw_sub_one_lt` | `PowerRemarks` |

The paragraph after Definition 2.2 is stated in a model of `TKVF`, where `Γ` is `K` and the power
of `Γ` is that of the `T`-model `K`. (b) follows the paper: `x = π(vv x) · u` with `u` a positive
unit, the scheme for `π(vv x)`, and `res(u^r) = res(u)^r`. The last step needs the strict
monotonicity of the powers. Generalized Euler takes that as a hypothesis (`hmono`); here it is
derived from the cell form of o-minimality. A multiplicatively closed definable subset of `(1, ∞)`
containing an interval `(1, ε)` is all of `(1, ∞)` (`Ioi_one_subset_of_mul_closed`). No cited input
is used.

### Theorem 2.13 and Corollary 2.15 for `TKVF`

Each result below compiles without `sorry`, and `#print axioms` shows only `propext`,
`Classical.choice` and `Quot.sound`. The cited hypotheses are listed below.

| Manuscript | Lean (`PseudoExp.Section2`) | Module |
| --- | --- | --- |
| Theorem 2.13, quantifier elimination: `TKVF` eliminates quantifiers; assumes the cited `TConvexQE`, `ResidualStep` and `ValuationalStep` (Section 1 builds a model; see "A model of the setting") | `eliminatesQuantifiers_TKVF` | `QECore` |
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
`corollary_2_6_description` (module `PrimeModel`).

Corollary 2.15 with parameters is reduced to the parameter-free form. The defining formula is made
total in every model, sending the points without a unique output to a fixed closed term. The
parameters are then variables, specialized to the given tuple.

In Notation 2.16 (a), `dcl(A)` is read as the substructure generated by `A`, as a set
(`tkClosure`: the least set containing `A` and closed under the symbols of `L_TK`). By Corollary
2.15 it is the definable closure. `dcl_K(A)` is read as the `L_exp`-closure in `K` of the `ȧ`, `ä`
(`dclK`); since `T_exp` is universal with QE, that is the `T_exp`-definable closure. The proof
runs the invariants of (★) inside one model with `ρ = id`, from the diagonal of `K₀`. Only the
valuational step is used, and it adds no points of `K` and only values in `K₀`.

### Proposition 2.9 in `TKVF`, for quantifier-free formulas

Each result below compiles without `sorry`, and `#print axioms` shows only `propext`,
`Classical.choice` and `Quot.sound`. The cited hypotheses `TheoremA`, `Prop58b`, `Lemma328` and
`CellCover` are listed below.

| Manuscript | Lean (`PseudoExp.Section2`) | Module |
| --- | --- | --- |
| Proposition 2.9, core: in a model of `TKVF`, the trace on `K^m` of a quantifier-free `L_TK`-formula in which `π` is applied only to value terms, with parameters from `VF`, is `L_exp(K)`-definable in `K`; assumes `MarkerSteinhornTame`, `TheoremA`, `Prop58b`, `Lemma328` and `CellCover` | `TKVFModel.prop_2_9_qf` (with `FragQF`, `IsFrag`, `IsGTerm`, `tkSet`, `EDef`) | `Prop29` |
| Proof of Proposition 2.9, the induction on terms: on finitely many `L_exp(K)`-definable pieces covering `K^m`, a term of the fragment is an `L_T`-term at `(X, g(X))` with `g` `L_exp(K)`-definable, and a value term is constant | `TKVFModel.pdecomp_term` (with `PDecomp`, `PConst`), `TKVFModel.vv_ac_step` | `Prop29` |
| Proof of Proposition 2.9, the inductive step: for an `L_T`-term `t(X, a)`, finitely many `L_T(K)`-definable pieces of `K^m` on each of which `vv t` is constant and `ac t` is an `L_T(K)`-definable function; assumes `TheoremA`, `Prop58b`, `Lemma328` and `CellCover` | `lemmaV` (with `GoodPiece`) | `LemmaV` |
| Proof of Proposition 2.9, the finiteness claim at the end (checked by hand only in the manuscript): a map from residues to values definable in `(VF, 𝒪)` has finite image; assumes `TheoremA` and `Prop58b` | `finiteness_claim`, `exists_definable_choice` | `FinitenessClaim` |
| Residues and values as points of `K`, and definability in the `T_convex`-reduct `(VF, 𝒪)` | `TKVFModel.st`, `CDef`, `liftS`, `SDef`, `KDef`, with closure lemmas | `ResidueDefinable` |
| Remark 2.3: `K`, with the structure induced from `VF`, is an o-minimal model of `T` | `models_T_K`, `isOMinimal_K` | `KModel` |

The paper proves Proposition 2.9 in `TCVF^♭`. It first applies quantifier elimination (Theorem
2.5), so that the set is defined by a quantifier-free `L_TΓ^♭`-formula. There `π` takes arguments
in the sort `Γ` only, so `π` is applied only to terms built from values `vv(t)`, parameters and the
symbols of `L_exp`. Under the interpretation of Theorem 2.13, such formulas become the formulas
`FragQF`. `prop_2_9_qf` is therefore the proposition for the formulas that quantifier elimination
in `TCVF^♭` produces. Two pieces remain for the full statement and for Remark 2.14:

* quantifier elimination for `TCVF^♭` itself (Theorem 2.5). Quantifier elimination for `TKVF`
  (Theorem 2.13) does not give it, because in `L_TK` the symbol `π` applies to all of `VF`, and a
  quantifier-free `L_TK`-formula need not be in the fragment;
* the translation of `L_TΓ^♭`-formulas into `L_TK`-formulas (the interpretation of Theorem 2.13,
  at the level of syntax).

Both are now done (see the next section): `TKVFModel.prop_2_9` is Proposition 2.9 for `TCVF^♭`,
and `TKVFModel.remark_2_14` is Remark 2.14, through the translation of `L_TK`-formulas into
`L_TΓ^♭`-formulas (`toFlat`).

The proof follows the paper's induction, organized differently. It inducts on terms. Each piece
carries a representation `t = u(X, g(X), c)` with `u` an `L_T`-term, `g` an `L_exp(K)`-definable
map, and parameters `c` from `VF`. `exp` and `log` add one coordinate to `g` (as in Lemma 2.8).
`vv` and `ac` cut each piece by the pieces of `lemmaV` for `u`. On those pieces `vv` is constant
and `ac` becomes a new `L_T(K)`-definable coordinate. Value terms are constant on pieces, so `π`
of a value term is a new parameter. The formula step uses `definable_eval` of Lemma 2.8 on each
piece.

The finiteness claim is proved by induction on `m`, as in the paper. In the case `m = 1` the paper
uses the first half of Proposition 5.8 (maps from residues to values). The inductive step
instead chooses, for each value, a definable point of the fiber: the least point, or a point
fixed by the ends of the first interval. This choice is definable from the order alone, by
Theorem A and o-minimality of `K`. It is a map from values to residues, with finite image by the
second half of Proposition 5.8. The argument covers `m = 1` as well, so only the second half is
used.

### Theorem 2.5, Corollary 2.6 and Proposition 2.9 for `TCVF^♭`

Each result below compiles without `sorry`, and `#print axioms` shows only `propext`,
`Classical.choice` and `Quot.sound`.

| Manuscript | Lean (`PseudoExp.Section2`) | Module |
| --- | --- | --- |
| Definitions 2.1, 2.2: the two-sorted language `L_TΓ^♭`, its terms and formulas; the models `M^♭` | `FSort`, `FTerm`, `FForm`, `FForm.Realize`, `FForm.IsQF` | `FlatSyntax` |
| Translation of `L_TΓ^♭`-formulas into `L_TK`, the `Γ`-quantifiers relativized to `K` | `FForm.toTK`, `FForm.realize_toTK`, `FForm.toTKr` | `FlatSyntax` |
| Compactness for a class of formulas closed under the Boolean operations, on guarded tuples | `exists_equiv_of_determinedQ` | `FlatCompactness` |
| Theorem 2.5: `TCVF^♭` eliminates quantifiers; assumes `TConvexQE`, `ResidualStep`, `ValuationalStep` | `theorem_2_5` | `FlatQE` |
| Proof of Theorem 2.5: tuples with the same quantifier-free `L_TΓ^♭`-type are matched by an embedding into a saturated model | `exists_embedding_of_sameFQF`, `realize_iff_of_sameFQF`, `exists_rho_of_set` | `FlatQE` |
| Corollary 2.6: any two models satisfy the same sentences; the prime model; same cited hypotheses (Section 1 builds a model; see "A model of the setting") | `corollary_2_6_complete`, `corollary_2_6_prime` | `FlatQE` |
| Proposition 2.9: a subset of `K^m` definable in `M^♭` with parameters is `L_exp(K)`-definable in `K`; assumes the cited inputs of the core and of Theorem 2.5 | `TKVFModel.prop_2_9` | `Prop29Flat` |
| Remark 2.14: the same for subsets of `K^m` definable by `L_TK`-formulas in a model of `TKVF`; same cited inputs | `TKVFModel.remark_2_14` | `FlatInterpret` |
| Proof of Theorem 2.13 and Remark 2.14: every `L_TK`-formula is equivalent in `M^♭` to an `L_TΓ^♭`-formula; `π` of `L_TK` is unnested through `∃γ` | `toFlat`, `TKVFModel.toFlat_spec`, `thetaT`, `TKVFModel.thetaT_spec` | `FlatInterpret` |
| Two-sorted `L_TΓ^♭`-structures, satisfaction, isomorphisms | `FlatData`, `FForm.Sat`, `FlatIso`, `FlatIso.sat_iff` | `FlatStructure` |
| Definition 2.2: the theory `TCVF^♭` as sentences of `L_TΓ^♭`; its models are the structures with the properties of Definition 2.2 | `TCVFflat`, `FlatProps`, `modelsTheory_TCVFflat_iff` | `FlatTheory` |
| The models of `TCVF^♭` are those of `TKVF`: `M^♭` is a model, and every model is isomorphic to some `M^♭` (identity on `VF`, `acπ` on `Γ`) | `TKVFModel.flat_modelsTheory`, `TKVFModel.sat_flat_iff`, `exists_flatIso_of_models` | `FlatModels` |
| Theorem 2.5, Corollary 2.6 (completeness) and Proposition 2.9 for all models of `TCVF^♭` | `theorem_2_5_flat`, `corollary_2_6_complete_flat`, `prop_2_9_flat` | `FlatModels` |

**The theory `TCVF^♭`.** `TCVFflat hT Texp` is a set of sentences of `L_TΓ^♭`, following
Definition 2.2. Its models are two-sorted structures (`FlatData`: carriers for `VF` and `Γ`, each
with its `L_T`-structure, and the other symbols). The axioms are:
* the `L_TΓ`-part of `TCVF`: the sentences of `T` on `VF`, `vv` a signed valuation onto `Γ`
  (`vv(0) = 0`, `vv(x) ≠ 0` for `x ≠ 0`, multiplicative, increasing), and the T-convexity scheme
  for its valuation ring;
* (Ax♭ 1)–(Ax♭ 6): `K ⊆ 𝒪` closed under `L_T`; `ac` an angular component map; `π` a cross-section
  with the power scheme; `Γ ⊨ T_exp`; `exp`, `log` vanishing off `K` with `K ⊨ T_exp`; and
  `acπ = ac ∘ π` an `L_exp`-isomorphism `Γ → K`.

The paper names the `L_TΓ`-theory in the setting paragraph as `T_convex` read in `L_TΓ`: `VF` is a
model of `T` and `vv` a signed valuation onto `Γ₀` whose valuation ring is proper and `T`-convex;
Definition 2.2 refers to it (both corrected with the author's approval of 30 November 2026). The
axioms above state it as in Definition 2.11 (Ax. 2). The valuation is surjective by (Ax♭ 3), and
nontrivial by (Ax♭ 6) (Remark 2.3). `modelsTheory_TCVFflat_iff` translates the sentences into these
properties. When `ℰ = ℚ` the paper notes that the power scheme follows from the other axioms. It is
kept as an axiom here; the derivation is proved in its `TKVF` form (`power_scheme_of_rat`).

**Its models are those of `TKVF`.** A model `M` of `TKVF` gives the model `M^♭` of `TCVF^♭`, with
`Γ = K` and `acπ = id` (`flat_modelsTheory`). Conversely, a model `S` of `TCVF^♭` gives the model of
`TKVF` on its `VF`-sort with `vv = acπ ∘ vv` and `π = π ∘ acπ⁻¹`, and `S` is isomorphic to its
`M^♭` by the identity on `VF` and `acπ` on `Γ` (`exists_flatIso_of_models`). This is the
interpretation in the proof of Theorem 2.13. The earlier results, proved in `M^♭`, therefore hold
in all models of `TCVF^♭` (`theorem_2_5_flat`, `corollary_2_6_complete_flat`, `prop_2_9_flat`).
The prime model of Corollary 2.6 is the one of `TKVF` (`corollary_2_6_prime`), read through the
same isomorphism. The models are taken with the ordered field structures given by the terms of
`T` on both sorts, as for `models_TKVF_iff`.

**The proof of Theorem 2.5.** Quantifier elimination for `TKVF` (Theorem 2.13) does not give
Theorem 2.5. In `L_TK` the symbol `π` applies to all of `K`, whereas in `L_TΓ^♭` it applies only
to terms of sort `Γ`, so `L_TK` has more quantifier-free formulas. The Lean proof follows the
Shoenfield test of the paper. Let `x` in `N` and `y` in `V` have the same quantifier-free
`L_TΓ^♭`-type, with `V` saturated.

* On the values `t(x)` of the `VF`-terms, `t(x) ↦ t(y)` is a well defined `L_T`-embedding `σ`. Its
  restriction to `K` extends to an `L_exp`-embedding `ρ` of `K(N)`, by quantifier elimination in
  `T_exp`.
* The graph of `σ` satisfies the invariants of the construction (★). Its domain is closed under
  `π` of values, because a value `vv(t)` is a term of sort `Γ`; this is what the invariants need.
* (★) and the final stage then extend `σ` to an `L_TK`-embedding `N ↪ V`. It is elementary by
  Theorem 2.13, so `x` and `y` satisfy the same `L_TΓ^♭`-formulas.

Compactness gives the quantifier-free equivalent. The first stage of the paper (making
`K(𝕊) = acπ(Γ(𝕊))` by one-generator `T_exp`-steps) is not run separately: `ρ` and (★) carry it
out.

### Lemma 2.18, Definition 2.19, Lemma 2.20 and Remark 2.21

Each result below compiles without `sorry`, and `#print axioms` shows only `propext`,
`Classical.choice` and `Quot.sound`. **Lemma 2.20 and Remark 2.21 (a), (b), (c) are proved in
`ω`-saturated models from cited hypotheses only**: those of Theorem 2.13 (`TConvexQE`,
`ResidualStep`, `ValuationalStep`), the monotonicity theorem (`TermContinuity`) and the rank
characterization of `dim_VF` (`VFDimRankBound`). See below. For Remark 2.21 (b), (c) and the
behaviour of `dim`, these hypotheses and `ω`-saturation are bundled as `DimHyp`.

| Manuscript | Lean (`PseudoExp.Section2.TKVFModel`) | Module |
| --- | --- | --- |
| Lemma 2.18: for `A` defined with parameters `c`, a map `p : VF^n → KΔ^m`, definable over `c`, whose fibers lie in `A` or outside it, and an `L_TΓ`-formula over `c` defining the fibers; assumes the cited hypotheses of Theorem 2.13 | `lemma_2_18` (with `FForm.IsTΓ`) | `Lemma218` |
| Proof of Lemma 2.18: representing terms and formulas on refinements of a part; `lg(u) = w` is `rv(u) = rv(w)` for `w ∈ KΔ`; `ζ(t)` is constant where `lg(t)` and `[t = lg(t)]` are | `Part`, `Part.exists_ext_repT`, `Part.exists_ext_repF`, `Part.exists_ext_zeta`, `SignedValuedData.lg_eq_iff`, `zeta_eq_of_lg_eq` | `Lemma218` |
| Observation after Lemma 2.18: `p` with values in `K ∪ Δ`, each `w ∈ KΔ` recorded as `ac(w)/vv(w) ∈ K` and `π(vv(w)) ∈ Δ` | `lemma_2_18_KΔ` (with `kco`, `dco`, `kco_mul_dco`) | `Lemma218KDelta` |
| Definition 2.19: `K`-partitions, `p̄ = av ∘ p`, `dim(p̄)` | `KPartition`, `KPartition.bar`, `KPartition.dim` | `KPartition` |
| Definition 2.19, the claim: `av` is a bijection `p(A) → p̄(A)`; for definable `A`, `p̄(A) ⊆ K^(2m)` is `L_exp(K)`-definable (by Remark 2.14, with its cited inputs) | `KPartition.bijOn_bar`, `KPartition.edef_bar_image` (with `KPartition.barImage`, `KPartition.definable_barImage`) | `KPartitionImage` |
| **Lemma 2.20** in an `ω`-saturated model: two `K`-partitions of `A` have the same dimension; assumes only cited hypotheses (those of Theorem 2.13, `TermContinuity`, `VFDimRankBound`) | `lemma_2_20_saturated` | `NewPointExtension` |
| **Remark 2.21 (a)** in an `ω`-saturated model: `dim(A)` is the dimension of any `K`-partition; partitions exist by Lemma 2.18; same cited hypotheses | `remark_2_21_a_saturated` (with `dimDef`, `nonempty_kPartition`) | `NewPointExtension` |
| Lemma 2.20, the conditional form: the same in every model, given the claim about `K ∪ Δ` | `lemma_2_20` (through `KPartition.dim_eq_rdim`) | `KPartition` |
| Remark 2.21 (a), the conditional form, given the claim about `K ∪ Δ` | `remark_2_21_a` | `KPartition` |
| Proof of Lemma 2.20, last paragraph: the claim about `K ∪ Δ` from statement (\*) and the rank characterization of `dim_VF`; assumes `VFDimRankBound` | `genericPointKΔ_of_maxIdealNotInDcl` (with `dclKΔ`, `MaxIdealNotInDcl`, `exists_generic_in_box`) | `GenericPoint` |
| Proof of (\*): in an `ω`-saturated model, the compactness step and the transfer of the first-order property of `s` to an elementary extension; assumes `HasNewPointExtension` | `maxIdealNotInDcl_of_isSat` | `GenericPoint` |
| Lemma 2.20 in an `ω`-saturated model, from `HasNewPointExtension` and `VFDimRankBound` (and, from (\*), `lemma_2_20_of_maxIdealNotInDcl`) | `lemma_2_20_of_isSat` | `GenericPoint` |
| Remark 2.21 (a) in an `ω`-saturated model, same hypotheses | `remark_2_21_a_of_isSat` | `GenericPoint` |
| Proof of (\*), the extension: every model of `TKVF` has an elementary extension with a point of `𝔪` outside `dcl_T(K ∪ Δ ∪ M)`; assumes the cited hypotheses of Theorem 2.13 and `TermContinuity` | `hasNewPointExtension` (with `stage0`, `Stage`, `exists_next`, `stageF`) | `NewPointExtension` |
| Proof of (\*), the discs: every open disc has a subdisc avoiding a given point, and one on which `rv ∘ t` is constant for a given `L_T`-term `t` | `exists_subDisc_avoid`, `exists_subDisc_rv`, `exists_subDisc_reqs` (with `InDisc`, `SubDisc`, `RVEq`) | `NewPointExtension` |
| Statement (\*) in an `ω`-saturated model | `maxIdealNotInDcl_saturated` | `NewPointExtension` |
| Remark 2.21 (d): `dim_K(A)` is well defined: two definable injections of `A` into powers of `K` have images of the same dimension in `K`; assumes the cited inputs of Remark 2.14 and `OminimalDimInvariant`, which is close to the statement (see below) | `remark_2_21_d` | `Remark221` |
| Rank toolkit for `cl_S = dcl_T(K ∪ Δ ∪ S ∪ -)`: exchange and Steinitz (from `VFDimRankBound`; `cl_S` is a pregeometry), the rank bound, generic points (from (\*)), spanning sequences, definable closure | `Indep`, `exchange`, `indep_le`, `KPartition.indep_le_fiber`, `indep_le_projectionDimension`, `exists_indep`, `exists_span`, `mem_dclKΔ_of_unique` | `DimensionRank` |
| `dim = dim_VF`: for a nonempty definable `A`, `dim(A)` is the projection dimension of `A`; `dim(∅) = ⊥` | `dimDef_eq_projectionDimension`, `dimDef_eq_bot_of_eq_empty`, `dimDef_eq_bot_iff` (with `DimHyp`) | `DimensionTheory` |
| **Remark 2.21 (b)**: `dim(A)` is the least `k` with a definable injection `A → VF^k × K^l` (`IsDefInj`); the lower bound and the upper bound separately | `remark_2_21_b`; `dimDef_le_of_isDefInj`, `exists_isDefInj` | `DimensionUpper`, `DimensionTheory` |
| **Remark 2.21 (c)**: a nonempty definable `A` has `dim(A) = 0` if and only if it has a definable injection into some `K^l` | `remark_2_21_c` | `DimensionUpper` |
| Behaviour of `dim`: under definable maps, injections and bijections; monotone; unions; fibrations (bound and additivity); products | `dimDef_image_le`, `dimDef_le_of_injOn`, `dimDef_eq_of_bijOn`, `dimDef_mono`, `dimDef_union`, `dimDef_fibration_le`, `dimDef_fibration_eq`, `dimDef_prod` (with `fiberSet`, `prodSet`) | `DimensionTheory` |
| Dimensions of examples: an `RV`-polydisc with `lg`-data `w ∈ KΔ^n` and frozen coordinates `F` (Section 3's `rvPolydisc w F`) has dimension `#{j ∉ F : w_j ≠ 0}`; a nonempty definable set of tuples in `KΔ` has dimension `0` | `dimDef_rvPolydisc` (with `rvPolydiscSet`, `definable_rvPolydisc`), `dimDef_eq_zero_of_KΔ`, `dimDef_le_zero_of_KΔ` | `DimensionExamples` |

The `L_TΓ`-formulas produced by Lemma 2.18 use `L_T` on `VF`, `vv`, and the order of `Γ`, with no
group operation of `Γ` (`FForm.IsTΓ`), so they lie in the two-sorted `L_TΓ`. The proof follows the
paper's induction on the complexity `μ`, organized as an induction on terms. For each innermost
`ζ(F)`, with `ζ` one of `vv`, `ac`, `π`, `exp`, `log`, the map `p` gets the coordinates `lg(F)`,
the indicator of `F = lg(F)`, and `ζ(F)`. These are the tuples `w_x`, `e_x`, `y_x` of the paper.
The base case adds the characteristic function of `A`.

The `L_TΓ`-formula `φ` of Lemma 2.18 carries the parameters of `A`: if `A` is defined with
parameters `c`, then `p` is definable over `c` (`Set.range c`) and `φ` has the parameters `c` besides
the values of `p`. The map of every `K`-partition is definable over its parameters
(`KPartition.definable`), and so is the map of the observation after the lemma
(`lemma_2_18_KΔ`). The paper leaves these parameters implicit, as it does throughout. Until
30 November 2026 the Lean statements gave the definability of `p` over all of `VF` only; they
were strengthened that day (recorded on 30 November 2026).

`dim_VF` of a subset of `VF^n` is generalized Euler's `projectionDimension` (Yin I,
Definition 2.25, for sets without `RV`-coordinates). `dim(p̄)` is `⊥` for `A = ∅`.

**The claim about `K ∪ Δ` and statement (\*).** Lemma 2.20 uses the claim
that parameters from `K ∪ Δ` cannot alter the `VF`-dimension of an `L_TΓ`-definable set, stated as
`GenericPointKΔ D`: an `L_TΓ`-definable set `B`, over parameters `s` and points of `KΔ`, has a point
`a` such that every `L_TΓ`-definable set over `s` and points of `KΔ` containing `a` has
`VF`-dimension at least `dim_VF(B)`. Given the claim, the paper's proof
(`dim(p̄) = dim(r̄) = dim(q̄)` with `r̄ = (p̄, q̄)`) is formalized. The paper proves the claim at the
end of the proof of Lemma 2.20, in a saturated model, in steps that are now all formalized
(modules `GenericPoint` and `NewPointExtension`).

1. `D_S = dcl_T(K ∪ Δ ∪ S)` is read as the `L_T`-substructure generated by `K`, `Δ = π(K)` and
   `S` (`dclKΔ`); since `T` is universal with quantifier elimination, it is the `T`-model
   generated. Statement (\*) is `MaxIdealNotInDcl`: `𝔪 ⊄ D_S` for every finite `S`.
2. **The claim from (\*)** (`genericPointKΔ_of_maxIdealNotInDcl`). A coordinate projection of `B`
   of dimension `d = dim_VF(B)` has interior, so it contains a box of open intervals (the paper
   uses a product of open discs). By (\*) and the affine maps `ε ↦ (l + r)/2 + ε(r - l)/2`, the box
   contains a point `u` with `u_j ∉ D_{s, u_1, …, u_{j-1}}`, and a point `a ∈ B` lies above it.
   An `L_TΓ`-definable set over `s` and `b' ∈ KΔ` that contains `a` has dimension at least `d`
   by the cited hypothesis `VFDimRankBound`, since `KΔ ⊆ dcl_T(K ∪ Δ)`.
3. **(\*) from saturation** (`maxIdealNotInDcl_of_isSat`). In an `ω`-saturated model, if
   `𝔪 ⊆ D_S`, the type `{x ∈ 𝔪} ∪ {∀ y, x ≠ t(S, ac(y), π(ac(y)))}` over `S` is not finitely
   satisfiable, so finitely many terms cover `𝔪`. That first-order property of `S` passes to every
   elementary extension. It fails in an elementary extension with a point of `𝔪` outside
   `dcl_T(K ∪ Δ ∪ M)` (`HasNewPointExtension`). Saturation is the explicit hypothesis
   `SaturatedExtension.IsSat M ℵ₀`: the type is over a finite set.
4. **The extension** (`hasNewPointExtension`, module `NewPointExtension`). As in the paper:
   `M = 𝕄₀ ≼ 𝕄₁ ≼ ⋯`, each `𝕄ₙ₊₁` an `|𝕄ₙ|⁺`-saturated elementary extension, and `𝕄_ω` their
   union (generalized Euler's direct limit of elementary embeddings); open discs
   `𝔟₀ = 𝔪 ⊇ 𝔟₁ ⊇ ⋯`, `𝔟ₙ₊₁` defined in `𝕄ₙ₊₁` with no point of `𝕄ₙ`; a common point `x` in a
   saturated elementary extension `𝕍` of `𝕄_ω`, so `x ∉ 𝕄_ω`; the `L_T`-closure `N` of
   `𝕄_ω ∪ {x}` in `𝕍` is an immediate extension of `𝕄_ω`. Hence `vv` and `ac` map `N` into
   `𝕄_ω`, and `N` is closed under `π`, `exp`, `log`, since these vanish off `K` and `K(N) ⊆ 𝕄_ω`.
   So `N` is an `L_TK`-substructure of `𝕍`, a model of `TKVF` with `K(N) = K(𝕄_ω)` and the same
   `π`, and `𝕄_ω ≼ N` by Theorem 2.13. Then `dcl_T(K(N) ∪ Δ(N) ∪ M) ⊆ 𝕄_ω ∌ x`.

   **The discs, as in the corrected paper.** The paper first took the immediacy of `VF(𝕄_ω)⟨x⟩` from
   Yin I, Corollary 3.16 (`rv` of an `𝕄_ω`-definable function is eventually constant on the discs).
   It now chooses the discs by saturation, with the monotonicity theorem, as the Lean proof does
   (corrected with the author's approval of 30 November 2026). Each disc `𝔟ₙ₊₁` is chosen by the
   saturation of `𝕄ₙ₊₁` (`exists_next`), so that `rv ∘ t` is constant on `𝔟ₙ₊₁` for every `L_T`-term
   `t` with parameters in `𝕄ₙ`. The type of such a disc over `𝕄ₙ` is finitely satisfiable: every
   open disc contains a smaller one on which `rv ∘ t` is constant (`exists_subDisc_rv`), because `t`
   is continuous on some subinterval (the monotonicity theorem, the cited hypothesis
   `TermContinuity`) and `rv` is locally constant away from `0`. Then `rv(t(x, m)) = rv(t(dₙ₊₁, m))`
   for parameters `m` in `𝕄ₙ`, where `dₙ₊₁ ∈ 𝕄_ω` is the center of `𝔟ₙ₊₁`. Corollary 3.16, and the
   valuation and residue properties, are not needed. The expansion of the immediate extension to a
   model of `TKVF` is not built by hand: it is the substructure generated in `𝕍`. The statement is
   unchanged.

`VFDimRankBound` is the half of the rank characterization of `dim_VF` that holds in every model:
if `B ⊆ VF^n` is defined by an `L_TΓ`-formula with parameters `c`, and `a ∈ B` has `d`
coordinates, each outside the `L_T`-substructure generated by `c` and the earlier ones, then
`dim_VF(B) ≥ d`. The paper cites the discussion after Yin I, Definition 2.25. The sources are
Macpherson–Marker–Steinhorn 2000, Theorem 4.12 (topological dimension equals `dcl`-rank in weakly
o-minimal theories), applied to the weakly o-minimal `T_convex` (van den Dries–Lewenberg 1995,
Corollary 3.14), together with two facts: `L_TΓ`-definable sets are definable in `(VF, 𝒪)` over the
same parameters (the `Γ`-quantifiers range over `vv(VF) = K`, and `vv x ≤ vv y` is definable from
`𝒪`), and `dcl` in `T_convex` is `dcl_T`. generalized Euler takes the same theorem of Macpherson,
Marker and Steinhorn as a hypothesis (`vfDimension_eq_max_fiber_rank`). The formulation is ours.
It is not a result of van den Dries alone; **the author approved it as a cited hypothesis on
28 November 2026.**

**Remark 2.21 (b), (c) and the behaviour of `dim`** (decision D7 reversed by the author on
29 November 2026). The paper gives no proof; it refers to Yin I, Lemma 2.26. The proof follows
the rank route of generalized Euler's `isLeast_definableMixedEmbeddingArities` and is written out
in [TARGETS.md](TARGETS.md). It needs no new cited hypothesis. `cl_S(X) = dcl_T(K ∪ Δ ∪ S ∪ X)`
has the exchange property because of `VFDimRankBound`: otherwise a point of the graph of an
`L_T`-term function would have two independent coordinates, and the graph, which has empty
interior in `VF^2`, would have projection dimension `2`. So `cl_S` is a pregeometry (generalized
Euler's `matroidOfExchangeClosure`). A generic point of a definable set (from (\*)) then shows that
`dim(A)` is the projection dimension of `A` itself, and that a definable injection
`A → VF^k × K^l` forces `dim(A) ≤ k`. Conversely, if `dim(A) ≤ d`, every point `x` of `A` is
`t(c, p(x), x_e)` for a `K`-partition `p` with parameters `c`, a tuple `t` of `L_T`-terms and at
most `d` coordinates `x_e`. By `ω`-saturation finitely many `(e, t)` suffice, and
`x ↦ (x_e, K-coordinates of p(x), index of (e, t))` is the injection. A definable injection is a
total map `f : VF^n → VF^k × VF^l` with `L_TK`-definable graph, injective on `A`, with
`f(A) ⊆ VF^k × K^l`. The behaviour of `dim` is stated for maps with definable graph
`{(x, y) | y = f(x)}` in coordinates `Fin n ⊕ Fin n'`, the form of Section 3's `DefFun`.

`remark_2_21_d` assumes definable injections of `A` into powers of `K`. By Remark 2.21 (c)
(`remark_2_21_c`), `dim(A) = 0` provides them; the form for `dim(A) = 0`, with the function `dimK`,
is `remark_2_21_d_dim` (`DimensionK`, below). The cited `OminimalDimInvariant` is close to the
statement: it is the invariance of dimension under `L_exp(K)`-definable bijections inside `K`.
What `remark_2_21_d` adds is the passage through Remark 2.14: the two images, and the bijection
between them, are `L_exp(K)`-definable (recorded on 30 November 2026).

### Added on 30 November 2026

Each result below compiles without `sorry`, and `#print axioms` shows only `propext`,
`Classical.choice` and `Quot.sound`. No new cited hypothesis.

| Manuscript | Lean (`PseudoExp.Section2`) | Module |
| --- | --- | --- |
| Notation 2.16: `lg(A) ⊆ KΔ(A)` for every `A` | `lg_image_subset_KΔrel` | `Notation216` |
| Corollary 2.15, second sentence: the substructure generated by `A` is `dcl(A)`; assumes the cited hypotheses of Theorem 2.13 | `tkClosure_eq_closure`, `mem_tkClosure_iff_definable`, `exists_term_of_uniquely_definable_TKVF` | `Notation216` |
| Notation 2.16: `dcl_K(A)` is the definable closure of `Ȧ ∪ Ä` in the `T_exp`-model `K`, for every `A`, `∅` included | `dclK_eq_image_closure`, `mem_dclK_iff_definable` (with `dclKGen`) | `Notation216` |
| In a universal theory with quantifier elimination whose language has a closed term, the substructure generated by any set, possibly empty, is its definable closure (generalized Euler's form assumes the set nonempty) | `mem_closure_iff_definable_of_term`, `exists_term_of_uniquely_definable_of_term` | `Notation216` |
| Corollary 2.6, the prime model described, in `TKVF`: `P` is generated by `R ∪ π(R)` with `R = dcl_K(∅)`, `K(P) = R`, `vv(P) = R`; assumes `ValuationalStep` | `corollary_2_6_description` | `PrimeModel` |
| Corollary 2.6: `P` is independent of the model (it embeds into every model onto its `P`); the uniqueness in Lemma P for this `R`; assumes the cited hypotheses of Theorem 2.13 | `corollary_2_6_unique` | `PrimeModel` |
| Theorem 2.13: a prime model exists once `TKVF` has a model | `exists_prime_model_TKVF` | `PrimeModel` |
| Setting paragraph, read semantically (see below): the models of the `L_TΓ`-theory, the proper `T`-convex pairs, expand uniquely, up to isomorphism over `VF`, to models of `TCVF` (generalized Euler's `TCVFAxioms`); assumes `TConvexQE` and the cited `TCVFExpansionInputs`, and, for existence, that the order on `E` agrees with the powers | `TCVFΓModel`, `exists_canonical_TCVF`, `tcvf_expansion_unique`, `tcvf_expansions_iso`, `canonicalQEModel_eq` | `TCVFGamma` |
| The order on `E` agrees with the powers (`e > 0` exactly when `x^e > 1` for `x > 1`); then the powers with positive exponent are strictly increasing, by o-minimality | `PowersMatchOrder`, `strictMono_pow_of_powersMatchOrder` | `TCVFGamma` |
| Theorem 2.13: a `TKVFModel` makes `TKVF` satisfiable (Section 1 supplies one: `isSatisfiable_TKVF_an`) | `TKVFModel.isSatisfiable` | `PrimeModel` |
| Lemma P, uniqueness: for models `N`, `V` of `TKVF` and an `L_exp`-embedding `σ₀` of a `T_exp`-submodel `R` of `K(N)` into `K(V)`, the substructures generated by `R` and `σ₀(R)` are isomorphic over `σ₀`; assumes the cited hypotheses of Theorem 2.13 | `lemma_P_unique` (with `exists_equiv_of_map_eq`, `tkFun_elementary`) | `LemmaPUnique` |
| Remark 2.21 (d) for `dim(A) = 0`: the function `dim_K`; `A` injects into a power of `K` and `dim_K(A)` is the dimension of the image under every such injection; in the setting `DimHyp`, with the cited inputs of Remark 2.14 and `OminimalDimInvariant` | `TKVFModel.dimK`, `TKVFModel.remark_2_21_d_dim`, `TKVFModel.remark_2_21_d_isDefInj` (with `kImage`, `edef_of_definable`) | `DimensionK` |
| Before Remark 2.4 and Notation 2.16: `RV` is generalized Euler's `RV 𝒪`; `rv(lg a) = rv a` in `RV₀ 𝒪`; `sn` on `RV 𝒪`, a section of `rv` | `SignedValuedData.oneAddMaximal_eq_principalUnitGroup`, `rvEquiv`, `rv_eq_rvEquiv`, `rv_lg`, `existsUnique_sn_RV` | `RVBridge` |

### Recorded on 30 November 2026

* **Remark 2.3 (a).** The `L_T`-structure of `𝕜` is van den Dries–Lewenberg's residue structure,
  cited through generalized Euler's `TConvexResidueModel`; without it the claim would be about the
  structure transported from `K` and trivial. **(e)**: only the `TKVF` form is formalized
  (`TKVF.substructure_models`, decision D6).
* **Theorem 2.13 and Corollary 2.6.** Their statements, and every result about a model of `TKVF`
  or `TCVF^♭`, would hold vacuously if there were no model. Section 1 builds one for the paper's
  example (`isSatisfiable_TKVF_an`, `exists_model_TCVFflat_an`), so they do not. Completeness and
  the existence of a prime model assume a model explicitly. See "A model of the setting".
* **The example after Definition 2.2**, that the field of exponents can be larger than `ℚ` (`ℝ`
  for `ℝ_an` expanded by all real power functions, after Miller), is illustrative and used by no
  result; it is not formalized.
* **Remark 2.3, first clause**: (Ax♭ 1) and (Ax♭ 2) are universal. This holds by construction:
  their sentences are universal closures of quantifier-free formulas (`flatClosedAx` and the cases
  `vvK`, `acZero`, …, `acCongr` of `flatSingleAx` in `TCVFflat`; `closedAx` and `singleAx` in
  `TKVF`). No separate statement is proved.
* **Remark 2.4** is motivation only, with no target: the author's decision of 30 November 2026,
  confirming the formalization's reading; the paper is unchanged.
* **Notation 2.16, `dcl_K(∅)`.** `mem_dclK_iff_definable` holds for every `A`, the empty set
  included. Until 30 November 2026 it assumed `A` nonempty, following generalized Euler's
  `mem_termClosure_iff_definable_singleton`; a closed term of `L_exp` now makes the generated
  substructure nonempty instead (`mem_closure_iff_definable_of_term`). So `dcl_K(∅)`, the prime
  model of `T_exp` read inside `K` in Corollary 2.6, is the set of elements of `K` definable
  without parameters.
* **Remark 2.14, last sentence**, that Corollary 2.15 is not available for `TCVF^♭`, stays not
  formalized: the author's decision of 30 November 2026, confirming the formalization's choice;
  the paper is unchanged. The sentence is correct. In a model whose `K` is larger than the prime
  model of `T_exp` (a saturated model, or the `M^♭` of Section 1's Hahn model), `acπ⁻¹ : K → Γ₀`
  is definable, but for `c ∈ K` outside the prime model `acπ⁻¹(c)` is not in the substructure
  generated by `c`, whose `Γ`-part is the prime model of `T_exp`. So `acπ⁻¹` is not given
  piecewise by terms.
* **The setting paragraph is read semantically.** The paper now names the `L_TΓ`-theory: it is
  `T_convex` read in `L_TΓ` (`VF` a model of `T`, `vv` a signed valuation onto `Γ₀` whose valuation
  ring is proper and `T`-convex), and Definition 2.2 refers to it (corrected with the author's
  approval of 30 November 2026). `TCVFΓModel` is the class of its models, given as the proper
  `T`-convex pairs `(K, O)`: it has no sort `Γ`, and the sentences in `L_TΓ` are not written down.
  These are the models of `T_convex` in the language of `O`, which is first-order (`TConvexQE`). The
  `L_TΓ`-part of `TCVF^♭` is axiomatized directly in `TCVFflat`.
* **The order on `E`** must agree with the powers (the author's decision of 30 November 2026). The
  axioms of `TCVF` use the order of `E` only through `0 < e`, in the clause that `P_e` preserves
  strict order for `e > 0`. `PowersMatchOrder` asks that `e > 0` hold exactly when `x^e > 1` for
  `x > 1`, in every model of `T`. Under it the powers with positive exponent are strictly
  increasing (`strictMono_pow_of_powersMatchOrder`), so this is no longer a cited input, and
  `exists_canonical_TCVF` assumes it. Uniqueness (`tcvf_expansion_unique`, `tcvf_expansions_iso`)
  holds for any order on `E`. The paper now says that `ℰ` is an ordered subfield of `ℝ`, since `ℝ`
  is a `T`-model (corrected with the author's approval of 30 November 2026). With the order of `ℝ`
  the condition holds in the `T`-model `ℝ`, and so in every model, as `T` is complete; for `ℰ = ℚ`
  Section 1 proves it (`powersMatchOrder_TanD`).
* **Corollary 2.15.** The functions are total and single-valued, `f : VF^n → VF`; partial
  functions are made total (`totalize`), and maps into `VF^m` are treated coordinate by
  coordinate.
* **Remark 2.21 (b), (c)** are stated for nonempty `A`: `dim(∅) = ⊥`, while `∅` injects into `K^0`.
  The paper now restricts both to nonempty `A` (corrected with the author's approval of 30 November
  2026).
* **`Lemma328` stays cited** (the author's decision, 30 November 2026): Lemma 3.28 of Yin I is
  formalized in generalized Euler (`definable_almost_contraction`), and no bridge to that
  formalization is built.
* **Setting.** The fields `complete`, `polynomiallyBounded` and `exponents_full` of `Hypogenous`
  are used by no result of Section 2.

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
`SaturatedExtension.IsSat V (max ℵ₀ |N|)⁺`. Theorems 2.5 and 2.13 are therefore stated for a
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
* Some definitions of generalized Euler have no exposed body, `IsTConvex` among them. Sixteen
  modules read `Section2.ConvexLanguage` with `import all`, and two (`KModel`, `PowerRemarks`) read
  `Section2.FieldCellTransfer` the same way. `PowerRemarks` also reads Section 2's own
  `FinitenessClaim` with `import all`. This changes nothing in generalized Euler.

## Cited hypotheses

Each published result that is used but not formalized is an explicit, named hypothesis. Some come
from generalized Euler, which already states them as hypothesis structures. Decision D8: results of
van den Dries (including joint work) may be taken as given.

| Source | Used in | Lean hypothesis | State |
| --- | --- | --- | --- |
| van den Dries–Lewenberg 1995, Theorem 3.10 (QE of `T_convex`) | Theorem 2.13, final stage, and through it every result that uses quantifier elimination in `TKVF` or `TCVF^♭`: Theorem 2.5, Corollaries 2.6 and 2.15, Proposition 2.9, Remark 2.14, Lemma P (uniqueness), Lemmas 2.18 and 2.20, Definition 2.19 (the claim), Remark 2.21; also the setting paragraph (the models of `T_convex`) | `TConvexQE` (`QEFinalStage`) | stated, used |
| van den Dries–Lewenberg 1995, §3 (proof of Theorem 3.10), with van den Dries 1997, §5 (Wilkie inequality): the residual one-generator extension | Theorem 2.13, construction (★), and through it the results listed for `TConvexQE` except the setting paragraph | `ResidualStep` (`StarPrelim`) | stated, used |
| Same sources: the valuational one-generator extension | Theorem 2.13, construction (★), and through it the results listed for `TConvexQE` except the setting paragraph; alone, Lemma P, Notation 2.16 (a) and the description of the prime model in Corollary 2.6 | `ValuationalStep` (`StarPrelim`) | stated, used |
| Marker–Steinhorn 1994 (definable types over a tame elementary submodel) | Lemmas 2.7, 2.8, and through them Proposition 2.9, Remark 2.14, Definition 2.19 (the claim) and Remark 2.21 (d) | `MarkerSteinhornTame` (`KTraces`) | stated, used |
| van den Dries–Lewenberg 1995, Theorem 2.12 and Remark 2.16 (residue field and sections) | Remark 2.3 | `TConvexResidueModel` (generalized Euler) | stated there, used |
| van den Dries 1997, Theorem A (induced structure on the residue field), read through `res : K ≅ 𝕜` | Proposition 2.9, and through it Remark 2.14, Definition 2.19 (the claim) and Remark 2.21 (d) | `TheoremA` (`Prop29Cited`) | stated, used |
| van den Dries 1997, Proposition 5.8, second half (definable maps from the value group to the residue field have finite image) | Proposition 2.9, finiteness claim, and through Proposition 2.9 Remark 2.14, Definition 2.19 (the claim) and Remark 2.21 (d) | `Prop58b` (`Prop29Cited`) | stated, used |
| van den Dries 1998, Chapters 3–4 (cell decomposition: a definable set with empty interior is covered by finitely many graphs) | Proposition 2.9, `lemmaV`, and through Proposition 2.9 Remark 2.14, Definition 2.19 (the claim) and Remark 2.21 (d) | `CellCover` (`Prop29Cited`) | stated, used |
| Yin I, Lemma 3.28 (`rv`-contractibility away from a set of lower dimension), for `L_T`-terms on polydiscs over nonzero residues | Proposition 2.9, `lemmaV`, and through Proposition 2.9 Remark 2.14, Definition 2.19 (the claim) and Remark 2.21 (d) | `Lemma328` (`Prop29Cited`) | stated, used |
| van den Dries 1998, Chapter 4 (invariance of o-minimal dimension under definable bijections; o-minimal dimension is the projection dimension) | Remark 2.21 (d) | `OminimalDimInvariant` (`Remark221`) | stated, used |
| Yin I, discussion after Definition 2.25, as cited in the proof of Lemma 2.20 (Macpherson–Marker–Steinhorn 2000, Theorem 4.12, with van den Dries–Lewenberg 1995, Corollary 3.14) | Lemma 2.20, the claim about `K ∪ Δ`; Remark 2.21 (b), (c), (d) for `dim(A) = 0` (`remark_2_21_d_dim`) and the behaviour of `dim` (through exchange for `cl_S` and the rank bound, in `DimHyp`) | `VFDimRankBound` (`GenericPoint`) | stated, used; approved by the author (28 November 2026) |
| Yin I, Remark 2.3 (the function symbols of `L_T` have uniform definitions from function symbols continuous in every model); van den Dries–Lewenberg 1995, Theorem 2.12 and Remark 2.16 (the residue field of a proper `T`-convex pair is a model of `T`, with matching continuous functions and residue sections); van den Dries 1998 (the named power functions are continuous) | Setting paragraph: the `L_TΓ`-theory and its unique expansion to `TCVF` | `TCVFExpansionInputs` (`TCVFGamma`) | stated, used; approved by the author (30 November 2026) |
| van den Dries 1998, Chapter 3, (1.2) (the monotonicity theorem), through its consequence: a function given by an `L_T`-term in one variable, with parameters, is continuous on some open subinterval of every nonempty open interval | Lemma 2.20, proof of (\*): the discs; through (\*), Remark 2.21 (a), (b), (c), (d) for `dim(A) = 0` (`remark_2_21_d_dim`) and the behaviour of `dim` (in `DimHyp`) | `TermContinuity` (`NewPointExtension`) | stated, used |

The formulations of `ResidualStep` and `ValuationalStep` are ours. On the author's instruction
(28 November 2026) they were reviewed against the sources in the formalization and kept. Both are
stated in models of `TKVF`, for an `L_T`-substructure `D` of `N` and an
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

The formulations of `TheoremA`, `Prop58b`, `CellCover`, `Lemma328` and `OminimalDimInvariant`
are ours. On the author's instruction (28 November 2026) they were reviewed against the sources in
the formalization and kept. In a model of `TKVF`, residues are points of `K` and values are positive
points of `K` (through `|vv|`). A set of such tuples is "definable in `(VF, 𝒪)`" when the set of
`VF`-tuples lying over it is definable in the `T_convex`-reduct (`SDef`; `KDef` for residues
only).

* `TheoremA`. A set of residue tuples definable in `(VF, 𝒪)` is `L_T(K)`-definable in `K`.
* `Prop58b`. If `B` is a set of values and `h` maps `B` to residues, with graph definable in
  `(VF, 𝒪)`, then `h(B)` is finite.
* `CellCover`. In a model of `T`, a definable `V ⊆ A^(m+1)` that contains no nonempty open box is
  covered by finitely many graphs of definable functions, each in one coordinate.
* `Lemma328`. For an `L_T`-term `t(x, a)` there is a set `V` of residue tuples, definable in
  `(VF, 𝒪)` and containing no nonempty open box, such that on the polydisc over a tuple `X ∉ V`
  of nonzero residues, `vv t` and `ac t` are constant.

Yin I, Lemma 3.28, is formalized in generalized Euler in its sorted `(VF, RV)` setting
(`DefinableContraction.definable_almost_contraction`), with hypotheses of its own. A bridge from a
model of `TKVF` to that setting is not built, so the lemma enters here as the named hypothesis
`Lemma328`, restricted to what the proof uses. Corollary 3.16 of Yin I is not used, in Lean or in
the corrected paper: in the proof of (\*) the discs are chosen so that `rv` of the relevant terms is
constant on them (see above).

## Hand-over

- **Done in this round (28 November 2026):** Theorem 2.13 in full (QE, completeness, prime model),
  Corollary 2.15 for `TKVF` (with and without parameters), Notation 2.16 (a) with Lemma P,
  Remark 2.17 (top terms), Remark 2.3 (a) as an `L_T`-isomorphism, Proposition 2.9 (core, with
  the finiteness claim, and for `TCVF^♭`), Remark 2.14, Theorem 2.5, Corollary 2.6, Lemma 2.18 and
  the observation after it, the paragraph after Definition 2.2 ((a) and (b)),
  Definition 2.19 with its claim, Remark 2.21 (d), and, in `ω`-saturated models, Lemma 2.20 and
  Remark 2.21 (a), with statement (\*) and the construction in its proof (`lemma_2_20_saturated`,
  `remark_2_21_a_saturated`). All rest
  on the cited hypotheses listed above. The theory `TCVF^♭` is built as in the paper, and its
  models are shown to be those of `TKVF` (`exists_flatIso_of_models`). The formulations of the
  cited hypotheses from van den Dries were reviewed and kept; `VFDimRankBound`, which is not a
  result of van den Dries alone, was approved by the author.
- **Done on 29 November 2026** (decision D7 reversed by the author): Remark 2.21 (b), both
  directions of (c), `dim = dim_VF` for definable sets, and the behaviour of `dim` that Section 4
  needs (images, injections, bijections, inclusion, unions, fibrations, products, `RV`-polydiscs,
  sets in `KΔ`), in
  `ω`-saturated models under `DimHyp` (modules `DimensionRank`, `DimensionTheory`,
  `DimensionUpper`, `DimensionExamples`). No new cited hypothesis.
- **Done on 30 November 2026** (author's instruction): generalized Euler pinned at release v1.0.2,
  commit `1a631ea` (previously `b2682573`), for its corrections of `IsOMinimalFieldTheory` and
  `ResidueSectionsOnElementaryPullbacks`. Same Mathlib revision and toolchain. Section 2 builds
  with no change to its statements, and the axioms of its main results are unchanged;
  `isOMinimalOrderedFieldTheory_of_isOMinimalFieldTheory` relates the corrected predicate to
  `Hypogenous.ominimal`.
- **Done later on 30 November 2026** (author's instruction): generalized Euler pinned at release
  v1.0.4, commit `fc88d5f`, for its repairs of the Macpherson–Marker–Steinhorn dimension inputs
  and of `RestrictedAnalyticHahnFacts.universal`, none of which Sections 1–4 reach. The move was
  made in the manifests of all four sections at once. Same Mathlib revision and toolchain;
  Section 2 builds with no change to its statements, and every declaration uses only `propext`,
  `Classical.choice` and `Quot.sound`.
- **Done on 30 November 2026** (author's instruction to repair the open items of Section 2):
  `lg(A) ⊆ KΔ(A)`; `tkClosure` and `dclK` as the definable closures (Corollary 2.15,
  second sentence; Notation 2.16); the description and uniqueness of the prime model
  (Corollary 2.6) and its existence given a model (Theorem 2.13); Remark 2.21 (d) for
  `dim(A) = 0` with `dimK`; `RV` and `sn` on generalized Euler's `RV 𝒪`; the uniqueness in
  Lemma P (`lemma_P_unique`); the `L_TΓ`-theory and its unique expansion to `TCVF` (`TCVFGamma`,
  with the cited inputs approved by the author). The other items are
  recorded above ("Recorded on 30 November 2026") and in TARGETS.
- **Done later on 30 November 2026** (the author's decisions after a second reading of Sections
  2–4 against the manuscript): the order on `E` must agree with the powers (`PowersMatchOrder`),
  and the strict monotonicity of the powers is proved from it instead of being cited; Lemma 2.18,
  its observation and `KPartition` give the definability of `p` over the parameters `c`;
  `TKVFModel.isSatisfiable`, through which Section 1 has since built the model
  (`isSatisfiable_TKVF_an`);
  the semantic reading of the setting paragraph, the last sentence of Remark 2.14, and the
  closeness of `remark_2_21_d` to `OminimalDimInvariant` are recorded. `tcvf_expansions_iso` no
  longer assumes `TCVFΓModel`: it compares both expansions with the canonical model built from the
  first.
- **Done at the end of 30 November 2026** (after a further reading of the formalization): the
  records now point to Section 1's model (`isSatisfiable_TKVF_an`, `exists_model_TCVFflat_an`,
  `isComplete_TKVF_an`); the universal reading of `T` and `T_exp` and decisions D1, D2 are
  recorded; `mem_dclK_iff_definable` holds for `A = ∅` as well; the example after
  Definition 2.2, the first clause of Remark 2.3 and Remark 2.4 are recorded; stale lines in
  TARGETS and REUSE are corrected.
- **Done at the end of 30 November 2026** (the author approved corrections to the paper that
  follow the formalization): the setting paragraph names the `L_TΓ`-theory as `T_convex` read in
  `L_TΓ`, and Definition 2.2 refers to it; `ℰ` is an ordered subfield of `ℝ`; the proof of (\*)
  in Lemma 2.20 chooses the discs by saturation with the monotonicity theorem; Remark 2.21 (b),
  (c) are restricted to nonempty sets. The author decided that the last sentence of Remark 2.14
  stays not formalized and that Remark 2.4 is motivation only; the paper is unchanged there. The
  records say so.
- **Next steps:** none open among the items of 30 November 2026. `Lemma328` stays cited by the
  author's decision. Lemma 2.20 and Remark 2.21 rest on cited hypotheses only.
- **Corrected in the paper with the author's approval of 30 November 2026:** the proof of (\*)
  chooses the discs by saturation, with the monotonicity theorem, instead of using Yin I, Corollary
  3.16, as the Lean proof does (see "The extension" above). The cited monotonicity theorem
  `TermContinuity` (van den Dries 1998) falls under decision D8.
- **Local setup:**
  - `.lake/packages` was filled from builds already made at the same revisions. Only one module
    of generalized Euler had to be rebuilt.
  - A fresh checkout fetches Mathlib's cache and the generalized Euler clone with `lake update`,
    then builds generalized Euler's sections 2 and 3.
- **Arguments checked by hand only, to be treated as proof plans:**
  - in the proof of Theorem 2.5, the `ℰ`-subspace step (now formalized in `TKVF`, under
    `ValuationalStep`; see above);
  - the finiteness claim at the end of the proof of Proposition 2.9 (now formalized, under
    `TheoremA` and `Prop58b`; see above);
  - statement (\*) in the proof of Lemma 2.20, with its use there and in Remark 2.21 (now
    formalized; the immediacy step is proved by choosing the discs by saturation, see above);
  - the expansion of the Hahn field after Definition 2.2 (not formalized: Section 1 takes the
    field of exponents `ℚ`, its decision S3; see D5).

  A failure of any of these in Lean is reported to the author. The target is not changed.
