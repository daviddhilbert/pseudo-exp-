# Section 2 · Quantifier elimination: targets

This file lists every numbered item of Section 2 of the paper. For each one it gives the intended
Lean statement and the prerequisites, and it says where each prerequisite comes from. What is already proved is listed
in the README, and those items are marked **proved** below. Every item now has a Lean statement,
or is recorded as not formalized. Some entries keep the first plan, marked "first sketch" or "first
plan"; their status gives the names in the code. No statement is weakened without the author's
approval.

The statements follow the corrected manuscript that the author approved. Notation is the author's.

## How prerequisites are marked

| Mark | Meaning |
| --- | --- |
| **import** | Already proved, without `sorry`, in a sibling package. It is imported as is. It may carry that package's own cited hypotheses, which are listed in [REUSE.md](REUSE.md). |
| **bridge** | To be proved here. It links our structures to a sibling package's structures, or it is a small lemma with a complete argument in the paper. |
| **cited** | A published result that is not formalized. It is taken as an explicit, named hypothesis structure and listed in the README. |
| **plan** | To be proved here, following the paper's proof. **plan (hand)** means the argument was added during the revision and has been checked by hand only. It is treated as a proof plan, and if it fails in Lean, that is reported to the author. |
| **open** | A claim the paper states without a proof or a proof sketch. It needs a proof plan, or the author's decision to leave it out. |

## Standing setting

- `T` is a hypogenous `L_T`-theory, and `T_exp` is the epigenous `L_exp`-theory of `(ℝ, exp, log)`.
  `L_T` is a functional language. See decision D1 in [REUSE.md](REUSE.md) on how "hypogenous" is
  formalized.
- `ℰ` is the field of exponents of `T`. It is given as a field `E` together with `L_T`-formulas
  `graph r` that define the power functions `x ↦ x^r` on positive elements in every model of `T`.
  This follows generalized Euler's `NamedFieldPowers`. In the paper `ℰ` is an ordered subfield of
  `ℝ`, since `ℝ` is a `T`-model (said explicitly since 30 November 2026, with the author's
  approval); where the order of `E` is used, the Lean asks that it agree with the powers
  (`PowersMatchOrder`, see the setting paragraph).
- "Definable" means definable with parameters in a stated set `A`. The base `A` stays visible in
  every statement.
- From Corollary 2.6 on, the paper works in a sufficiently saturated model `𝕌`. The Lean
  statements assume saturation only where it is used, through generalized Euler's
  `SaturatedExtension.IsSat`: `ω`-saturation (`IsSat M ℵ₀`) for Lemma 2.20 and Remark 2.21 (in
  `DimHyp`). The proofs of Theorems 2.5 and 2.13 build saturated elementary extensions themselves,
  so those statements hold in every model. Each item records whether saturation is used.
- **`T` and `T_exp` are read as universal axiomatizations** (**recorded** on 30 November 2026).
  `Hypogenous.universal` and `Epigenous.universal` are Mathlib's syntactic `Theory.IsUniversal`:
  every sentence is universal. So `T` and `T_exp` are sets of universal sentences that decide every
  sentence, not the sets of all sentences true in a model, which contain `∃ x, x = x`. In the
  paper's example they are the universal parts of `Th(ℝ_an^D)` and `Th(ℝ_an^D, exp, log)`, which
  axiomatize the complete theories by van den Dries–Macintyre–Marker 1994. The author approved
  this reading on 30 November 2026 (Section 1, decision S1). See the README, together with D1
  and D2.
- Three fields of `Hypogenous` are used by no result of Section 2: `complete`,
  `polynomiallyBounded` and `exponents_full` (**recorded** on 30 November 2026). They are
  kept because the paper's notion of a hypogenous theory includes them.

## Unnumbered setting paragraph: `L_TΓ` and the `L_TΓ`-reduct of `TCVF`

- **Statement.** `L_TΓ` is two-sorted: `VF` with `L_T`, and `Γ` with the multiplicative
  ordered-group language and `0`. The function symbol `vv : VF → Γ₀` is the signed valuation. The
  `L_TΓ`-theory `TCVF` is `T_convex` read in `L_TΓ`: `VF` is a model of `T`, and `vv` is a signed
  valuation onto `Γ₀` whose valuation ring `O` is proper and `T`-convex. Every model of it expands
  uniquely (up to isomorphism) to a model of `TCVF` in `L_{T RV}`. (The paper names the theory so
  since 30 November 2026, with the author's approval; before, it only asserted that such a theory
  exists.) As formalized, the statement is read semantically (see below): the first-order axioms
  in `L_TΓ` are not written down.
- **Lean.** `structure TCVFΓModel`, a semantic class: the proper `T`-convex pairs `(K, O)`. The
  first plan also had a two-sorted `TCVFΓ : SortedTheory LTΓ` with `models_TCVFΓ_iff`; it was not
  built (see the status). The expansion goes to generalized Euler's canonical structure on
  `(VF, RV₀ O)`, with `O = {x | |vv x| ≤ 1}`, and comes with a uniqueness statement.
- **Prerequisites:**
  - the T-convex structure `IsTConvex`, `convexLanguage`, `canonicalStructure` (**import**);
  - the identification of `Γ` with signed values, `RV/K⁺`, via `SignedValue` (**import**, then **bridge**);
  - first-order axioms for the reduct (**bridge**).
- **Status: proved in the semantic reading** (30 November 2026): the class of models, not the
  first-order axioms of the statement. From generalized Euler (release v1.0.2 when it was proved;
  the pin is now commit `12da2d7`, after v1.0.4), assuming
  `TConvexQE` and the cited `TCVFExpansionInputs` (approved by the author on 30 November 2026)
  (`TCVFGamma`). The models of the `L_TΓ`-theory are the proper `T`-convex pairs `(K, O)`
  (`TCVFΓModel`): a model of `T` with a `T`-convex, nontrivially valued valuation ring `O`, which
  determines `vv : VF → Γ₀` up to isomorphism of `Γ`; these are the models of `T_convex`. The
  models of `TCVF` are generalized Euler's `TCVFAxioms` (Yin I, Definition 2.7). Existence: the
  canonical expansion on `(K, RV₀ O)` is a model with valuation ring `O`
  (`exists_canonical_TCVF`). Uniqueness: every expansion on sorts `K`, `R` with valuation ring `O`
  is isomorphic to it by a map that is the identity on `VF` (`tcvf_expansion_unique`), so any two
  are (`tcvf_expansions_iso`); a canonical model satisfying `TCVF` is determined by its field,
  order, `L_T`-structure and ring (`canonicalQEModel_eq`). The proofs apply
  `TCVFAxioms.exists_canonicalQEModel` and `CanonicalQEModel.tcvfAxioms_of_satisfiesTCVF`. The
  statements assume an order on the field of exponents `E` (in the paper, `ℰ` is an ordered
  subfield of `ℝ`). `TCVF^♭`
  itself is still axiomatized directly (Definition 2.2).
- **The setting paragraph is read semantically** (**recorded** on 30 November 2026).
  `TCVFΓModel` is the class of models of the theory that the paper names, `T_convex` read in
  `L_TΓ`, given as the proper `T`-convex pairs; it has no sort `Γ`, and the sentences in `L_TΓ` are
  not written down. Its models are those of `T_convex` in the language of `O`, which is
  first-order (`TConvexQE`). The `L_TΓ`-part of `TCVFflat` is axiomatized directly
  (Definition 2.2).
- **The order on `E` agrees with the powers** (the author's decision of 30 November 2026). The
  axioms of `TCVF` use the order of `E` only through `0 < e` (`P_e` preserves strict order for
  `e > 0`). `PowersMatchOrder`: in every model of `T`, `e > 0` exactly when `x^e > 1` for all
  `x > 1`. From it and o-minimality, the powers with positive exponent are strictly increasing
  (`strictMono_pow_of_powersMatchOrder`, through `pw_strictMonoOn_or_strictAntiOn`); this was a
  field `mono` of the cited `TCVFExpansionInputs` and is now proved. `exists_canonical_TCVF`
  assumes `PowersMatchOrder`. Uniqueness holds for any order on `E`; `tcvf_expansions_iso`
  compares both expansions with the canonical model built from the first, and no longer assumes
  `TCVFΓModel`. In the paper `ℰ` is an ordered subfield of `ℝ` (corrected with the author's
  approval of 30 November 2026); with the order of `ℝ`, `PowersMatchOrder` holds in the `T`-model
  `ℝ` and so in every model, as `T` is complete (proved for `ℰ = ℚ` in Section 1,
  `powersMatchOrder_TanD`).

## Definition 2.1 · the language `L_TΓ^♭`

- **Statement.** `L_TΓ^♭` extends `L_TΓ` by:
  - a unary predicate `K` on `VF`;
  - `ac : VF → VF`;
  - `π : Γ₀ → VF`;
  - a copy of `L_T` on `Γ`, merged with the ordered-group language;
  - `exp, log` on `Γ`;
  - `exp, log` on `VF`.
- **Lean (first sketch; the names in the status are those of the code).** `inductive Sort2 | vf | gam`, and `LTΓflat L` as a typed signature over `Sort2`. The
  `Γ`-sort symbols are the `L_T` symbols, and the group multiplication and order are the `L_T`
  terms and relation for `·` and `≤` (as in generalized Euler's `OrderedFieldTerms`).
- **Prerequisites:** a sorted syntax and semantics over an arbitrary sort type, with a tagged
  one-sorted encoding for compactness (**bridge**: rewritten here on the pattern of generalized
  Euler's `SortedSyntax` and `Tagged*`, which are fixed to the sorts `vf`, `rv`).
- **Status: done**, in a different form (`FlatSyntax`). `FSort` (`vf`, `g`), `FTerm L nv ng s`
  and `FForm L nv ng`, with `nv`, `ng` free variables of each sort. The symbols are those listed
  above, with the `Γ`-sort symbols the `L_T`-symbols (`funG`, `relG`). Compactness comes from the
  translation `FForm.toTK` into `L_TK` (`FlatCompactness`), not from a tagged encoding.

## Definition 2.2 · the theory `TCVF^♭`

- **Statement.** `TCVF^♭` consists of the `L_TΓ`-axioms of `TCVF` [Yin I, Definition 2.7] together
  with the following axioms.
  - **(Ax♭ 1)** `K` is a subfield of `O` closed under the function symbols of `L_T`. This is a
    scheme of universal sentences.
  - **(Ax♭ 2)** `ac : VF^× → K^×`, extended by `ac 0 = 0`, is an angular component map.
  - **(Ax♭ 3)** `π : Γ → VF^×`, extended by `π 0 = 0`, is a cross-section, and
    `π(γ^r) = π(γ)^r` for `γ ∈ Γ⁺` and each `r ∈ ℰ`. This is a scheme over `r`.
  - **(Ax♭ 4)** `Γ₀ ⊨ T_exp`.
  - **(Ax♭ 5)** `exp, log` vanish outside `K`, and `K ⊨ T_exp`.
  - **(Ax♭ 6)** `acπ := ac ∘ π : Γ₀ → K` is an `L_exp`-isomorphism.
- **Lean.** There are three parts:
  - `TCVFflat hT Texp`, an explicit set of sentences of `L_TΓ^♭` (`FForm`, module `FlatTheory`);
  - `FlatProps`, the semantic class, on two-sorted structures `FlatData`: the `VF` field, `O`,
    `K`, `Γ₀`, and `ac`, `π`, `exp`, `log` as functions;
  - `modelsTheory_TCVFflat_iff`, saying that a structure is a model of the theory exactly when it
    has the properties `FlatProps`.
  (The first sketch named them `TCVFflat : SortedTheory (LTΓflat L)`, `TCVFflatModel` and
  `models_TCVFflat_iff`.)
- **Prerequisites:**
  - **D1** (the hypogenous interface) and **D2** (`T_exp`, including the value of `log` off
    `VF⁺`); see [REUSE.md](REUSE.md);
  - relativization of `T_exp`-sentences to `K` and to the `Γ`-sort (**bridge**);
  - the power scheme through `graph r` (**import** of `NamedFieldPowers`, then **bridge**).
- **Status: done.** `TCVFflat hT Texp` (`FlatTheory`), sentences of `L_TΓ^♭` in the two-sorted
  syntax of `FlatSyntax`, interpreted in two-sorted structures (`FlatData`, `FForm.Sat`). Its
  models are characterized by `FlatProps` (`modelsTheory_TCVFflat_iff`). **The models of
  `TCVF^♭` are those of `TKVF`** (`FlatModels`): `M^♭` is a model for every model `M` of `TKVF`
  (`TKVFModel.flat_modelsTheory`), and every model is isomorphic to some `M^♭`, by the identity on
  `VF` and `acπ` on `Γ` (`exists_flatIso_of_models`). The `L_TΓ`-axioms of `TCVF` are read as in
  Definition 2.11 (Ax. 2): signed valuation onto `Γ`, with a T-convex valuation ring. This is the
  theory `T_convex` read in `L_TΓ` that the paper names in the setting paragraph and to which
  Definition 2.2 refers (since 30 November 2026, with the author's approval); the valuation is
  nontrivial by (Ax♭ 6).

### Unnumbered paragraph after Definition 2.2

- **(a)** If `ℰ = ℚ`, the power scheme follows from the other axioms.
  - **Status: proved** as `power_scheme_of_rat`, with `ℰ = ℚ` read as: every exponent is a
    quotient of integers. The other axioms are those of `SignedValuedData` and `K` closed under
    `L_T`. The proof uses that `π` is a homomorphism and that positive roots are unique.
- **(b)** For `x ∈ VF⁺` and `r ∈ ℰ`, `vv(x^r) = vv(x)^r` and `ac(x^r) = ac(x)^r`.
  - **Status: proved** as `TKVFModel.vv_pw`, `TKVFModel.ac_pw`, in a model of `TKVF` (`Γ = K`).
    The proof writes `x = π(vv x)·u` with `u` a positive unit, and uses `res(u^r) = res(u)^r`
    (`abs_vv_pw_sub_one_lt`). That comes from the strict monotonicity of the powers, derived from
    o-minimality (`pw_strictMonoOn_or_strictAntiOn`). No cited input is used.
- **(c)** The Hahn field `ℝ((t^ℝ))` has an expansion to a model of `T` that satisfies the power
  scheme.
  - The argument was checked by hand only. Its cited inputs are Kaplansky, the Wilkie inequality
    [vdD 1997, §5], and [van den Dries–Speissegger 2000, Lemma 10.2].
  - **Not formalized** (**recorded** on 30 November 2026). Decision D5 deferred it to Section 1,
    and Section 1 decided (S3, the author's decision of 30 November 2026) that the field of
    exponents is `ℚ`. For `E = ℚ` the power scheme follows from the other axioms by (a), and
    Section 1 builds the Hahn model with `power_scheme_of_rat`. The expansion for a field of
    exponents larger than `ℚ` is not formalized.
- **The example in the same paragraph**, that `ℰ` can be larger than `ℚ` (`ℰ = ℝ` for `ℝ_an`
  expanded by all real power functions, after Miller): illustrative and used by no result; not
  formalized (**recorded** on 30 November 2026).

## Remark 2.3

- **First clause:** (Ax♭ 1) and (Ax♭ 2) can be read as universal sentences. This holds by construction
  (**recorded** on 30 November 2026): their sentences in `TCVFflat` are universal closures of
  quantifier-free formulas (`flatClosedAx`, and the cases `vvK`, `acZero`, …, `acCongr` of
  `flatSingleAx`), as are `closedAx` and `singleAx` in `TKVF`. No separate statement is proved.
- **(a)** `res : K → 𝕜` is an `L_T`-isomorphism.
  - **proved** as a ring isomorphism `K ≃+* 𝒪/𝔪`: `bijective_residue_K`, `resK`; and as an
    `L_T`-isomorphism for the residue structure of a T-convex residue model (cited, generalized
    Euler's `TConvexResidueModel`): `TKVFModel.exists_resK_equiv`, through
    `TKVFModel.maximal_kSubstructure` (`K` is a maximal `L_T`-substructure inside `𝒪`).
  - The paper does not define the `L_T`-structure of `𝕜`. It is the residue structure of van den
    Dries–Lewenberg [Thm. 2.12], which enters as generalized Euler's cited `TConvexResidueModel`.
    Without it, `𝕜` carries only the structure transported from `K` along `res`, for which the
    claim is trivial (**recorded** on 30 November 2026).
- **(b)** `K ≼ VF` as `T`-models. **proved**: `TKVFModel.kSubstructure_isElementary`.
- **(c)** `O` is the convex hull of `K`, so `O = K + MM`. **proved**: `valuationSubring_eq_convexHull`,
  `exists_mem_K_abs_vv_sub_lt`.
- **(d)** `VF` is nontrivially valued, and `vv` is surjective. **proved**: `vv_surjOn`,
  `exists_abs_vv_ne_one`.
- **(e)** If (Ax♭ 6) is weakened to "monomorphism", the theory is universal.
  - Lean: none for `TCVF^♭` (the first plan named `isUniversal_TCVFflat_mono`, stated as "every
    substructure of a model is a model"; it was not built).
  - **Decided** (D6): formalized only in its `TKVF` form, `TKVF.substructure_models` (every
    substructure of a model of `TKVF` is a model). The `TCVF^♭` form, with `acπ` only a
    monomorphism, is not formalized; no result uses it.
- **Prerequisites:**
  - for (a): the residue `L_T`-structure on `𝕜`, `TConvexResidueModel` (**import**);
  - for (b): QE and universality of `T` give `elementaryEmbeddingOfQE` (**import**);
  - for (c): T-convexity (**import**);
  - for (d): (Ax♭ 3) and (Ax♭ 6) (**done**: `vv_surjOn`, `exists_abs_vv_ne_one`).

### Unnumbered paragraph after Remark 2.3

- **(a)** `vv(VF⁺) = Γ⁺`. This is part of the axioms of `TCVF`.
- **(b)** `ac(VF⁺) = K⁺`.
  - **proved**: `pos_ac_iff`, through `x = π(vv x)·u`.
- **(c)** `ac(a)` and `vv(a)` have the same sign. **proved**: `sign_ac_eq_sign_vv`.

### Unnumbered paragraph before Remark 2.4

- `π` induces `RV ≅ Γ ⊕ 𝕜⁺`.
  - **proved** as `rvSplitting : RV ≃* K^× × K⁺`, with `RV = VF^× / (1 + 𝔪)`. The identification
    with generalized Euler's `RV 𝒪` and `RV₀ 𝒪` is **proved**: `oneAddMaximal_eq_principalUnitGroup`,
    `rvEquiv`, `rv_eq_rvEquiv` (`RVBridge`). Its `RVValueSection` and
    `RVSplitCoordinates.coordinates` are not needed.

## Remark 2.4

Motivation only, with no formal content. No target: the author's decision of 30 November 2026,
confirming the formalization's reading. The paper is unchanged.

## Theorem 2.5 · `TCVF^♭` admits quantifier elimination

- **Lean.** For every `φ : FForm L nv ng` there is a quantifier-free `ψ` equivalent to it in every
  model (`theorem_2_5`, `theorem_2_5_flat`; see the status). The first sketch used a sorted syntax
  over `Sort2` (`SortedFormula (LTΓflat L) α`); it was replaced by `FlatSyntax`.
- **Proof structure** (the paper's; the plan as first written, kept for reference; the Lean proof
  is described in the status). The semantic core comes first (planned as
`extend_embedding_TCVFflat`, not built under that name; the Lean core is
`exists_embedding_of_sameFQF`, through `hasExtensionProperty_TKVF`). Let `𝕊 ⊆ 𝕄`
  be a substructure, `σ : 𝕊 ↪ 𝕌` an embedding, and `𝕌` saturated. Then `σ` extends to `𝕄 ↪ 𝕌`.
  The core has three stages, following the paper:
  1. close `K(𝕊)` under `acπ`, through one-generator `T_exp`-steps on `Γ`;
  2. add new elements of `K(𝕄)`;
  3. finish with QE in `T_convex`.

  The QE statement then follows from the sorted Shoenfield test.
- **Prerequisites, as used** (the first plan, kept in the history, listed a port of generalized
  Euler's `SortedQE` to `Sort2`, `ConvexTheoryFacts`, `FieldTypeLift` with `PrescribedLift` and
  `PrescribedRVStep`, and `OneGeneratorWilkieBounds`; none of these is used):
  - the Shoenfield test, one-sorted, in `L_TK` (`eliminatesQuantifiers_of_extension`), with
    compactness for `L_TΓ^♭`-formulas through the translation into `L_TK`
    (`exists_equiv_of_determinedQ`);
  - saturated extensions: **import** (`exists_saturated_homogeneous_extension`);
  - QE for `T_convex` [van den Dries–Lewenberg 1995, Theorem 3.10]: **cited**, as `TConvexQE`;
  - the one-generator extensions that the paper takes from the proof of Theorem 3.10, with the
    Wilkie inequality [vdD 1997, Cor. 5.6, Rem. 5.7]: **cited**, as `ResidualStep` and
    `ValuationalStep`;
  - the value group of `⟨𝕊, π(α)⟩` is the `ℰ`-subspace `{γ|α|^r}`: **done**, as part of (★) under
    `ValuationalStep`;
  - the `T_exp`-substructure generated by a set, and `T_exp`-embeddings: **bridge**, a generic
    one-sorted lemma for universal theories with QE (`FieldDefinableClosure`, **import**);
  - transfinite iteration: **done**, one Zorn argument over the relations with the invariants
    `Good` (`star_construction`).
- **Status: proved** for all models of `TCVF^♭` (`theorem_2_5_flat`), and first for the models
  `M^♭` (`theorem_2_5`), assuming the cited
  `TConvexQE`, `ResidualStep` and `ValuationalStep`. Every `L_TΓ^♭`-formula is equivalent in
  every `M^♭` to a quantifier-free one, for all values of the variables (those of sort `Γ` in
  `K`). The proof: tuples with the same quantifier-free `L_TΓ^♭`-type are matched by an
  `L_TK`-embedding into a saturated model (`exists_embedding_of_sameFQF`). The map
  `t(x) ↦ t(y)` on the values of the `VF`-terms satisfies the invariants of (★), with `ρ` from
  `exists_rho_of_set`. The embedding is elementary by Theorem 2.13, and compactness
  (`exists_equiv_of_determinedQ`) gives the quantifier-free formula. The first stage of the
  paper (closing `K(𝕊)` under `acπ⁻¹`) is carried out by `ρ` and (★); the `ℰ`-subspace step is
  part of (★), under `ValuationalStep`.

## Corollary 2.6 · prime model and completeness

- **Lean** (the names are those of the code; the first plan had `∃ P ⊨ TCVFflat, ∀ M ⊨ TCVFflat,
  Nonempty (P ↪ₑ M)` and `TCVFflat.IsComplete`, with `K(P)` and `Γ(P)` isomorphic to an abstract
  prime model of `T_exp`):
  - completeness: `corollary_2_6_complete` (in the `M^♭`) and `corollary_2_6_complete_flat` (in
    all models of `TCVF^♭`), any two models satisfy the same `L_TΓ^♭`-sentences;
  - the prime model: `corollary_2_6_prime`, through the `TKVF`-substructure generated by `∅`;
  - its description and uniqueness, in `TKVF`: `corollary_2_6_description`,
    `corollary_2_6_unique`; `K(P)` and `vv(P)` are `dcl_K(∅)`, the prime model of `T_exp` read
    inside `K`.
- **Prerequisites:**
  - the prime model of `T_exp` is the substructure generated by the constants: **bridge**,
    generic, from universality and QE;
  - **Lemma P** (below): **proved** (`lemma_P`, `lemma_P_unique`);
  - QE + prime model ⇒ complete: **proved**, through the embeddings into saturated models
    (`exists_embedding_TKVF`).
- **Lemma P** (the construction of Theorem 2.5, stated once; **proved** in the one-sorted form as
  `lemma_P`, assuming the cited `ValuationalStep`). Let `R` be a `T_exp`-submodel of `K`.
  Then the `L_TΓ`-structure generated by `R ∪ π(acπ⁻¹ R)` is a `TCVF^♭`-substructure, its
  `K`-points are exactly `R`, and its `Γ`-points are exactly `acπ⁻¹ R`. It is unique up to
  isomorphism over `R`. Corollary 2.6 and Notation 2.16 both use it.
  - Uniqueness: **proved** as `lemma_P_unique` (`LemmaPUnique`), assuming the cited hypotheses of
    Theorem 2.13. For models `N`, `V` of `TKVF`, a set `R ⊆ K(N)` closed under the symbols of
    `L_exp` and an `L_exp`-embedding `σ₀` of `R` into `K(V)`, the `L_TK`-substructures generated
    by `R` and by `σ₀(R)` are isomorphic by a map extending `σ₀`. (The `L_TK`-substructure
    generated by `R` is Lemma P's structure, by `lemma_P` and `tkClosure_eq_closure`.) The proof
    runs (★) from the graph of `σ₀` on `R` into a saturated extension of `V`. For `R = dcl_K(∅)`
    this is also `corollary_2_6_unique`.
- **Status: proved**, assuming the cited hypotheses of Theorem 2.13: completeness for all models
  of `TCVF^♭` (`corollary_2_6_complete_flat`); for the models `M^♭`,
  `corollary_2_6_complete` (any two models satisfy the same `L_TΓ^♭`-sentences) and
  `corollary_2_6_prime` (the `TKVF`-substructure generated by `∅` is a model, and its
  `TCVF^♭`-structure embeds into every model preserving all `L_TΓ^♭`-formulas). The description
  of `P`, in `TKVF` (where `Γ` is `K`): **proved** (`PrimeModel`). `P`, the substructure
  generated by `∅`, is the `L_T`-structure generated by `R ∪ π(R)` with `R = dcl_K(∅)`, the
  `T_exp`-submodel of `K` generated by `∅`; `K(P) = R` and `vv(P) = R`
  (`corollary_2_6_description`, assuming `ValuationalStep`). `P` embeds into every model with
  image its `P`, so it is independent of the model up to isomorphism (`corollary_2_6_unique`).
  `R` is the prime model of `T_exp` read inside `K` (the substructure generated by `∅`, for a
  universal theory with QE); an abstract prime model of `T_exp` is not introduced.
- **A model** (**recorded** on 30 November 2026). The statements assume models of `TCVF^♭` or of
  `TKVF`, and would hold vacuously if there were none. Section 1 builds one for the paper's
  example, on the Hahn field `ℝ((t^ℝ))`: `TCVF^♭` has a model (`exists_model_TCVFflat_an`), and
  `TKVF` is satisfiable (`isSatisfiable_TKVF_an`) and complete (`isComplete_TKVF_an`). See
  Theorem 2.13 and the README.

## Lemma 2.7 · `K`-traces of formulas without `vv, ac, π, exp, log`

- **Statement.** Let `φ(X, a)` be quantifier-free with `VF`-variables `X`, parameters `a`, and none
  of `vv, ac, π, exp, log` occurring. Then `A = φ(𝕌) ∩ K^m` is `L_T(K)`-definable in `K`.
- **Lean.** For `φ` a qf formula of the sublanguage `L_T + K` (with parameters), there is an
  `L_T`-formula with parameters from `K` that defines `A` in the `L_T`-structure `K`.
- **Status: proved** for every model of `TKVF`, as `TKVFModel.lemma_2_7`, assuming the cited
  `MarkerSteinhornTame`. Tameness is `isTameIn_K`.
- **Prerequisites:**
  - Marker–Steinhorn [Marker–Steinhorn 1994]: traces of definable sets on a tame elementary
    submodel are definable. **cited**, a new hypothesis `MarkerSteinhornTame`;
  - `K ≼ VF` and `O = K + MM` (tameness): Remark 2.3;
  - eliminating literals: **done**, within `TKVFModel.lemma_2_7`.
- Saturation: not used.

## Lemma 2.8 · `K`-traces of formulas without `vv, ac, π`

- **Statement.** As Lemma 2.7, with `exp, log` allowed. Then `A` is `L_exp(K)`-definable in `K`.
- **Prerequisites:**
  - the complexity `μ` (nesting depth of `exp`, `log`) and replacing subterms by new variables:
    **bridge**, a new syntactic layer (no sibling project has a depth function);
  - Lemma 2.7.
- **Status: proved** for every model of `TKVF`, as `TKVFModel.lemma_2_8`, assuming the cited
  `MarkerSteinhornTame`. The proof inducts on terms instead of on the nesting depth; see the
  README.

## Proposition 2.9 · `K` is stably embedded

- **Statement.** Every `A ⊆ K^m` definable in `𝕌` (with parameters) is `L_exp(K)`-definable in
  `K`.
- **Lean.** `prop_2_9_flat` and `TKVFModel.prop_2_9` (see the status; the planned name
  `stablyEmbedded_K` was not used). The statement keeps the parameter base: the parameters of the
  `L_exp`-definition lie in `K(𝕌)`.
- **Prerequisites:**
  - Theorem 2.5;
  - Lemma 2.8;
  - induction on `(μ, l)` ordered lexicographically: not used; the proof inducts on terms (see the
    status);
  - [Yin I, Lemma 3.28] (`rv`-contractibility away from a set of lower `dim_RV`): **cited**, as
    `Lemma328`, for `L_T`-terms on polydiscs over nonzero residues. The bridge to generalized
    Euler's `DefinableContraction.definable_almost_contraction` is not built (see the summary of
    cited inputs);
  - `dim_RV` [Yin I, Remark 2.27]: not needed; `Lemma328` and `CellCover` speak of sets that
    contain no open box (`NoBox`);
  - [vdD 1997, Theorem A], the induced structure on `𝕜`: **cited**, as `TheoremA`
    (`Prop29Cited`; the first plan was generalized Euler's `HasInducedResidueDefinability`);
  - definable functions of a hypogenous `T` are piecewise terms [DMM 1994, proof of Cor. 2.15]:
    **bridge**, generic (see Corollary 2.15);
  - [vdD 1997, Prop. 5.8], that definable maps `𝕜 → Γ` and `Γ → 𝕜` have finite image: **cited**,
    only the second half, as `Prop58b`;
  - the claim at the end of the proof (finite image for `m` residue variables, by induction on
    `m`): **plan (hand)**, now **proved** (`finiteness_claim`).
- Saturation: not used by the argument itself. The statement is in `𝕌` as in the paper.
- **Status: core proved** in every model of `TKVF`, for the quantifier-free `L_TK`-formulas in
  which `π` is applied only to value terms (the images of the quantifier-free
  `L_TΓ^♭`-formulas): `TKVFModel.prop_2_9_qf`, assuming the cited `MarkerSteinhornTame`,
  `TheoremA`, `Prop58b`, `Lemma328` and `CellCover`. The inductive step is `lemmaV`. The
  finiteness claim is **proved** (`finiteness_claim`), using only the second half of Prop. 5.8.
  The induction is on terms rather than on `(μ, l)`; see the README.
- **Status: proved** for all models of `TCVF^♭` (`prop_2_9_flat`), through `TKVFModel.prop_2_9`
  for the models `M^♭`. A subset of
  `K^m` defined in `M^♭` by an `L_TΓ^♭`-formula with parameters from `VF` and `Γ` is
  `L_exp(K)`-definable in `K`. Assumes the cited inputs of the core and of Theorem 2.5. The proof
  is the paper's: Theorem 2.5, then the core, since quantifier-free `L_TΓ^♭`-formulas translate
  into the fragment (`fragQF_toTKr`).

## Definition 2.10 · the language `L_TK`

- **Lean.** `LTK L := L.sum tkExtra`, where `tkExtra` has the unary relation `K` and the unary
  functions `vv, ac, π, exp, log`. **Done** (`LanguageTK`).
- **Prerequisites:** Mathlib `Language.sum` (**import**).

## Definition 2.11 · the theory `TKVF`

- **Statement:**
  - **(Ax 1)** `K` is closed under `L_T`, `exp` and `log` vanish outside `K`, and `K ⊨ T_exp`.
  - **(Ax 2)** `vv : VF^× → K^×`, with `vv 0 = 0`, is a signed valuation, and `K ⊆ O` is a
    subfield.
  - **(Ax 3)** `ac`, with `ac 0 = 0`, is an angular component map.
  - **(Ax 4)** `π`, with `π x = 0` for `x ∉ K^×`, is a homomorphism with
    `vv ∘ π = ac ∘ π = id`, and `π(c^r) = π(c)^r` for `c ∈ K⁺` and `r ∈ ℰ`.
- **Lean.** There are three parts, all **done**:
  - `TKVF : (LTK L).Theory`, explicit sentences;
  - `structure TKVFModel`;
  - `models_TKVF_iff`, **proved**.
- **Prerequisites:** as for Definition 2.2.

### Unnumbered claim after Definition 2.11

- **Statement.** `TKVF` is universal, so every substructure of a model is a model, and so is
  `dcl(A)`.
- **Lean.** `TKVF.substructure_models`, for every `N : (LTK L).Substructure M`: **proved** (decision
  D6).
- **Prerequisites:**
  - universality of `T` and `T_exp`;
  - T-convexity is inherited by elementary substructures (**done**, within
    `TKVF.substructure_models`, through the elementarity of the `L_T`-reduct);
  - nontriviality from `π(exp 1)` (**done**, within `TKVF.substructure_models`, which checks every
    axiom of `TKVF`).

## Remark 2.12 · `ac` and `vv` as group homomorphisms

- **Statement.** The equalizer of `ac` and `vv` is `π(K^×)·(1 + MM)`. The quotients
  `ac(x)/vv(x)` are exactly the elements of `K⁺`, so the coequalizer is `sgn : K^× → {±1}`.
- **Lean:**
  - `{x ≠ 0 | ac x = vv x} = π(K^×)·(1 + MM)`;
  - `Set.range (fun x : VFˣ => ac x / vv x) = K⁺`;
  - the coequalizer, through the range of `ac x / vv x`.
- **Status: proved**, as `equalizer_eq` and `range_ac_div_vv`.

## Theorem 2.13 · `TKVF` is complete, has a prime model and admits QE

- **Lean:**
  - `eliminatesQuantifiers_TKVF : EliminatesQuantifiers (TKVF hT Texp)`, generalized Euler's
    definition, under the cited `TConvexQE`, `ResidualStep` and `ValuationalStep`;
  - completeness: any two models are elementarily equivalent;
  - a prime model `P` with elementary embeddings into every model.
- **Proof (QE).** The paper interprets `TKVF` in `TCVF^♭` and uses Theorem 2.5. The Lean proof
  runs the proof of Theorem 2.5 directly in `TKVF` (`Γ = K`, `acπ = id`):
  `hasExtensionProperty_TKVF`, from `exists_rho` (`T_exp`-embedding of `K`),
  `star_construction` (the stages that add points of `K` and `π(K)`) and `extension_of_partial`
  (QE of `T_convex` and the final-stage algebra). Then `eliminatesQuantifiers_of_extension`.
- **Proof (completeness, prime model).** `exists_rho_of_relPE` from the empty relation (complete
  `T_exp`), `KElem.good_graphK`, `star_construction` and `extension_of_partial` give
  `exists_embedding_TKVF`; QE makes the embedding elementary. Completeness:
  `elementarilyEquivalent_TKVF`, `isComplete_TKVF` (given a model). Prime model: `prime_TKVF`,
  the substructure generated by `∅`.
- **Status: proved**, assuming the cited `TConvexQE`, `ResidualStep`, `ValuationalStep`.
  Completeness assumes that `TKVF` has a model (`isComplete_TKVF`), and so does the existence of a
  prime model (`exists_prime_model_TKVF`, `PrimeModel`); `prime_TKVF` is stated for a given model.
  `eliminatesQuantifiers_TKVF` is generalized Euler's `EliminatesQuantifiers`, an equivalence in
  all models (`⊨ᵇ`), so it would be empty if `TKVF` had no model. `TKVFModel.isSatisfiable`
  (`PrimeModel`) reduces the consistency to a single `TKVFModel`, and Section 1 supplies one for
  the paper's example: `isSatisfiable_TKVF_an` (the universal part of `Th(ℝ_an^D)`, `E = ℚ`, the
  Hahn field `ℝ((t^ℝ))`), with `isComplete_TKVF_an` and `exists_prime_model_TKVF_an`, which also
  assume the cited hypotheses above (**recorded** on 30 November 2026). The description of the
  prime model is `corollary_2_6_description`.

## Remark 2.14

- **Statement.** Viewing `𝕌` as a saturated `TKVF`-model, Proposition 2.9 holds in `TKVF`.
- **Lean.** `TKVFModel.remark_2_14` (the planned name `stablyEmbedded_K_TKVF` was not used).
- **Prerequisites:** definable sets correspond under `M ↔ M^♭` (**bridge**).
- **Status: proved** as `TKVFModel.remark_2_14`, assuming the cited inputs of Proposition 2.9:
  every subset of `K^m` defined by an `L_TK`-formula with parameters from `VF` is
  `L_exp(K)`-definable in `K`. The translation `toFlat` sends an `L_TK`-formula to an
  equivalent `L_TΓ^♭`-formula (`toFlat_spec`); `z = π(y)` becomes
  `(K(y) ∧ ∃γ (ac(π γ) = y ∧ z = π γ)) ∨ (¬K(y) ∧ z = 0)`. Saturation is not needed.
- **The last sentence**, that Corollary 2.15 is not available for `TCVF^♭`: **not formalized**,
  by the author's decision of 30 November 2026 (confirming the formalization's choice); the paper
  is unchanged. The sentence is correct: in a model whose `K` is larger than the prime model of
  `T_exp`, the definable function `acπ⁻¹ : K → Γ₀` takes, at a point `c` outside the prime model,
  a value outside the substructure generated by `c` (whose `Γ`-part is the prime model of
  `T_exp`). The proof of Corollary 2.15 needs a universal axiomatization, which `TCVF^♭` has only
  with (Ax♭ 6) weakened (Remark 2.3 (e)).

## Corollary 2.15 · definable functions are piecewise terms

- **Statement.** In `TKVF`, every `A`-definable function is given piecewise by `L_TK(A)`-terms,
  so the substructure generated by `A` is `dcl(A)`.
- **Lean.** There are two parts:
  - a generic theorem: for a universal theory with QE in any Mathlib language, every
    `A`-definable `f : M^n → M` has a finite `A`-definable partition with an `A`-term on each
    piece;
  - its instance for `TKVF`.
- **Status:** the general form is **proved**: `exists_terms_cover` and `exists_term_eq_of_unique`,
  for theories whose substructures of models are models and that eliminate quantifiers. The
  instance for `TKVF` is **proved** for parameter-free definitions: `terms_cover_TKVF` and
  `exists_term_eq_TKVF`, under the cited hypotheses of Theorem 2.13; with parameters,
  **proved** as `terms_cover_params_TKVF` (parameters become variables after the defining
  formula is made total). The second sentence, that the substructure generated by `A` is
  `dcl(A)`: **proved** as `mem_tkClosure_iff_definable`, with `tkClosure_eq_closure`
  (`Notation216`).
- The functions are total and single-valued, `f : VF^n → VF`. A function on a definable domain is
  covered by making it total (`totalize`, a fixed closed term off the domain), and a function into
  `VF^m` coordinate by coordinate (**recorded** on 30 November 2026).
- **Prerequisites:**
  - pointwise term representation `exists_term_of_uniquely_definable` and
    `mem_termClosure_iff_definable_singleton` (**import**, from generalized Euler's
    `FieldDefinableClosure`);
  - compactness (Mathlib);
  - the uniform version (**bridge**, generic).

## Notation 2.16 · `ȧ`, `ä`, `av`, `dcl_K`, `Δ`, `KΔ`, `Λ`, `lg`, `sn`

- **Definitions:**
  - `av a = (ac a, vv a)`;
  - `dcl_K(A)`, the `T_exp`-definable closure in `K` of `Ȧ ∪ Ä`;
  - `Δ(A) = π(dcl_K A)`;
  - `KΔ(A) = dcl_K(A)·Δ(A)`;
  - `Λ = (K⁺ × K⁺) ∪ (K⁻ × K⁻)` and `Λ₀ = Λ ∪ {0}`;
  - `lg a = π(ä)·ȧ/ä`, with `lg 0 = 0`.
  - `dcl(A)` and `dcl_K(A)` are formalized as closures under the function symbols, `tkClosure` and
    `dclK`. They are the definable closures, for every `A`, the empty set included:
    `mem_tkClosure_iff_definable` and `mem_dclK_iff_definable` (`Notation216`). Until 30 November
    2026 `mem_dclK_iff_definable` assumed `A` nonempty; the case `A = ∅` now uses a closed term
    of `L_exp` (`mem_closure_iff_definable_of_term`). So `dcl_K(∅)` is the set of elements of `K`
    definable without parameters.
- **Claims:**
  - **(a)** For `A ⊆ KΔ`: `K(dcl A) = dcl_K A` and `KΔ(dcl A) = KΔ(A)`. **proved**, as
    `notation_2_16_a`, from Lemma P (`lemma_P`), assuming the cited `ValuationalStep`; the paper
    refers only to the construction in the proof of Theorem 2.5.
  - **(b)** `av` restricts to a bijection `KΔ → Λ₀`. **proved** for `dcl_K(A) = K`: `bijOn_av`.
  - **(c)** `lg(A) ⊆ KΔ(A)`, `lg(VF) = KΔ`, `lg a = a ↔ a ∈ KΔ`, and `rv(lg a) = rv a`.
    **proved**: `lg(A) ⊆ KΔ(A)` for every `A` as `lg_image_subset_KΔrel` (`Notation216`); the
    rest as `range_lg`, `lg_eq_self_iff`, `abs_vv_lg_div_sub_one_lt`, and `rv(lg a) = rv a` in
    generalized Euler's `RV₀ 𝒪` as `rv_lg` (`RVBridge`).
  - **(d)** There is a unique group homomorphism `sn : RV → VF^×` with `lg = sn ∘ rv`.
    **proved** with `RV = VF^× / (1 + 𝔪)`: `existsUnique_sn`; and on generalized Euler's `RV 𝒪`,
    with `sn` a section of `rv`: `existsUnique_sn_RV` (`RVBridge`).

## Remark 2.17 · top terms

- **Statement.** Since `L_T` is functional, every atomic `L_TK`-formula is equivalent to one of
  the forms `F = 0`, `F ≤ 0` or `K(F)`. Moreover `K(x) ↔ ac x = x`.
- **Lean:**
  - `mem_K_iff_ac_eq : x ∈ K ↔ ac x = x`: **proved**;
  - a syntactic normal form for atomic formulas: **proved**, `remark_2_17` (atomic) and
    `remark_2_17_qf` (quantifier-free, atom by atom), with `K` eliminated.
- **Prerequisites:** the functional-language hypothesis (**D1**).

## Lemma 2.18 · fibers defined by `L_TΓ`-formulas

- **Statement.** Let `A ⊆ VF^n` be definable. Then there are a definable `p : VF^n → KΔ^m` and an
  `L_TΓ`-formula `φ(X, Y)` with the following properties:
  - for each `a ∈ KΔ^m`, either `p⁻¹(a) ⊆ A` or `p⁻¹(a) ∩ A = ∅`;
  - for each `a ∈ p(VF^n)`, `p⁻¹(a)` is defined by `φ(X, a)`.
- **Lean.** If `A` is `B`-definable, then `p` is `B`-definable and `φ` is an `L_TΓ`-formula with
  parameters in `B`, interpreted in the `L_TΓ`-reduct of `M^♭`. In the one-sorted setting,
  "`L_TΓ`-formula" means a formula of the two-sorted `L_TΓ` read through `M^♭`: on values of
  `vv`, only the ordered-group structure is available, not the field structure of `K`.
- **Prerequisites:**
  - the complexity `μ` over all five symbols (**bridge**, the syntactic layer);
  - Remark 2.17;
  - `(lg ∘ F)⁻¹(a) = (rv ∘ F)⁻¹(rv a)` is `L_TΓ(a)`-definable (**proved**:
    `SignedValuedData.lg_eq_iff`).
- **Status: proved** as `TKVFModel.lemma_2_18`, assuming the cited hypotheses of Theorem 2.13 (for
  quantifier elimination in `TKVF`). For `A` defined by `ψ(x, c)`, the graph of `p` is definable
  over `c` (`Set.range c`), and `φ` has the parameters `c`. The definability over `c` replaced,
  on 30 November 2026, a statement over all of `VF`; `KPartition.definable` and `lemma_2_18_KΔ`
  were strengthened in the same way. The `L_TΓ`-formula lies in the fragment `FForm.IsTΓ` (`L_T`
  on `VF`, `vv`, the order of `Γ`). The proof is an induction on terms with the characteristic
  function, the tuples `w_x = lg(F)`, `e_x = [F = lg(F)]` and `y_x = ζ(F)`; see the README.
- **Observation after the lemma.** The codomain can be taken in `K ∪ Δ`.
  - **Status: proved** as `TKVFModel.lemma_2_18_KΔ`. Each `w ∈ KΔ` is recorded as
    `ac(w)/vv(w) ∈ K` and `π(vv(w)) ∈ Δ`, whose product is `w`.

## Definition 2.19 · `K`-partitions and their dimension

- **Statement.** `p̄ := av ∘ p : A → K^{2m}`, with the formula `φ` as part of the data. Its
  dimension is `dim(p̄) = max_{b ∈ p(A)} dim_VF(p̄⁻¹(ḃ, b̈))`.
- **Lean.** `structure KPartition A`, with fields `p`, `φ`, the parameters `c` (the graph of `p` is
  definable over them, `KPartition.definable`), and the two
  properties of Lemma 2.18. `KPartition.dim`, the maximum of generalized Euler's `projectionDimension` over the fibers
  (`⊥` for `A = ∅`; the first sketch named `vfDimension` and `dimensionWithBot`).
- **Claim.** `p̄(A)` is in bijection with `p(A)` via `av`, and it is `L_exp`-definable by
  Remark 2.14. **proved**: `KPartition.bijOn_bar`, and, for definable `A`,
  `KPartition.edef_bar_image` (assuming the cited inputs of Remark 2.14).
- **Prerequisites:** `dim_VF` [Yin I, Def. 2.25], which is generalized Euler's `Dimension` and
  topological (**import**).
- **Status: done** (`KPartition`, `KPartition.bar`, `KPartition.dim`, with `projectionDimension`),
  and the claim is proved (`KPartitionImage`).

## Lemma 2.20 · independence of the `K`-partition

- **Statement.** If `p̄`, `q̄` are `K`-partitions of `A`, then `dim(p̄) = dim(q̄)`.
- **Lean.** `TKVFModel.lemma_2_20_saturated`, in an `ω`-saturated model (explicit hypothesis
  `SaturatedExtension.IsSat M ℵ₀`).
- **Prerequisites:**
  - **(\*)** For every finite tuple `s` in `VF`, `MM ⊄ dcl_T(K ∪ Δ ∪ s)`. **plan (hand)**, now
    formalized, with one step done differently (see the status). The paper's argument uses:
    - compactness and saturation, needing `κ > |L_T|` (**bridge**);
    - an `ω`-chain of saturated elementary extensions (**import**, `SaturatedExtension.chain`,
      then **bridge**);
    - nested open discs, and a point in a `T_convex`-elementary extension (**done**, in
      `hasNewPointExtension`; the common point is taken in a saturated `TKVF`-elementary
      extension);
    - [Yin I, Cor. 3.16] (planned as an **import** of generalized Euler section 3,
      `DiscPartitionFormula.partition_polydisc_images`; not used, see below);
    - expanding an immediate extension to a `TKVF`-model with the same `K` and `π` (**done**: the
      substructure it generates in the saturated model);
    - Theorem 2.13.

    As formalized, Cor. 3.16 is not used (the discs are chosen by saturation, with the
    monotonicity theorem) and the other steps are done; see the status. The paper now argues the
    same way (corrected with the author's approval of 30 November 2026).
  - `dim_VF` equals the maximal `T`-rank of points over the parameters (the discussion after
    [Yin I, Def. 2.25]): **cited**, as `VFDimRankBound` (the first plan was to import generalized
    Euler's `vfDimension_eq_max_fiber_rank`, with its cited hypothesis
    [Macpherson–Marker–Steinhorn 2000, Thm. 4.12]);
  - choosing points `a_j ∉ D_{s a_1 … a_{j-1}}` (**done**: `exists_generic_in_box`, in
    `genericPointKΔ_of_maxIdealNotInDcl`).
- Saturation: used in (\*), as `ω`-saturation (`SaturatedExtension.IsSat M ℵ₀`): the type used is
  over a finite set.
- **Status: proved in `ω`-saturated models from cited hypotheses only** (`GenericPoint`,
  `NewPointExtension`): `TKVFModel.lemma_2_20_saturated`, assuming the cited hypotheses of
  Theorem 2.13 (`TConvexQE`, `ResidualStep`, `ValuationalStep`), `TermContinuity` and
  `VFDimRankBound`. The steps:
  - `TKVFModel.lemma_2_20`: the paper's `dim(p̄) = dim(r̄) = dim(q̄)`, given the claim about
    `K ∪ Δ` (`GenericPointKΔ`).
  - The claim from (\*): `genericPointKΔ_of_maxIdealNotInDcl` (**proved**, the paragraph after the
    proof of (\*); with boxes of open intervals in place of products of open discs). (\*) is
    `MaxIdealNotInDcl`, with `D_S = dcl_T(K ∪ Δ ∪ S)` read as the `L_T`-substructure generated
    (`dclKΔ`). The rank characterization of `dim_VF` enters as the cited hypothesis
    `VFDimRankBound` (the paper cites the discussion after [Yin I, Def. 2.25]; sources
    [Macpherson–Marker–Steinhorn 2000, Thm. 4.12] for the weakly o-minimal `T_convex`
    [van den Dries–Lewenberg 1995, Cor. 3.14], with `dcl` in `T_convex` equal to `dcl_T`).
    Formulation ours; not a result of van den Dries alone; **approved by the author on
    28 November 2026**.
  - (\*) from saturation: `maxIdealNotInDcl_of_isSat` (**proved**: the compactness step "by
    saturation there are terms `τ_1, …, τ_N` …", and the transfer of this first-order property of
    `s` to an elementary extension `HasNewPointExtension`).
  - The extension: `hasNewPointExtension` (**proved**). The `ω`-chain of saturated elementary
    extensions and its union (generalized Euler's direct limit), the nested discs, the common
    point `x` in a saturated elementary extension, the `L_T`-closure of `𝕄_ω ∪ {x}` as an
    immediate extension, closed under the symbols of `L_TK`, and Theorem 2.13 for elementarity.
    **As in the corrected paper** (the author's approval of 30 November 2026; before, the paper
    took immediacy from [Yin I, Cor. 3.16]): immediacy is not taken from Cor. 3.16. Each disc
    `𝔟ₙ₊₁` is chosen by saturation so that `rv ∘ t` is constant on it for every `L_T`-term `t`
    with parameters in `𝕄ₙ` (`exists_next`). This needs only that a term function is continuous
    on a subinterval of each interval (the monotonicity theorem [van den Dries 1998, Ch. 3, (1.2)],
    cited as `TermContinuity`, decision D8). The expansion of the immediate extension to a
    `TKVF`-model is the substructure it generates in the saturated model.
  - `maxIdealNotInDcl_saturated`, `genericPointKΔ_saturated`: (\*) and the claim about `K ∪ Δ`
    in `ω`-saturated models.

## Remark 2.21 · dimension of definable sets

- **(a)** `dim(A)` is the dimension of any `K`-partition of `A`.
  - Lean: `dimDef`, well defined by Lemma 2.20, with partitions from Lemma 2.18; **proved**, see the
    status.
- **(b)** `dim(A)` is the least `k` such that there is a definable injection
  `A → VF^k × K^l`, similarly to [Yin I, Lemma 2.26].
- **(c)** `A` is definably bijective to a set in `K` if and only if `dim A = 0`.
- For `A = ∅`, `dim(∅) = ⊥` (the paper's `-∞`), while the least `k` in (b) is `0` and `∅` injects
  into `K^0`. So (b) and (c) hold for nonempty `A`, and are stated so (`remark_2_21_b`,
  `remark_2_21_c`) (**recorded** on 30 November 2026). The paper now says "nonempty" in both
  (corrected with the author's approval of 30 November 2026).
- **Proof plan for (b), (c) and the behaviour of `dim`** (ours; the paper gives no proof). It
  follows the rank route of generalized Euler's `isLeast_definableMixedEmbeddingArities` (rank
  bounds the arity from below, charts from above), adapted to the `K` sort. It uses no new cited
  hypothesis: only `VFDimRankBound`, (\*) (so `ω`-saturation and `HasNewPointExtension`), Lemma
  2.18 and the cited hypotheses of Theorem 2.13. "Definable" is `L_TK`-definable with parameters.
  A definable injection of `A ⊆ VF^n` into `VF^k × K^l` is a map `f : VF^n → VF^k × VF^l` with
  `L_TK`-definable graph, injective on `A`, with `f(A) ⊆ VF^k × K^l`. For a finite `S ⊆ VF` write
  `cl_S(X) = dcl_T(K ∪ Δ ∪ S ∪ X)` (`dclKΔ`); a sequence of coordinates `x_{e(0)}, …, x_{e(d-1)}`
  of `x` is independent over `S` if `x_{e(j)} ∉ cl_S(x_{e(i)} : i < j)` for every `j`.
  1. *Rank bound* (every model). If `A` is definable over `S` and `x ∈ A` has `d` coordinates
     independent over `S`, then `d ≤ dim_VF(F)` for the fiber `F ∋ x` of the `K`-partition of
     Lemma 2.18 (same parameters), hence `d ≤ dim_VF(A)`. The fiber is `L_TΓ`-definable over `S`
     and `p(x) ∈ KΔ ⊆ cl_S(∅)`, so this is `VFDimRankBound`.
  2. *Generic points* (from (\*)). For any finite `S`, a nonempty `A ⊆ VF^n` has a point with
     `dim_VF(A)` coordinates independent over `S`: a box in a coordinate projection, and
     `exists_generic_in_box`, as at the end of the proof of Lemma 2.20.
  3. *`dim = dim_VF`.* For definable nonempty `A`, `dim(A) = dim_VF(A)`, the projection dimension
     of `A` itself: `≤` since the fibers of a `K`-partition lie in `A`; `≥` by 2 and 1 applied to
     the fiber through the generic point.
  4. *Exchange and Steinitz.* `cl_S` has exchange: if `y ∈ cl_S(X ∪ {z}) ∖ cl_S(X)` and
     `z ∉ cl_S(X ∪ {y})`, then `y = t(z, c)` with `c` in `cl_S(X)`, and `(z, y)` has two
     coordinates independent over `c` in the graph of `t(·, c)`; by `VFDimRankBound` the graph
     would have projection dimension `2`, but a graph in `VF^2` has empty interior. So `cl_S` is a
     pregeometry (generalized Euler's `matroidOfExchangeClosure`), and if the coordinates of `u`
     are independent over `S` and lie in `cl_S(w_1, …, w_k)`, then `u` has at most `k` of them.
  5. *Maximal sequences.* By 1, a point `x` of `A` (definable over `S`) has a sequence of at most
     `dim_VF(A)` coordinates, independent over `S`, with every coordinate of `x` in `cl_S` of it
     (a longest independent sequence).
  6. *Definable closure.* If `G` is definable over `S` and `y` is the only point with `(x, y) ∈ G`,
     then the coordinates of `y` lie in `cl_S(x)`: the singleton is definable over `S ∪ x` and has
     projection dimension `0`, so by 1 no coordinate of `y` is independent over `S ∪ x`.
  7. *(b), lower bound.* A definable injection `f : A → VF^k × K^l` gives `dim(A) ≤ k`: by 2 a
     point `x` with `dim(A)` coordinates independent over `S`; by 6 (with `G` the inverse graph)
     they lie in `cl_S(f(x))`, which is `cl_S` of the `k` field coordinates of `f(x)`, since
     `K ⊆ cl_S(∅)`; by 4, `dim(A) ≤ k`.
  8. *(b), upper bound* (`ω`-saturation). If `dim(A) ≤ d`, there is a definable injection
     `A → VF^d × K^{2m+1}`. Take the `K`-partition `p` of Lemma 2.18, with parameters `c`. For
     `x ∈ A`, a longest sequence `e` of coordinates of `x` independent over `c, p(x)` in the
     `L_T`-closure has length at most `d` (`VFDimRankBound` on the fiber), and by maximality
     `x = t(c, p(x), x_e)` for a tuple `t` of `L_T`-terms. The sets
     `A_{e,t} = {x ∈ A : x = t(c, p(x), x_e)}` are definable over one finite set of parameters and
     cover `A`; by `ω`-saturation finitely many cover it, `A_1, …, A_N`. Then
     `x ↦ (x_e padded to length d, ac(w)/vv(w) and vv(w) for the entries w of p(x), j)`, with `j`
     least such that `x ∈ A_j`, is a definable injection: `p(x)` is recovered from its
     `K`-coordinates (`w = (ac w / vv w) π(vv w)`), and then `x = t_j(c, p(x), x_e)`.
  9. *(c).* `dim(A) = 0` if and only if `A` admits a definable injection into some `K^l`: 7 and 8
     with `k = 0`.
  10. *Behaviour of `dim`*, all by 2, 4, 5 and 6: `dim f(A) ≤ dim A` for a definable map `f`;
     `dim A ≤ dim B` if a definable map is injective on `A` with image in `B`, so `dim` is
     invariant under definable bijections; monotone under inclusion; `dim(A ∪ B) = max`;
     `dim(A × B) ≤ dim A + dim B`; for `C ⊆ VF^{n+n'}` over `A = pr(C)` with `dim A ≤ l` and all
     fibers of dimension `≤ k`, `dim C ≤ k + l`; and if all fibers have dimension `k`,
     `dim C = dim A + k`.
- **(d)** `dim_K(A)`, the o-minimal dimension, for `dim A = 0`.
  - Well-definedness needs invariance of o-minimal dimension under definable bijections in the
    `T_exp`-model `K` [van den Dries 1998, Ch. 4]: **cited**, as `OminimalDimInvariant`. That
    hypothesis is close to the statement: `remark_2_21_d` adds only the passage through Remark
    2.14, which makes the two images and the bijection between them `L_exp(K)`-definable
    (**recorded** on 30 November 2026).
- **Decision D7:** (a) and (d) are targets; (b) and the open direction of (c) are not scheduled.
  **Reversed by the author on 29 November 2026:** (b), the open direction of (c), and the behaviour
  of `dim` that Section 4 needs are targets.
- **Status:** (a) **proved in `ω`-saturated models from cited hypotheses only**
  (`remark_2_21_a_saturated`, with `dimDef` and `nonempty_kPartition`; same hypotheses as
  Lemma 2.20). `remark_2_21_a` is the form that assumes the claim about `K ∪ Δ`. (d) **proved** as
  `remark_2_21_d`, assuming the cited inputs of Remark 2.14 and `OminimalDimInvariant`, for sets
  with given definable injections into powers of `K`; by (c) such injections exist when
  `dim(A) = 0`. For `dim(A) = 0` (30 November 2026): the function `dimK`, and
  `remark_2_21_d_dim`: a nonempty definable `A` with `dim(A) = 0` has a definable injection into a
  power of `K`, and `dimK A` is the dimension in `K` of the image under every such injection
  (`DimensionK`, through `remark_2_21_d_isDefInj`, the form of `remark_2_21_d` for `IsDefInj`).
  (b) and (c) **proved in `ω`-saturated models from cited hypotheses only**, following the plan
  above, with the same hypotheses as Lemma 2.20 bundled with `ω`-saturation as `DimHyp`:
  `remark_2_21_b`, `remark_2_21_c` (`DimensionUpper`), with `IsDefInj`, `dimDef_le_of_isDefInj`,
  `exists_isDefInj`. Steps 1–6 of the plan are `KPartition.indep_le_fiber`,
  `indep_le_projectionDimension`, `exists_indep`, `dimDef_eq_projectionDimension`, `exchange` with
  `indep_le`, `exists_span` and `mem_dclKΔ_of_unique` (`DimensionRank`, `DimensionTheory`); step 8
  is `exists_isDefInj_of_projectionDimension_le`, through `KPartition.exists_span_fiber`. The
  behaviour of `dim` (step 10) is `dimDef_image_le`, `dimDef_le_of_injOn`, `dimDef_eq_of_bijOn`,
  `dimDef_mono`, `dimDef_union`, `dimDef_fibration_le`, `dimDef_fibration_eq` and `dimDef_prod`
  (`DimensionTheory`). Exchange for `cl_S` (step 4) is derived from `VFDimRankBound`; it is not a
  new cited hypothesis. For Section 4: an `RV`-polydisc with data `w ∈ KΔ^n` and frozen
  coordinates `F` has dimension `#{j ∉ F : w_j ≠ 0}` (`dimDef_rvPolydisc`), and a nonempty
  definable set in `KΔ^n` has dimension `0` (`dimDef_eq_zero_of_KΔ`), both in `DimensionExamples`.

## Summary of cited inputs (named hypotheses)

| Source | Use | Lean |
| --- | --- | --- |
| van den Dries–Lewenberg 1995, Thm. 3.10 | Theorem 2.13, final stage (`T_convex` QE) | `TConvexQE` (stated) |
| van den Dries–Lewenberg 1995, §3, with van den Dries 1997, §5 (Wilkie inequality) | Theorem 2.13, construction (★) | `ResidualStep`, `ValuationalStep` (stated; formulations ours, reviewed against the sources and kept, 28 November 2026) |
| van den Dries–Lewenberg 1995, Thm. 2.12, Rem. 2.16 | residue sections, `K ≅ 𝕜` | generalized Euler `TConvexResidueModel` (`ResidueSectionsOnElementaryPullbacks` is not used) |
| van den Dries 1997, Theorem A | Proposition 2.9 | `TheoremA` (stated; formulation ours, reviewed and kept, 28 November 2026) |
| van den Dries 1997, Prop. 5.8, second half | Proposition 2.9, finiteness claim | `Prop58b` (stated; formulation ours, reviewed and kept, 28 November 2026) |
| van den Dries 1998, Chs. 3–4 (cell decomposition) | Proposition 2.9, `lemmaV` | `CellCover` (stated) |
| Marker–Steinhorn 1994 | Lemmas 2.7, 2.8 | `MarkerSteinhornTame` (stated) |
| van den Dries 1998, Ch. 4 | Remark 2.21 (d) | `OminimalDimInvariant` (stated) |
| Yin I, Lemma 3.28 | Proposition 2.9, `lemmaV` | `Lemma328` (stated, for `L_T`-terms). **Kept as a cited hypothesis by the author's decision of 30 November 2026**: Lemma 3.28 is formalized in generalized Euler (`definable_almost_contraction`), and no bridge to that formalization is built |
| Yin I, discussion after Def. 2.25 (MMS 2000, Thm. 4.12, with vdD–L 1995, Cor. 3.14) | Lemma 2.20, the claim about `K ∪ Δ`; Remark 2.21 (b), (c), (d) for `dim(A) = 0` and the behaviour of `dim` | `VFDimRankBound` (stated; approved by the author, 28 November 2026) |
| van den Dries 1998, Ch. 3, (1.2) (monotonicity theorem) | Lemma 2.20, proof of (\*): the discs; through (\*), Remark 2.21 (a)–(c), (d) for `dim(A) = 0` and the behaviour of `dim` | `TermContinuity` (stated, through its consequence: a term function is continuous on a subinterval of every interval) |
| Yin I, Remark 2.3 (continuous presentation); van den Dries–Lewenberg 1995, Thm. 2.12, Rem. 2.16 (residue model); van den Dries 1998 (continuity of the power functions) | the setting paragraph: the `L_TΓ`-theory and its unique expansion to `TCVF` | `TCVFExpansionInputs` (stated; approved by the author, 30 November 2026). The monotonicity of the powers is no longer cited: it follows from `PowersMatchOrder` |
| Yin I, Cor. 3.16 | Lemma 2.20, proof of (\*), in the paper before its correction of 30 November 2026 | not used, in Lean or in the corrected paper: the discs are chosen by saturation instead (`exists_next`) |

These are not cited: DMM 1994, Cor. 2.15, whose argument is proved generically here, and Yin,
*Integration in ACVF with sections*, Def. 2.16 and Lemmas 4.4–4.5, which serve only as proof
templates.
