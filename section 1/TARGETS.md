# Section 1 · Introduction by way of an example: targets

This file lists every claim of Section 1 of the paper, in the order of the text, with its Lean
statement, its prerequisites and its status. Every target is proved (30 November 2026), from the
cited hypotheses listed in the README, except what the author left out: the natural interpretation
of restricted analytic functions (P2.6, decision S2), the non-extendability of `exp` to all of
`ℝ((t^ℝ))` (P8.1, decision S6), the "ample supply" of epigenous theories (P7, S6), P15 (no claim),
the closing Remark (S6), and the expansion for a field of exponents larger than `ℚ` (S3). Two are
proved in a weaker form than the text, and their Status lines say so: P16, where the universal
axiomatization is formalized as closure of the models of `TKVF` under substructures (Łoś–Tarski is
not formalized); and P17, where the independence of `∫` from the choice of the saturated extension
("canonical") is not formalized.

For each item the **Status** line names the Lean declarations as they are. The **Lean** bullets
above it are the plan written before the work, with the marks of the table below; where a name
there differs from the Status line, the Status line is the actual one. Where a proved statement
differs in form from the plan, its Status line says how (for example P17). [REUSE.md](REUSE.md)
holds the reuse survey and the decisions S1–S8, all settled by the author on 30 November 2026. By
S3 the field of exponents is `ℚ`.

The statements follow the corrected manuscript that the author approved. Notation is the author's.
Section 1 has no numbered results apart from the equations (1.1)–(1.3) and the closing Remark, so
the items are labelled here: `M1`–`M7` for the model of the setting, `P1`–`P17` for the
paragraphs of the text.

## How prerequisites are marked

The marks were assigned in the plan. Every item marked **bridge** or **plan** is now proved; see
its Status line.

| Mark | Meaning |
| --- | --- |
| **import** | Proved, without `sorry`, in Sections 2–4 or in a sibling package, and imported as is. It may carry that package's own cited hypotheses. |
| **bridge** | To be proved here: it links our structures to an imported one, or it is a short argument with all steps in the paper. |
| **cited** | A published result that is not formalized. It is an explicit, named hypothesis, listed in the README with its source. |
| **plan** | To be proved here, following the paper. **plan (hand)** marks an argument that was added during the revision and checked by hand only; a failure in Lean is reported to the author. |
| **remark** | A comment of the paper that is not a mathematical claim, or that is realized by a definition. Recorded, with no separate Lean statement. |
| **not formalized** | Left out, with the reason; formalized only if the author asks. |

## Standing setting

- **The intended theories** (decision S1). `L_an^D` is the language `L_an((-)^{-1}, (ⁿ√-)_{n≥2})`
  of the paper: the ordered-field symbols, `⁻¹`, `ⁿ√`, one function symbol for each restricted
  analytic function, and `≤` as the only relation symbol. `ℝ_an^D` is `ℝ` with its natural
  interpretation (`0⁻¹ = 0`; `ⁿ√x = 0` for `x < 0`). In Lean:
  - `T` is the set of **universal** `L_an^D`-sentences true in `ℝ_an^D`;
  - `T_exp` is the set of universal `L_an^D ∪ {exp, log}`-sentences true in `(ℝ_an^D, exp, log)`,
    with `log x = 0` for `x ≤ 0`;
  - `E = ℚ`, with `graph q` the quantifier-free formula of `x ↦ x^q`.

  The paper asks `T` to be universally axiomatized. In Lean, `Hypogenous.universal` is Mathlib's
  `Theory.IsUniversal`, which is syntactic: every sentence of `T` must be universal. A complete
  theory `Th(ℝ_an)` is never syntactically universal, since it contains `∃x, x = x`. This was checked
  in Lean (`not_isUniversal_completeTheory`; the axioms are clean). So `T` is the universal part of
  `Th(ℝ_an^D)`. By van den Dries–Macintyre–Marker (DMM94) it axiomatizes `Th(ℝ_an^D)`, and that is
  the cited input behind `Hypogenous.complete`. The same holds for `T_exp`.
- **The model.** `𝕄 = ℝ((t^ℝ))` is Mathlib's `HahnSeries ℝ ℝ`, with the lexicographic order (positive
  when the leading coefficient is) and its order topology. `K = {a t^0 | a ∈ ℝ}` is the image of
  `HahnSeries.C`. The `L_an^D`-structure on `𝕄` is an expansion of its ordered field that is an
  elementary extension of `ℝ_an^D` through `C`. Its existence is cited (vdD–S 2000, Cor. 10.3; for
  `T_an`, DMM94, Cor. 2.11); decision S2.
- **Generality.** The construction of the model (M3) is stated for every `T` with
  `Hypogenous T ℚ` and `Epigenous T T_exp`, given an `ℝ`-model and an expansion of `𝕄` as above.
  It is then instantiated at `T_an^D`. By the author's decision S3 (30 November 2026),
  the field of exponents is `ℚ`. Section 1 formalizes the example for hypogenous `T` with field of
  exponents `ℚ`, and in particular for `T_an^D`. Statements about a general hypogenous `T` are stated
  with `Hypogenous T ℚ`: M3's `hahnTKVFModel`, S7's `HypogenousPaper.toHypogenous` and the generic
  part of `HahnVF`. The special expansion for a field of exponents larger than `ℚ`, from the
  paragraph after Definition 2.2 (Kaplansky, the Wilkie inequality, vdD–S Lemma 10.2), is not
  formalized.
- **Saturation.** Where a result of Sections 2–4 assumes saturation, it is applied to a
  `κ`-saturated elementary extension `𝕌 ≽ 𝕄`, with `κ = (#𝕄 + #L_TK)⁺` (in Lean `kappaHahn`; both
  cardinals are `2^ℵ₀`, which is not used). Such an extension exists by generalized Euler's
  `SaturatedExtension.exists_extension`. The base is `S = 𝕄` inside `𝕌`. `𝕄`-definable sets and
  bijections of `𝕌` correspond to definable sets and bijections of `𝕄` (decision S5, as amended by
  the author); proved in `Definable` and `HahnVF`.
- Lean names below are in the namespace `PseudoExp.Section1`; Section 2 names are relative to
  `PseudoExp.Section2`.

## M · The model of the setting (main goal)

Without a model, Theorem 2.13 and every result about a model of `TKVF` would hold vacuously. M1–M4
remove this caveat for the intended theories: `TKVF` is satisfiable (`isSatisfiable_TKVF_an`).

### M1. The intended `T` is hypogenous in Section 2's sense

- **Lean.** `hypogenous_TanD (h : DMMFacts) : Hypogenous TanD ℚ`, for `TanD : LanD.Theory`, the
  universal part of `LanD.completeTheory ℝ`.
- **Fields of `Hypogenous`:**
  - `terms`, `functional`, `graph`: definitions (**plan**). `terms.inv` uses the symbol `⁻¹`, which
    is why the enlarged language is needed.
  - `universal`: holds by the definition of `TanD` (**plan**).
  - `orderedField`, that every model is an ordered field through `terms`: the ordered-field axioms
    are universal sentences true in `ℝ`, so they lie in `TanD`; the `Field` and `LinearOrder`
    instances are built from the terms (**plan**, no citation).
  - `complete`: `TanD` axiomatizes `Th(ℝ_an^D)` (**cited**, DMM94, Thm. 2.14 and the paragraph
    after it: `T_an` is universally axiomatizable in `L_an^D`).
  - `qe`: quantifier elimination for `Th(ℝ_an^D)` (**cited**, DMM94, §2, the paragraph after
    Thm. 2.14, from Denef–van den Dries 1988, §4), moved to `TanD` by `complete`.
  - `ominimal`: every model is o-minimal (**cited**: van den Dries–Lewenberg 1995, Introduction,
    Example 2, with Knight–Pillay–Steinhorn 1986 for all models; the author's decision,
    30 November 2026).
  - `polynomiallyBounded`: every model is polynomially bounded (**cited**: van den
    Dries–Lewenberg 1995, Remark 4.3(2) with Prop. 4.2; the author's decision, 30 November 2026).
  - `powers`: in every model, `graph q` defines the rational powers with the scalar laws. The
    roots come from `ⁿ√` by the universal sentence `x > 0 → (ⁿ√x > 0 ∧ (ⁿ√x)^n = x)`; uniqueness
    of positive roots holds in any ordered field (**plan**, no citation).
  - `exponents_full`: in `ℝ_an`, every multiplicative map `ℝ^{>0} → ℝ^{>0}` that is definable
    without parameters is `x ↦ x^q` with `q ∈ ℚ` (**cited**: the field of exponents of `ℝ_an` is
    `ℚ`, Miller 1994, *Expansions of the real field with power functions*). It is moved to every model through
    `complete`: "the formula defines a multiplicative map of the positive elements" is a sentence
    (**plan**).
- **Also.** `PowersMatchOrder (hypogenous_TanD h)` (Section 2, `TCVFGamma`): for `E = ℚ`,
  `0 < q` exactly when `x^q > 1` for `x > 1` (**plan**).
- **Status.** **Proved**: `hypogenous_TanD`, `powersMatchOrder_TanD` (module `Hypogenous`), with `hasOrderedFieldStructure_TanD`, `namedFieldPowers_TanD`, `exponents_full_TanD`. The cited facts are the fields of `DMMFacts`.

### M2. The intended `T_exp` is epigenous

- **Lean.** `epigenous_TexpD (h : DMMFacts) : Epigenous TanD TexpD hypogenous_TanD.terms`.
- **Fields:**
  - `extends_T`: universal `L_an^D`-sentences true in `ℝ` stay universal and true in the expansion
    (**plan**).
  - `universal`: by definition (**plan**).
  - `laws`: `ExpLogLaws` in every model. The six laws are universal sentences true in `ℝ`, apart
    from surjectivity of `exp`. Surjectivity follows from `log`: `x > 0 → exp(log x) = x` is
    universal (**plan**, no citation).
  - `complete`, `qe`: DMM94, Cor. 4.6 (complete, universally axiomatized in `L_an(exp, log)`) and
    Cor. 4.5 (QE in `L_an(exp, log)`), read in `L_an^D(exp, log)` (**cited**). `⁻¹` and `ⁿ√` have
    quantifier-free definitions, so adding them preserves both properties.
  - `ominimal`: every model is o-minimal (**cited**: DMM94, Cor. 5.13, with Knight–Pillay–Steinhorn
    1986).
- **Status.** **Proved**: `epigenous_TexpD` (module `Hypogenous`), with `onTheory_TanD_subset`, `expLogLaws_TexpD` (module `ExpLaws`).

### M3. A model of `TKVF` on the Hahn field

- **Lean.**
  `hahnTKVFModel hT hexp e he hF hTR hTexpR hull : TKVFModel hT hexp 𝕄`, for `hT : Hypogenous T ℚ`
  and `hexp : Epigenous T Texp hT.terms`, given the `L`-structures on `ℝ` and `𝕄`, the elementary
  embedding `e : ℝ ↪ₑ[L] 𝕄` equal to `hC` (`he`), the terms interpreted in `𝕄` (`hF`),
  `ℝ ⊨ T` and `(ℝ, exp, log) ⊨ T_exp`, and `VdDL27`. Its fields:
  - `K = C(ℝ)`;
  - `vv x = C(sgn(a_q) e^{-q})`, with `a_q t^q` the leading term of `x`, and `vv 0 = 0`;
  - `ac x = C(a_q)`;
  - `π(C c) = c t^{-log|c|}`, and `π = 0` off `K^×`;
  - `exp` and `log` the real ones on `K`, and `0` off `K`.
- **Proof obligations:**
  - `SignedValuedData`: computations with `orderTop` and `leadingCoeff` (**plan**). Monotonicity
    of `vv` uses the lexicographic order, through Mathlib's `leadingCoeff_pos_iff` and
    `abs_lt_abs_of_orderTop_ofLex`.
  - `models_T`, `interprets_terms`: from the expansion (**bridge**).
  - `K_closed`: the image of an elementary embedding is a substructure (**bridge**).
  - `K_models`: `K` with `exp`, `log` is isomorphic to `(ℝ, exp, log)` (**plan**).
  - `tconvex`: the valuation ring `{|vv x| ≤ 1}` is the convex hull of `K`, and the convex hull of
    an elementary substructure is `T`-convex (**cited**, van den Dries–Lewenberg 1995, (2.7);
    generalized Euler's `ConvexHullOfElementarySubstructureIsTConvex`; decision S4).
  - `power_scheme`: Section 2's `power_scheme_of_rat`, since `E = ℚ` (**import**).
- **Status.** **Proved**: `hahnTKVFModel`, `hahnSignedValuedData`, and for the intended theories `exists_hahnTKVFModel_an` (module `HahnModel`). The `L_T`-structure on `𝕄` is an explicit argument (`e : ℝ ↪ₑ[L] 𝕄` with `e = hC`, and the terms interpreted as the Hahn operations); for `T_an^D` it comes from the cited `HahnExpansion`.

### M4. `TKVF` is satisfiable

- **Lean.** `isSatisfiable_TKVF_an (h : DMMFacts) (X : HahnExpansion …) (hull : …) :
  (TKVF hypogenous_TanD TexpD).IsSatisfiable`, by `TKVFModel.isSatisfiable` (Section 2,
  `PrimeModel`).
- **Universe.** `LanD : Language.{0, 0}`, `E = ℚ : Type`, `𝕄 : Type`, so `u = 0`. That is the
  universe of `TKVFModel.isSatisfiable` and of `Theory.IsSatisfiable` for `LTK LanD`.
- **Consequences** (**bridge**): the hypotheses `IsSatisfiable` of `isComplete_TKVF` and
  `exists_prime_model_TKVF` are discharged for the intended theories.
- **Status.** **Proved**: `isSatisfiable_TKVF_an`; consequences `isComplete_TKVF_an`, `exists_prime_model_TKVF_an` (module `HahnModel`).

### M5. `TCVF^♭` is satisfiable

- **Lean.** `exists_model_TCVFflat_an`, from Section 2's `TKVFModel.flat_modelsTheory`. In the
  model `M^♭`, `Γ = K` and `acπ = id`, which is the paper's identification of `Γ_0` with `ℝ`.
- **Status.** **Proved**: `exists_model_TCVFflat_an` (module `HahnModel`).

### M6. Saturated models

- **Lean.** `exists_saturated_hahn`: for any regular `κ`, a `κ`-saturated `𝕌 ≽ 𝕄` in `L_TK`
  carrying a `TKVFModel` whose `L_TK`-structure is that of `𝕌`. The proof uses generalized Euler's
  `SaturatedExtension.exists_extension` and Section 2's `exists_tkvfModel`.
- **Use.** For Section 4's `Hyp4X`, `κ = (#𝕄 + #L_TK)⁺` (`kappaHahn`), regular as a successor
  (`isRegular_kappaHahn`), with `#S ≤ #𝕄 < κ` and `#L_TK < κ`.
- **Status.** **Proved**: `exists_saturated_hahn`, `isRegular_kappaHahn` (module `Highlight2`).

### M7. The intended model as recorded in the README

In Lean `T` is the universal part of `Th(ℝ_an^D)` (S1, approved by the author on 30 November
2026); the README's line is corrected accordingly. The model is unchanged.

## P · The paragraphs of Section 1

### P1. Restricted analytic functions; `L_an`, `ℝ_an`, `T_an`

- **Statement.** A restricted analytic function is given on `[-1, 1]^n` by a power series that
  converges on a neighborhood of the cube, and is `0` elsewhere. `T_an = Th(ℝ_an)` is polynomially
  bounded and o-minimal. It is universally axiomatizable and has QE in `L_an((-)^{-1}, (ⁿ√-)_n)`.
- **Lean.**
  - `RestrictedAnalytic n`: the functions `f : (Fin n → ℝ) → ℝ` such that, for some coefficients
    `c` and some `ρ > 1` with `∑ |c_α| ρ^{|α|} < ∞`, `f x = ∑ c_α x^α` on the cube and `f x = 0`
    off it. A power series converges on a neighborhood of the compact cube exactly when it
    converges absolutely on some `[-ρ, ρ]^n` with `ρ > 1`.
  - `Lan`, `LanD`, the structures on `ℝ`, `Tan := Lan.completeTheory ℝ`, `TanD`, and
    `Lan →ᴸ LanD`.
  - `TanD ⊨ Tan` along the inclusion (**plan**, from `complete`).
- **Prerequisites.** The facts are **cited** as in M1.
- **Status.** **Definitions in place** (`RestrictedAnalytic`, `Lan`, `LanD`, `lanToLanD`, `realLanD`, `Tan`, `TanD`); the facts on `T_an` are cited (`DMMFacts`). **Proved**: `models_Tan_of_TanD` (module `Reduct`): every model of `TanD`, with the `L_an`-structure along `lanToLanD`, is a model of `Tan`, from `DMM94UniversalTan`. The paper's sources for the facts on `T_an` were corrected, with the author's approval on 30 November 2026, to those of the README's cited-hypotheses table.

### P2. The Hahn field `ℝ((t^ℝ))`

- **Statements.**
  1. `ℝ((t^ℝ))` is a field.
  2. `a ↦ a t^0` embeds `ℝ` as `K`.
  3. `x ↦ min supp(x)` is a valuation, with valuation ring `𝒪 = {min supp ≥ 0}` and maximal ideal
     `𝔪 = {min supp > 0}`.
  4. The residue field has a ring section onto `K`, inverse to `res`; hence it is isomorphic
     to `ℝ`.
  5. `(ℝ((t^ℝ)), 𝒪)` is henselian and `ℝ((t^ℝ))` is real closed.
  6. Restricted analytic functions can be interpreted naturally in `ℝ((t^ℝ))`, and with the induced
     ordering this is an elementary extension of `ℝ_an` (DMM94, Cor. 2.11).
- **Lean and prerequisites:**
  1. Mathlib's `HahnSeries.instField` (**import**).
  2. `HahnSeries.C` (**import**).
  3. `HahnSeries.addVal`, with `mem_hahnRing_iff` and `mem_hahnMaxIdeal_iff` (**import** and
     **bridge**). These are generalized Euler's `realRationalHahnValuation` lemmas, generalized
     from `ℚ` to `ℝ`.
  4. `hahnConstantCoefficient` and `hahnResidueEquiv`, generalized from generalized Euler's
     `ℚ`-versions (**bridge**).
  5. `IsRealClosed 𝕄` follows from the expansion. Each clause of Mathlib's `IsRealClosed` is a
     first-order sentence true in `ℝ` (**plan**, no extra citation). `HenselianLocalRing 𝒪` is
     **cited**: a convex valuation ring of a real closed field is henselian (Engler–Prestel,
     Thm. 4.3.7). It is used nowhere else (decision S6).
  6. The elementary extension is the cited expansion of S2 (`HahnExpansion`). The natural
     interpretation is **not formalized** for now (decision S2): Taylor expansions at standard
     parts, multivariate summable families of Hahn series. If wanted, vdD–S, Prop. 10.4 (`G`
     archimedean) shows that the cited expansion is the natural one.
- **Status.** 1, 2 and the order: in place (`RealHahn`, `hC`, `hC_le_hC`, `ord_le_ord_of_le`). 3: the valuation ring as `{ord ≥ 0}` is `hahn_valuationSubring_iff` (module `HahnModel`), as the convex hull of `ℝ` (`exists_hC_le_le_iff`); the maximal ideal is `mem_hahnMaxIdeal_iff`. 4: **proved**, `hahnResidueEquiv` (Section 2's `resK` followed by `K ≅ ℝ`) and `hahnResidueEquiv_residue` (the residue is the constant coefficient). 5: **proved**, `isRealClosed_hahn` from the expansion with no further citation (squares through the root symbol; odd-degree roots through `rootSentence`, true in `ℝ` by the intermediate value theorem), and `henselian_hahnRing` from the cited `ConvexHenselian` (Engler–Prestel, Thm. 4.3.7) (module `HahnRealClosed`). 6: cited (`HahnExpansion`).

### P3. A hypogenous `T`; the expansion of `ℝ((t^ℝ))`; `T`-convexity of `𝒪`

- **Statement.** `T` is hypogenous. Its definition is: a complete, polynomially bounded,
  o-minimal `L_T`-theory that extends `T_an`, has `ℝ` as a model, is universally axiomatized and
  has QE. Then `ℝ((t^ℝ))` expands to a model of `T` that is an elementary extension of `ℝ`
  (vdD–S, Cor. 10.3), and `𝒪`, the convex hull of `ℝ`, is `T`-convex (vdD–L, (2.7)).
- **Lean:**
  - `HypogenousPaper T`: the paper's definition, with a language map `Lan →ᴸ L_T`. Also the lemma
    that it gives Section 2's `Hypogenous T E`, as Section 2's `Setting.lean` announces. The lemma
    needs the data that Section 2 adds: the functional language, an inverse term, and `E` with
    `graph` (**bridge**, low priority; decision S7).
  - `HahnExpansion F` (**cited**, vdD–S, Cor. 10.3): an `L`-structure on `𝕄`, an elementary
    embedding `ℝ ↪ₑ[L] 𝕄` equal to `C`, and the terms interpreted as the Hahn operations and
    order. For `T_an^D` it is the `L_an^D`-reduct of the expansion in vdD–S. The field of
    exponents is `ℚ`, and `ℝ` is an ordered `ℚ`-vector space.
  - the field `tconvex` of `hahnTKVFModel`: from vdD–L (2.7) (**cited**, `VdDL27`; S4).
- **Status.** `HahnExpansion` and `T`-convexity (through `VdDL27`, in `hahnTKVFModel`) are in place (module `HahnModel`). `HypogenousPaper` (S7), **proved**: `HypogenousPaper` with `incl : L_an^D →ᴸ L_T` (the paper's `T_an` is read in `L_an^D`), `HypogenousPaper.orderedField`, `HypogenousPaper.toHypogenous` (given the functional language and the field of exponents with `graph`, `powers`, `exponents_full`), and `hypogenousPaper_TanD` (module `HypogenousPaper`). The paper's definition now says that `L_T` contains `L_an((-)^{-1}, (ⁿ√-)_n)`, which is how `HypogenousPaper` reads it (corrected with the author's approval, 30 November 2026).

### P4. `RV`, `rv`, leading terms, `ac`, and the order on `RV`

- **Statements.**
  1. `RV = ℝ((t^ℝ))^× / (1 + 𝔪)`, and `rv(x) = rv(y)` exactly when `x` and `y` have the same
     leading term.
  2. `RV` is isomorphic to the group of leading terms, and through `a_q t^q ↦ (q, a_q)` to
     `ℝ ⊕ ℝ^×`.
  3. `ac : ℝ((t^ℝ))^× → K^×` is `rv` followed by `a_q t^q ↦ a_q`, and `res ∘ ac` is a reduced
     angular component map.
  4. Since `1 + 𝔪` is convex, the order of `ℝ((t^ℝ))^×` induces an order on `RV`, the corrected
     one:
     - every element with negative second coordinate is below every element with positive
       second coordinate;
     - for `a, b > 0`, `(q, a) < (r, b)` iff `q > r`, or `q = r` and `a < b`;
     - for `a, b < 0`, `(q, a) < (r, b)` iff `q < r`, or `q = r` and `a < b`;
     - this is not the lexicographic order.
- **Lean:**
  1. `rv_eq_rv_iff_leading` (**bridge**, from generalized Euler's `hahn_rv_eq_iff_leading_pair`,
     with `ℝ` in place of `ℚ`).
  2. `hahnRVEquiv : RV 𝒪 ≃* Multiplicative ℝ × ℝˣ` and `RV0 𝒪 ≃* WithZero (…)` (**bridge**).
  3. `hahnResAc` and `hahnResAc_of_isUnit` (**plan**).
  4. `rv_lt_rv_iff_pairLt` (**bridge**, from generalized Euler's `hahn_rv_single_lt_iff`, with
     generalized Euler's `rvLinearOrder` on `RV0 𝒪`). Also `rv_t_lt_rv_one`: `rv(t) < rv(1)` while
     `(1, 1) > (0, 1)` lexicographically (**plan**).
- **Status.** **Proved**: `rv_eq_rv_iff_leading`, `hahnRVEquiv`, `rv_lt_rv_iff_pairLt`, `rv_t_lt_rv_one` (module `HahnRV`). 2, with the group of leading terms itself: `leadingTerms`, `rvLeadingTermsEquiv`, `rvLeadingTermsEquiv_rvUnit` (`rv(x) ↦` the leading term of `x`). 3: `ac` is M3's `hac`; `res ∘ ac` is a reduced angular component map, **proved**: `hahnResAc`, `hahnResAc_mul`, `hahnResAc_of_isUnit` (module `HahnRealClosed`).

### P5. `Γ ≅ ℝ^×`, the signed valuation, and the `TCVF`-model

- **Statements.**
  1. `ℝ⁺` is a convex subgroup of `RV`.
  2. `Γ = (ℝ ⊕ ℝ^×)/ℝ⁺ ≅ ℝ^×`, with `RV⁺/ℝ⁺ ≅ ℝ` identified with `e^ℝ` by `q ↦ e^{-q}`. This map
     preserves the order.
  3. `RV` and `Γ` have no zero; `RV_0 = RV ∪ {0}`, `Γ_0 = Γ ∪ {0}`, `rv(0) = 0`, `vv(0) = 0`.
  4. `vv(x) = sgn(a_q) e^{-q}` makes `ℝ((t^ℝ))` an `L_TRV`-structure, and by Yin I, Example 2.10,
     a `TCVF`-model.
- **Lean:**
  1. `posResidues` and `mem_posResidues_of_le_le` (**plan**).
  2. `hahnGammaEquiv`, an isomorphism of ordered groups from generalized Euler's
     `SignedValueGroup 𝒪` (through `signedValueQuotientEquiv`) onto `ℝˣ`, together with
     `hC_gamma_rv` (**plan**).
  3. These are the conventions of `RV0 𝒪` and `WithZero` (**remark**).
  4. The `TKVF`-form `vv` is M3's. The `TCVF`-model is `hahn_TCVF`: Section 2's
     `exists_canonical_TCVF` applied to `TCVFΓModel hT 𝕄 𝒪`, which M3 provides. It assumes
     Section 2's cited `TConvexQE`, `TCVFExpansionInputs` and `PowersMatchOrder`; the last is proved
     in M1 (**import** and **bridge**). This replaces a port of generalized Euler's
     `ℚ`-specific `restrictedAnalyticHahn_canonicalModel` (see REUSE).
- **Status.** **Proved**: `posResidues`, `mem_posResidues_of_le_le`, `hahnGammaEquiv`, `gamma_le_of_le`, `hC_gamma_rv`, and the `TCVF`-model `hahn_TCVF` (module `HahnRV`). `hahn_TCVF` states that the canonical model has the field, the order and the `L_an^D`-structure of the Hahn field with the expansion `e` (Section 2's equalities `d.field`, `d.order`, `d.languageStructure`), and the valuation ring `𝒪`. The paper now justifies the `TCVF`-structure on `ℝ((t^ℝ))` as the unique expansion of the `T`-convex pair `(ℝ((t^ℝ)), 𝒪)`, which is the route of `hahn_TCVF`, and cites Yin I, Example 2.10 for `ℝ((t^ℚ))` (corrected with the author's approval, 30 November 2026).

### P6. `Γ_0` as a `T`-model isomorphic to `𝕜` and `K`; a single target `K`

- **Statement.** In `ℝ((t^ℝ))`, unlike in `ℝ((t^ℚ))`, `Γ_0 ≅ ℝ` expands to a `T`-model, with `0` as
  zero, isomorphic to `𝕜` and to `K`. The structure can be expressed through maps into `K`.
- **Lean.** This is realized by the `TKVF` formulation, where `vv`, `ac` and `π` take values in or
  start from `K` (**remark**), so `Γ_0` is read in `K`. The isomorphisms are M5's `acπ = id` and
  P2.4's residue map, as `T`-models.
- **Status.** **Proved**: `hahnKEquiv : ℝ_an^D ≃[L_an^D] K`, and `exists_hahn_residue_LEquiv`:
  with the residue structure of a `T`-convex residue model (cited in Section 2, van den
  Dries–Lewenberg 1995, Theorem 2.12 and Remark 2.16), `r ↦ res(r t^0)` is an `L_an^D`-isomorphism
  `ℝ_an^D ≅ 𝕜`, through Section 2's `exists_resK_equiv : K ≅ 𝕜` (module `HahnRealClosed`).

### P7. `T_exp` and epigenous theories

- **Statement.** `T_exp` is the theory of `(ℝ, exp, log)`, with `ℝ` as a `T`-model. Assuming it is
  o-minimal, has QE and is universally axiomatizable (epigenous), vdD–S, Thm. B gives an ample
  supply of such theories.
- **Lean.** `TexpD` and `epigenous_TexpD` (M2). The "ample supply" is a cited remark (**not
  formalized**).
- **Status.** `TexpD` and `epigenous_TexpD` are **proved** (M2).

### P8. `exp` on `𝒪`, `log`, and the power functions (1.1), (1.2)

- **Statements.**
  1. `exp : ℝ → ℝ⁺` cannot be extended to a total function on `ℝ((t^ℝ))` ("well known").
  2. For `a ∈ U = 𝒪^×`, write `a = ac(a) + b` and set `exp(a) = exp(ac(a))·exp(b)` (1.1). The first
     factor is the real exponential on `K`, the second the restricted exponential of the
     `L_an`-structure. For `a ∈ 𝔪` the restricted exponential alone gives `exp(a)`.
  3. This agrees with the restricted exponential on `[-1, 1]`.
  4. It is a group isomorphism `𝒪 → U⁺`.
  5. Its inverse `log : U⁺ → 𝒪` extends the real `log`.
  6. `b^a = exp(a log b)` defines `(-)^a : U⁺ → U⁺` for `a ∈ 𝒪` (1.2).
- **Lean:**
  1. **Not formalized** (decision S6). It is unused, and the result is Kuhlmann–Kuhlmann–Shelah
     1997, not a van den Dries result.
  2. `expO : 𝕄 → 𝕄`, from the function symbol of `exp ↾ [-1, 1]` (an `L_an`-symbol, mapped into
     `L_T`), and `expO`, `expO_of_isInf` (**plan**).
  3. `expO_eq_hE` (**plan**): the identity `E(x + y) = E(x)E(y)` on `[-1, 1]` holds in `ℝ`,
     so it transfers by elementarity.
  4. `expO_add`, `expO_bijOn : Set.BijOn expO 𝒪 U⁺`, packaged as an isomorphism
     `Multiplicative 𝒪 ≃* U⁺` (**plan**). Real identities transfer; `ac` handles the standard
     part.
  5. `logU`, uses the restricted analytic function `x ↦ log(1 + x/2)` on `[-1, 1]`, with
     `logU_expO`, `expO_logU`, `logU_hC` (**plan**).
  6. `powU a b := expO (a * logU b)`, with the laws `powU_mul_right`, `powU_add_left` and `powU_powU`
     (**plan**).
- **Status.** **Proved** (2–6): `expRA`, `hE` and its transferred properties (module `RestrictedExp`); `expO`, `expO_add`, `bijOn_expO`, `expO_of_isInf`, `expO_eq_hE`, `expO_hC`, `logU`, `logU_hC`, `powU` and its laws (module `ExpO`). `log` is the inverse of `exp` (`Function.invFunOn`), so no restricted logarithm is needed. 1: not formalized (S6).

### P9. `Δ`, the diagonal cross-section `π`, `acπ`, and `Γ_0 ≅ K`

- **Statement.**
  1. `Δ = {a t^{-log|a|} | a ∈ ℝ^×}`, and `π : Γ ≅ ℝ^× → Δ` is a group homomorphism and a
     cross-section.
  2. `ac ↾ Δ`, with `π`, induces `Γ ≅ K^×`, which extends to a `T_exp`-isomorphism `Γ_0 ≅ K`.
  3. `acπ = ac ∘ π`.
- **Lean.** `hahnΔ`, with `π_mul`, `vv_π`, `ac_π` from M3. `acπ = id` on `K` is the `TKVF` form
  of (Ax♭ 6), and the `T_exp`-isomorphism is M5's `M^♭`, with `Γ = K`. A two-sorted version with
  `Γ = ℝˣ ∪ {0}` itself is the composite with P5.2 (**plan**).
- **Status.** In the `TKVF` form, **proved** as fields of `hahnSignedValuedData` (`π_mul`, `vv_π`, `ac_π`). `hahnΔ` and the two-sorted version, **proved**: `image_hπ_eq`, `deltaHom`, `range_deltaHom`, `gammaHom_rvUnit_deltaHom`, `hac_deltaHom` (module `HahnDelta`). The `T_exp`-isomorphism `Γ_0 ≅ K` is M5's `M^♭`.

### P10. Remark on cross-sections and `acπ`

- **Statement.** A cross-section `csn` induces a reduced angular component with `rac(csn(Γ)) = 1`,
  so `acπ` must be given separately.
- **Lean.** `div_π_vv_π`: the angular component induced by `π`, `x ↦ ac(x)/vv(x)` in the `TKVF` form,
  is `1` on `Δ`, while `ac(π(γ)) = γ` (**plan**, small; uses Section 2's `range_ac_div_vv`).
- **Status.** **Proved**: `SignedValuedData.div_π_vv_π` with `ac_π` (module `Remarks`).

### P11. The tempered power function `ϖ_γ` (1.3)

- **Statements.**
  1. For `γ ∈ Γ_0` and `a ∈ VF⁺`, `a^γ = π(vv(a)^γ)·(a/π(vv(a)))^{acπ(γ)}` (1.3).
  2. The four identities: `vv(a^γ) = vv(a)^γ`; `ac(π(α)^γ) = acπ(α)^{acπ(γ)}`;
     `(ab)^γ = a^γ b^γ`; `(a^γ)^{γ'} = a^{γγ'}`.
  3. `ϖ_γ` is differentiable everywhere on `VF⁺`, with
     `d/dx ϖ_γ(a) = acπ(γ)·ϖ_{γ-1}(a)`.
- **Lean:**
  1. `varpi γ a`, for `γ ∈ K`. The power `vv(a)^γ` is taken in the `T_exp`-model `K`, as
     `exp(γ log vv(a))`; the second power is P8.6 (**plan**).
  2. `vv_varpi`, `hac_varpi_hπ`, `varpi_mul`, `varpi_varpi` (**plan**). The paper calls them
     straightforward. They use the laws of P8.6 and of the real powers on `K`.
  3. `hasOrderDerivativeAt_varpi : HasOrderDerivativeAt (varpi γ) a (γ * varpi (γ - 1) a)` for
     `a > 0`, with generalized Euler's `HasOrderDerivativeAt` (ε–δ in the order topology). The
     plan follows the paper:
     - `vv` is constant near `a`, so near `a` the function is `C · (x/P)^γ`;
     - the derivative of `u ↦ u^c` at `u ∈ U⁺` is `c u^{c-1}`. The derivative of
       `x ↦ (1 + x/2)^c` on `[-1, 1]` (a restricted analytic function) is transferred from `ℝ`;
     - `acπ(γ - 1) = acπ(γ) - 1`, since `acπ = id` (**plan**).
- **Status.** **Proved**: `varpi`, `vv_varpi`, `hac_varpi_hπ`, `varpi_mul`, `varpi_varpi`, `hasOrderDerivativeAt_varpi` (module `Tempered`), for `γ = hC g ∈ K`.

### P12. "Idempotence"

- **Statement.** If `vv(b) = vv(b')` then `vv(b + b') = vv(b)`, so `ϖ_{vv(b+b')} = ϖ_{vv(b)}`.
- **Lean.** `SignedValuedData.vv_add_of_vv_eq`, which holds in every model of `TKVF`
  (**plan**): `b'/b` is a positive unit, and so is `1 + b'/b`. Then `varpi_vv_add` for the Hahn
  model.
- **Status.** **Proved**: `SignedValuedData.vv_add_of_vv_eq` (module `Remarks`) and `varpi_vv_add` (module `Tempered`).

### P13. Warped cross-sections `ϱ_a`

- **Statements**, for `a ∈ VF⁺` with `a ≠ 1`:
  1. `ϱ_a : Γ_0 → VF⁺`, `γ ↦ a^γ`, is a monomorphism from the additive group of the
     `T_exp`-model `Γ_0` into `VF⁺`.
  2. With `Δ_a = ϱ_a(Γ_0)`: if `vv(a) ≠ 1`, then `vv ↾ Δ_a` is a group isomorphism onto `Γ⁺`.
  3. If `a ∈ K⁺`, then `Δ_a = K⁺` (corrected statement).
  4. The "limit cases" as `vv(a)` tends to `1` are a heuristic (**remark**).
- **Lean:**
  1. `rho`, a homomorphism `(K, +) → (VF⁺, ·)`, with `rho_add`, `rho_zero` and `rho_injective` (**plan**).
  2. `bijOn_hvv_rho`: `vv` maps `Δ_a` bijectively onto `K⁺` (**plan**).
  3. `range_rho_of_mem`: if `a ∈ K⁺`, `a ≠ 1`, then `Δ_a = K⁺` (**plan**).
- **Status.** **Proved**: `rho`, `rho_add`, `rho_zero`, `rho_injective`, `bijOn_hvv_rho`, `range_rho_of_mem` (module `Tempered`).

### P14. The tempered exponential function

- **Statement.** For `a ∈ VF⁺`, `a ≠ 1`, `exp̄_a : VF → VF⁺`, `x ↦ a^{vv(x)}`.
- **Lean.** `tempExp a x := varpi (vv x) a`, with `0 < tempExp a x` (**plan**). Only the
  definition is in the paper.
- **Status.** **Proved**: `tempExp`, `tempExp_pos` (module `Tempered`).

### P15. "Not further studied"

No claim (**remark**).

### Remark (closing remark of Section 1)

- **Statement.** Neither weak o-minimality nor dp-minimality holds for this expansion of `TCVF`
  on `ℝ((t^ℝ))`.
- **Not formalized**, unless the author asks for it.

### P16. First highlighted result: universal axiomatization and QE

- **Statement.** The first-order structure on `ℝ((t^ℝ))` described above has a universal
  axiomatization and admits quantifier elimination.
- **Lean.** `highlight_1`: with `𝕄` carrying the `L_TK`-structure of the Hahn model `hahnD` (M3 on
  the expansion `e`):
  - `𝕄 ⊨ TKVF`;
  - every substructure of a model of `TKVF` is a model (`TKVF.substructure_models`);
  - `TKVF` eliminates quantifiers (`eliminatesQuantifiers_TKVF`);
  - `TKVF` is complete (`isComplete_TKVF`, using M4).

  Hence, for every `L_TK`-sentence `φ`, `𝕄 ⊨ φ ↔ TKVF ⊨ᵇ φ`. Assumes Section 2's cited
  `TConvexQE`, `ResidualStep` and `ValuationalStep` for `T_an^D` (**import** and **bridge**).
- **Status.** **Proved**: `highlight_1` (module `Highlights`), for the structure of `hahnD`. The
  universal axiomatization is formalized as closure of the models under substructures. The
  passage to a set of universal axioms (Łoś–Tarski) is not formalized, and `TKVF` as written is
  not a set of universal sentences: its `T`-convexity scheme has the totality and continuity of a
  definable function as premises.

### P17. Second highlighted result: the diagram (Theorem 4.26)

- **Statement.** With `VF_*` the category of definable sets in `ℝ((t^ℝ))`, and `Def^C_K` the core
  of `Def_K`, abbreviate `𝒪 = gsk Def^C_K`. The square has these arrows:
  - top: `∫_+ : gsk VF_* → 𝒪 ⌞ 𝒪`, a canonical isomorphism;
  - bottom: `∫ : ggk VF_* → ℤ`, a canonical isomorphism;
  - vertical: the two groupifications;
  - it commutes.
- **Lean.** `highlight_2`: Section 4's `Hyp4X.integralRingYin` and `Hyp4X.groupEquivYin`, with
  `Hyp4X.groupEquiv_of` for the square, for the `TKVFModel` on `𝕌` (M6) with base `S = j(𝕄)`.
  `Hyp4X` is built from `κ = kappaHahn`, `#S < κ`, `#L_TK < κ`, `S` closed under `L_TK` (the image
  of an elementary embedding), a point of `S` with `|vv| ≠ 1` (the image of `t`, with
  `vv(t) = e^{-1}`), and Section 4's cited hypotheses for `T_an^D`: those of Theorems 2.13 and 4.2,
  Remark 2.14, `YinCor56`, `YinLemma324`, `TermContinuity`, `VdDEuler`, `VdDFamily`, `YinLemma524`
  and `YinLemma526`. The model-level ones are asked of every model of `TKVF`, since `𝕌` is produced
  by the proof.
- **S5** (decision S5, as amended by the author). `Definable`: for an elementary `j : M ↪ₑ N`,
  `A ↦ j⁻¹(A)` is a bijection from the sets definable over `j(M)` onto the definable sets of `M`
  (`definableEquiv`); a function with graph definable over `j(M)` restricts to a definable function
  of `M` (`exists_restrict_of_graph`) and every definable function of `M` extends
  (`exists_extend_of_graph`); bijections between definable sets correspond
  (`bijOn_iff_restrict`, `exists_bijOn_extend`). `HahnVF`: Section 4's `VF_*` over `j(M)` and the
  `VF_*` of `M` over the base `M` have corresponding objects and isomorphisms (`vfPre_iso_iff`,
  `vfPre_surjective`); their classes are isomorphic for disjoint union and product, and the unit
  corresponds (`gvfRingEquiv`, `gvfEquiv_one`).
- **Lean, for the paper's `VF_*`.** `highlight_2_hahn`: with `VF_*` the definable sets and
  definable bijections of `ℝ((t^ℝ))` (Section 4's `VFObj` of the Hahn model over `S = 𝕄`),
  the top arrow `φ : gsk VF_*(𝕄) ≃+* 𝒪 ⌞ 𝒪`; the bottom arrow `ψ : ggk VF_*(𝕄) ≃+ ℤ`, the
  groupification of `φ` (`grothendieckCongr`) followed by Section 4's `DimEuler2.groupEquiv`; the
  vertical arrows are the groupifications `of`, and the square commutes, with `ψ (of x)` the Euler
  characteristic of `φ x`. `φ` is Section 4's `∫` in `𝕌`, transported along `gvfRingEquiv`.
- **Status.** **Proved**, from the cited hypotheses above: `highlight_2`, `highlight_2_hahn`
  (module `Highlight2`), `Definable`, `HahnVF`. Both state `∫ 1 = 1`, from Section 4's
  `Hyp4X.integral_one_yin` (with `gvfEquiv_one` for the transport to `𝕄`). That `φ` does not
  depend on the choice of `𝕌` (the paper's "canonical") is not formalized.

## Order of work (followed)

1. M1, M2: the language, the theories, and `Hypogenous`/`Epigenous` from the cited facts.
2. P2, M3, M4, M5: the Hahn field, the `TKVFModel` and satisfiability. This is the main goal, and
   it imports Section 2 only.
3. P4, P5, P9, P10, P12: `RV`, `Γ`, the order, `Δ`, the `TCVF`-model.
4. P8, P11, P13, P14: `exp` on `𝒪`, tempered powers, the derivative, `ϱ_a`.
5. M6, P16, P17: saturated models and the two highlighted results, with S5 (P17 imports
   Section 4).
6. P1, P2.3–P2.5, P4.3, the two-sorted P9, and the paper's definition of hypogenous (P3, S7).

Left out by the author: the natural interpretation of restricted analytic functions (P2.6, decision
S2), the non-extendability of `exp` to all of `ℝ((t^ℝ))` (P8.1, decision S6), the "ample supply" of
epigenous theories (P7, S6), P15 (no claim), the closing Remark (S6), and the expansion for a field
of exponents larger than `ℚ` (S3).
