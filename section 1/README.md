# Section 1 · Introduction by way of an example

The introduction is formalized last, after Sections 2–4.

## A model of the setting

Without a model, the results of Sections 2–4 about models of `TKVF` would hold vacuously; for
example `eliminatesQuantifiers_TKVF` (Theorem 2.13) would hold trivially if `TKVF` had none.
Section 1 builds the example of the paper, the Hahn field `ℝ((t^ℝ))`, and supplies this model (as
the author decided on 30 November 2026): `TKVF` is satisfiable for the intended theories
(`isSatisfiable_TKVF_an`, below). The model:

- `T` the universal part of `Th(ℝ_an)`, the set of universal sentences true in `ℝ_an`, in the
  language `L_an((-)^{-1}, (ⁿ√-)_n)`; by DMM94 it axiomatizes `Th(ℝ_an)`. Exponent field
  `E = ℚ`. (Corrected on 30 November 2026, with the author's approval: Section 2's `Hypogenous`
  asks every sentence of `T` to be universal, and no complete theory is.);
- `T_exp` the universal part of `Th(ℝ_an,exp)` in `L ∪ {exp, log}`, with `log x = 0` for `x ≤ 0`;
- `M = ℝ((t^ℝ))`, with `vv(x) = sign(x)·e^{−v(x)}`, `ac` the leading coefficient,
  `π(c) = c·t^{−log|c|}`, and `𝒪` the convex hull of `ℝ`;
- for the results that assume saturation, a `κ`-saturated elementary extension of it.

Lean has a term of `TKVFModel hT hexp M` (`hahnTKVFModel`, and `hahnD` for the intended theories),
and with it `(TKVF hT Texp).IsSatisfiable`. Results about `ℝ_an` and `ℝ_an,exp`, such as quantifier
elimination and universal axiomatization, enter as cited hypotheses.

## Status

[TARGETS.md](TARGETS.md) lists every claim of Section 1 with its Lean statement, prerequisites
and status. [REUSE.md](REUSE.md) holds the reuse survey and the decisions S1–S8,
settled by the author on 30 November 2026.

**Scope (the author's decision S3, 30 November 2026):** the field of exponents is `ℚ`. Section 1 formalizes the example for hypogenous `T` with field of
exponents `ℚ`, and in particular for `T_an^D`. Statements about a general hypogenous `T` are stated
with `Hypogenous T ℚ`: M3's `hahnTKVFModel`, S7's `HypogenousPaper.toHypogenous` and the generic
part of `HahnVF`. The special expansion for a field of exponents larger than `ℚ`, from the
paragraph after Definition 2.2 (Kaplansky, the Wilkie inequality, vdD–S Lemma 10.2), is not
formalized.

Run the following from this directory. The package requires Section 4 by path, and through it
Sections 3 and 2. `HahnVF` and `Highlight2` (S5 for `VF_*`, M6, P17) import Section 4;
`Definable` (S5 for sets and bijections) imports Mathlib only; the other modules import Section 2
and generalized Euler.

```sh
lake build
```

### The model of the setting (M1–M5): proved

Each result below compiles without `sorry`. `#print axioms` shows only `propext`,
`Classical.choice` and `Quot.sound`; a check of all 879 declarations of the library finds no other
axiom. The main statement is:

```lean
theorem isSatisfiable_TKVF_an (h : DMMFacts) (X : HahnExpansion) (hull : VdDL27) :
    (TKVF (hypogenous_TanD h) TexpD).IsSatisfiable
```

`TKVF (hypogenous_TanD h) TexpD` does not depend on the proof `h`, since `DMMFacts` is a
proposition. `DMMFacts`, `HahnExpansion` and `VdDL27` are the cited results listed below.

| Target | Lean (`PseudoExp.Section1`) | Module |
| --- | --- | --- |
| M1: the intended `T` (the universal part of `Th(ℝ_an^D)`) is hypogenous in Section 2's sense, with `E = ℚ` | `hypogenous_TanD` | `Hypogenous` |
| M1: the order of `ℚ` agrees with the powers (Section 2's `PowersMatchOrder`) | `powersMatchOrder_TanD` | `Hypogenous` |
| M1, no citation: every model of `T` is an ordered field through the terms | `hasOrderedFieldStructure_TanD` (with `modelField`, `modelLinearOrder`) | `ModelField` |
| M1, no citation: the rational powers of every model, named by `graphQ` | `namedFieldPowers_TanD`, `ratPow` | `ModelPowers`, `RatPow` |
| M1: the field of exponents of every model is `ℚ`. This is cited at `ℝ` only and moved to every model through completeness | `exponents_full_TanD` | `Hypogenous` |
| M2: the intended `T_exp` (the universal part of `Th(ℝ_an^D, exp, log)`) is epigenous | `epigenous_TexpD` | `Hypogenous` |
| M2, no citation: `T ⊆ T_exp`; the laws of `exp` and `log` in every model of `T_exp` | `onTheory_TanD_subset`, `expLogLaws_TexpD` | `ExpLaws` |
| M3: a model of `TKVF` on `ℝ((t^ℝ))`, for every `T` with `Hypogenous T ℚ`, given an expansion of `𝕄` that is elementary over `ℝ` | `hahnTKVFModel` | `HahnModel` |
| M3, no citation: (Ax. 2)–(Ax. 4) on `ℝ((t^ℝ))`: `vv(x) = sgn(a_q) e^{-q}`, `ac(x) = a_q`, `π(c) = c t^{-log|c|}` | `hahnSignedValuedData` (with `hvv`, `hac`, `hπ`, `hK`) | `HahnModel` |
| M3 for the intended theories | `exists_hahnTKVFModel_an` | `HahnModel` |
| M4: `TKVF` is satisfiable | `isSatisfiable_TKVF_an` | `HahnModel` |
| M4, consequences (Theorem 2.13): `TKVF` is complete and has a prime model; these use Section 2's cited `TConvexQE`, `ResidualStep`, `ValuationalStep` | `isComplete_TKVF_an`, `exists_prime_model_TKVF_an` | `HahnModel` |
| M5: `TCVF^♭` has a model (`M^♭` of the Hahn model) | `exists_model_TCVFflat_an` | `HahnModel` |
| Why `T` is a universal part: no complete theory is syntactically universal | `not_isUniversal_completeTheory` | `Universal` |

Other parts of Section 1 proved along the way:

| Manuscript | Lean (`PseudoExp.Section1`) | Module |
| --- | --- | --- |
| P1: restricted analytic functions; `L_an`, `L_an^D`, `ℝ_an^D`, `T_an` | `RestrictedAnalytic`, `Lan`, `LanD`, `lanToLanD`, `realLanD`, `Tan`, `TanD`, `TexpD` | `RestrictedAnalytic`, `LanguageAn` |
| P2: the Hahn field with its order; `a ↦ a t^0` preserves and reflects the order | `RealHahn`, `hC`, `hC_le_hC` | `HahnField` |
| P2, P3: the leading exponent decreases along positive elements; the valuation ring `{min supp ≥ 0}` is the convex hull of `ℝ` | `ord_le_ord_of_le`, `exists_hC_le_le_iff`, `hahn_valuationSubring_iff` | `HahnField`, `HahnModel` |
| S7 (P3): the paper's definition of a hypogenous theory, with the order and field operations of `L_an^D` through a language map; every model is an ordered field through them; with Section 2's added data (functional language, field of exponents) it gives Section 2's `Hypogenous`; the intended `T` satisfies it | `HypogenousPaper`, `inclTerms`, `HypogenousPaper.orderedField`, `HypogenousPaper.toHypogenous`, `hypogenousPaper_TanD` | `HypogenousPaper` |
| P1: every model of `T_an^D` reducts along `L_an →ᴸ L_an^D` to a model of `T_an = Th(ℝ_an)` (from DMM94's universal axiomatization) | `models_Tan_of_TanD` | `Reduct` |
| P2.3: the maximal ideal is `{min supp > 0}` (with `0`) | `mem_hahnMaxIdeal_iff`, `mem_hahnRing_iff` | `HahnRealClosed` |
| P2.4: the residue map on `K` is an isomorphism onto the residue field (its inverse is the section onto `K`), so the residue field is `≅ ℝ`; the residue of `x ∈ 𝒪` is its constant coefficient | `SignedValuedData.resK` (Section 2), `hahnResidueEquiv`, `hahnResidueEquiv_residue` | `HahnRealClosed` |
| P2.4 and P6, as `T`-models: `a ↦ a t^0` is an `L_an^D`-isomorphism `ℝ_an^D ≅ K`; with the residue structure of a `T`-convex residue model (cited in Section 2), `r ↦ res(r t^0)` is an `L_an^D`-isomorphism `ℝ_an^D ≅ 𝕜`. In the `TKVF` form `Γ₀` is read in `K`, so this is `Γ₀ ≅ K ≅ 𝕜` as `T`-models | `hahnKEquiv`, `exists_hahn_residue_LEquiv` | `HahnRealClosed` |
| P2.5: `ℝ((t^ℝ))` is real closed, from the cited expansion only: nonnegative elements are squares (root symbol), odd-degree polynomials have roots (one sentence per degree, true in `ℝ` by the intermediate value theorem, moved along the elementary embedding) | `isRealClosed_hahn`, `rootSentence`, `real_exists_isRoot_of_odd` | `HahnRealClosed` |
| P2.5: `(ℝ((t^ℝ)), 𝒪)` is henselian; assumes the cited `ConvexHenselian` | `henselian_hahnRing` | `HahnRealClosed` |
| P4.3: `res ∘ ac` is a reduced angular component map: multiplicative, and equal to `res` on the units of `𝒪`; through `𝒪/𝔪 ≅ ℝ` it is the leading coefficient | `hahnResAc`, `hahnResAc_mul`, `hahnResAc_ne_zero`, `hahnResAc_of_isUnit`, `hahnResidueEquiv_resAc` | `HahnRealClosed` |
| P9: `Δ = {a t^{-log|a|}}` is `π(K^×)`; in the two-sorted form `π : ℝ^× → 𝕄^×` is a homomorphism onto `Δ`, a cross-section of `𝕄^× → RV → Γ ≅ ℝ^×`, and `ac ∘ π = (a ↦ a t^0)` | `hahnΔ`, `image_hπ_eq`, `deltaHom`, `range_deltaHom`, `gammaHom_rvUnit_deltaHom`, `hac_deltaHom` | `HahnDelta` |
| P9, in the `TKVF` form: `π` is a homomorphism and a cross-section, and `acπ = id` | `hahnSignedValuedData` (`π_mul`, `vv_π`, `ac_π`) | `HahnModel` |
| P4: two series have the same `rv` exactly when they have the same leading term | `rv_eq_rv_iff_leading` (with `hahnRing`) | `HahnRV` |
| P4: `RV ≅ ℝ ⊕ ℝ^×` through `rv(a_q t^q) ↦ (q, a_q)`; `RV` is isomorphic to the subgroup of leading terms `a t^q` of `𝕄^×`, with `rv(x) ↦` the leading term of `x` | `hahnRVEquiv`, `hahnRVEquiv_rvUnit`, `leadingTerms`, `rvLeadingTermsEquiv`, `rvLeadingTermsEquiv_rvUnit` | `HahnRV` |
| P4: the order induced on `RV` is the corrected order (negative branch below positive; exponents reversed on the positive branch, direct on the negative); it is not lexicographic | `rv_lt_rv_iff_pairLt` (with `PairLt`), `rv_t_lt_rv_one` | `HahnRV` |
| P5: `ℝ⁺` (the positive constants) is a convex subgroup of `RV`; `Γ = RV / ℝ⁺ ≅ ℝ^×` through `(q, a) ↦ sgn(a) e^{-q}`, order preserving, and composed with `rv` it is `vv` | `posResidues`, `mem_posResidues_of_le_le`, `hahnGammaEquiv`, `gamma_le_of_le`, `hC_gamma_rv` | `HahnRV` |
| P5: the Hahn field is a `TCVF`-model (Yin I, Example 2.10), through Section 2's `exists_canonical_TCVF`: the canonical model has the field, the order and the `L_an^D`-structure of the Hahn field with the expansion `e`, and its valuation ring is `𝒪`; assumes Section 2's cited `TConvexQE`, `TCVFExpansionInputs` | `hahn_TCVF` | `HahnRV` |
| P10: the reduced angular component induced by `π` is `1` on `π(Γ)`, while `ac(π(γ)) = γ` (every model of `TKVF`) | `SignedValuedData.div_π_vv_π`, `SignedValuedData.ac_π` | `Remarks` |
| P12: if `vv(b) = vv(b')` then `vv(b + b') = vv(b)` (every model of `TKVF`) | `SignedValuedData.vv_add_of_vv_eq` | `Remarks` |
| P8: the restricted exponential `E = exp ↾ [-1, 1]` is a restricted analytic function; on `ℝ((t^ℝ))` it satisfies `E(x + y) = E(x) E(y)`, `|E(x) - 1 - x| ≤ x²`, `E > 0` on `[-1, 1]`, and `E([-1, 1]) ⊇ [1/2, 2]` (by elementarity) | `expRA`, `hE`, `hE_add`, `abs_hE_sub_one_sub_le`, `hE_pos`, `exists_hE_eq`, `hE_hC` | `RestrictedExp` |
| P8 (1.1): `exp(a) = exp(cst a) · E(a - cst a)` on `𝒪`; additive to multiplicative, a bijection of `𝒪` onto `U⁺`; `E` alone on `𝔪`; agrees with `E` on `[-1, 1]`; extends the real `exp` | `expO`, `expO_add`, `bijOn_expO`, `expO_of_isInf`, `expO_eq_hE`, `expO_hC` | `ExpO` |
| P8: `log : U⁺ → 𝒪` inverse to `exp`, extending the real `log`; (1.2) the powers `b^a = exp(a log b)` with their laws, and on `K` the real powers | `logU`, `logU_expO`, `expO_logU`, `logU_hC`, `powU`, `powU_mul_right`, `powU_add_left`, `powU_powU`, `powU_hC_hC` | `ExpO` |
| P11 (1.3): the tempered power `ϖ_γ(a) = π(vv(a)^γ) (a / π(vv a))^γ` and its four identities | `varpi`, `vv_varpi`, `hac_varpi_hπ`, `varpi_mul`, `varpi_varpi` | `Tempered` |
| P11: `ϖ_γ` is differentiable at every `a > 0`, with `d/dx ϖ_γ(a) = acπ(γ) ϖ_{γ-1}(a)` (ε–δ derivative in the order topology, generalized Euler's `HasOrderDerivativeAt`); through `|(1 + ε)^c - 1 - cε| ≤ (4|c| + 4c²) ε²` on `𝔪` | `hasOrderDerivativeAt_varpi`, `varpi_sub_one`, `abs_powU_one_add_sub_le` | `Tempered`, `ExpO` |
| P12 for `ϖ`: `ϖ_{vv(b+b')} = ϖ_{vv(b)}` when `vv(b) = vv(b')` | `varpi_vv_add` | `Tempered` |
| P13: `ϱ_a : γ ↦ a^γ` is a monomorphism `(K, +) → (VF⁺, ·)` for `a ≠ 1`; if `vv(a) ≠ 1`, `vv` maps `Δ_a` bijectively onto `K⁺`; if `a ∈ K⁺`, `Δ_a = K⁺` (corrected statement) | `rho`, `rho_add`, `rho_zero`, `rho_injective`, `bijOn_hvv_rho`, `range_rho_of_mem` | `Tempered` |
| P14: the tempered exponential `exp̄_a(x) = a^{vv(x)}` | `tempExp`, `tempExp_pos` | `Tempered` |
| P16, the first highlighted result, for the `L_TK`-structure of the Hahn model `hahnD` (M3 on the expansion `e`): `ℝ((t^ℝ)) ⊨ TKVF`; models of `TKVF` are closed under substructures; `TKVF` eliminates quantifiers and axiomatizes the complete theory of this structure; assumes Section 2's cited hypotheses of Theorem 2.13. Universal axiomatization is formalized as closure under substructures only: Łoś–Tarski is not formalized, and `TKVF` as written is not a set of universal sentences (its `T`-convexity scheme has the totality and continuity of a definable function as premises) | `highlight_1` | `Highlights` |

### The saturated extension and the second highlighted result (M6, S5, P17): proved

| Target | Lean (`PseudoExp.Section1`) | Module |
| --- | --- | --- |
| M6: for every regular `κ`, the Hahn model has a `κ`-saturated elementary extension `𝕌` in `L_TK` carrying a model of `TKVF` | `exists_saturated_hahn` | `Highlight2` |
| M6: `κ = (#𝕄 + #L_TK)⁺` is regular and exceeds the base and the language | `kappaHahn`, `isRegular_kappaHahn` | `Highlight2` |
| S5, sets: for an elementary `j : M ↪ₑ N`, `A ↦ j⁻¹(A)` is a bijection from the sets definable over `j(M)` to the definable sets of `M` | `definable_preimage`, `exists_definable_preimage_eq`, `eq_of_preimage_eq`, `definableEquiv` | `Definable` |
| S5, bijections: a function with graph definable over `j(M)` restricts to a definable function of `M`, and is a bijection between `j(M)`-definable sets exactly when the restriction is one between their preimages; conversely every definable bijection of `M` extends | `exists_restrict_of_graph`, `bijOn_iff_restrict`, `exists_extend_of_graph`, `exists_bijOn_extend` | `Definable` |
| S5 for `VF_*`: Section 4's `VF_*` over `j(M)` in `N` and `VF_*` of `M` (base `M`) have the same objects and isomorphisms up to `j⁻¹`; their classes are isomorphic for disjoint union and product (given `j 0 = 0`, `j 1 = 1`) | `vfPre`, `vfPre_iso_iff`, `vfPre_surjective`, `gvfEquiv`, `gvfRingEquiv`, `gvfEquiv_one` | `HahnVF` |
| P17, the second highlighted result, in `𝕌` over the base `S = 𝕄`: Section 4's `Hyp4X` holds, so `∫ : gsk VF_* ≃+* 𝒪 ⌞ 𝒪`, `ggk VF_* ≃+ ℤ`, and the square commutes | `highlight_2` | `Highlight2` |
| P17 for the paper's `VF_*` of `ℝ((t^ℝ))`, its definable sets and definable bijections: top arrow `φ : gsk VF_*(𝕄) ≃+* 𝒪 ⌞ 𝒪`; bottom arrow `ψ : ggk VF_*(𝕄) ≃+ ℤ`, the groupification of `φ` followed by Section 4's `DimEuler2.groupEquiv`; vertical arrows the groupifications; the square commutes, and on `of x` it gives the Euler characteristic of `φ x` | `highlight_2_hahn` | `Highlight2` |

`highlight_2` and `highlight_2_hahn` assume the cited inputs of M1–M3 and Section 4's cited
hypotheses for `T_an^D` (table below). `𝕌` is produced by the proof, so the hypotheses that
Section 4 states for one model of `TKVF` (`VdDEuler`, `YinCor56`, `YinLemma324`, `VdDFamily`,
`YinLemma524`, `YinLemma526`) are asked of every model of `TKVF` for `T_an^D`. Both results state
`∫ 1 = 1`, from Section 4's `Hyp4X.integral_one_yin` (and `gvfEquiv_one` for the transport to
`𝕄`). In `highlight_2_hahn` the top arrow is Section 4's `∫` in the saturated extension `𝕌`, transported
along `gvfRingEquiv`; that it does not depend on the choice of `𝕌` (the paper's "canonical") is not
formalized.

**Construction.** `T` is the set of universal sentences of `L_an^D` true in `ℝ_an^D` (`TanD`).
`T_exp` is the same for `(ℝ_an^D, exp, log)` (`TexpD`).
- *Uncited facts.* The universal axioms of ordered fields, of the root symbols and of `exp`, `log`
  belong to them, so every model has these properties with no citation.
- *Cited facts.* Completeness (DMM94's universal axiomatization), quantifier elimination,
  o-minimality, polynomial boundedness and the exponents at `ℝ`.

On `𝕄 = ℝ((t^ℝ))`:
- `K` is the set of constant series;
- `exp` and `log` on `K` are the real ones;
- `K ≅ (ℝ, exp, log)` as `L_exp`-structures, which gives `K ⊨ T_exp`;
- the power scheme follows from Section 2's `power_scheme_of_rat`, since `E = ℚ`.

## Cited hypotheses

Each published result that is used but not formalized is an explicit, named hypothesis. Each
statement is about the structures built here, with these conventions:
- restricted analytic functions are indexed by the functions, each given on the cube by a power
  series absolutely convergent on some `[-ρ, ρ]^n` with `ρ > 1`;
- `0⁻¹ = 0`;
- `ⁿ√x = 0` for `x < 0`;
- `log x = 0` for `x ≤ 0`.

The symbols `⁻¹` and `ⁿ√` have quantifier-free definitions, and the conventions for `ⁿ√` of a
negative argument are interdefinable by terms. So each statement is a consequence of the source
as stated there, and each holds in the intended model. The DMM94 numbers were checked against the
paper on 30 November 2026. DMM94 states QE and universal axiomatization in `L_an((-)^{-1})`,
`L_an((-)^{-1}, (ⁿ√-)_n)` and `L_an(exp, log)`; `⁻¹` and `ⁿ√` have universal defining axioms there,
so both properties pass to `L_an^D` and `L_an^D ∪ {exp, log}`.

**Sources for o-minimality and polynomial boundedness (the author's decision, 30 November 2026).**
DMM94 does not prove that `ℝ_an` is o-minimal (its Introduction attributes this to van den
Dries 1986) or polynomially bounded, and it is not cited for either:
- o-minimality of `ℝ_an` and of its models: van den Dries–Lewenberg 1995, Introduction, Example 2,
  with Knight–Pillay–Steinhorn 1986;
- polynomial boundedness: van den Dries–Lewenberg 1995, Remark 4.3(2) with Prop. 4.2;
- Miller 1996 is not needed.

The paper's own citations for these facts were corrected to match, with the author's approval on
30 November 2026 (see "Corrections to the paper" below).

| Lean hypothesis | Statement | Source | Used in |
| --- | --- | --- | --- |
| `DMM94UniversalTan` | the universal part of `Th(ℝ_an^D)` entails every sentence true in `ℝ_an^D` (`T_an` is universally axiomatizable in `L_an^D`) | van den Dries–Macintyre–Marker 1994, Thm. 2.14 (an axiomatization of `T_an` by universal axioms and the `n`-th root axioms) and the paragraph after it (the extension by definitions with `⁻¹`, `ⁿ√` is universally axiomatized) | M1: `complete`; through it `qe`, `ominimal`, `polynomiallyBounded`, `exponents_full`; P1: `models_Tan_of_TanD`; S7: `hypogenousPaper_TanD` |
| `DMM94QETan` | `Th(ℝ_an^D)` eliminates quantifiers | DMM94, §2, the paragraph after Thm. 2.14 (QE in `L_an((-)^{-1})`, from Denef–van den Dries 1988, §4) | M1: `qe` |
| `OMinimalTan` | every model of `Th(ℝ_an^D)` is o-minimal | van den Dries–Lewenberg 1995, Introduction, Example 2 (`T_an` is a complete o-minimal theory); Knight–Pillay–Steinhorn 1986 (all models) | M1: `ominimal` |
| `PolyBoundedTan` | every model of `Th(ℝ_an^D)` is polynomially bounded | van den Dries–Lewenberg 1995, Remark 4.3(2) (`T_an` is polynomially bounded), with Prop. 4.2 (then every model is) | M1: `polynomiallyBounded` |
| `RationalExponentsRan` | a multiplicative map `ℝ⁺ → ℝ⁺` definable without parameters in `ℝ_an^D` is a rational power | Miller 1994, *Expansions of the real field with power functions* (the field of exponents of `ℝ_an` is `ℚ`); theorem number not yet checked against the paper | M1: `exponents_full` |
| `DMM94UniversalTexp` | the universal part of `Th(ℝ_an^D, exp, log)` entails every sentence true there | DMM94, Cor. 4.6 (`T_an(exp)` is complete and universally axiomatized in `L_an(exp, log)`) | M2: `complete`; through it `qe`, `ominimal` |
| `DMM94QETexp` | `Th(ℝ_an^D, exp, log)` eliminates quantifiers | DMM94, Cor. 4.5 (QE in `L_an(exp, log)`) | M2: `qe` |
| `OMinimalTexp` | every model of `Th(ℝ_an^D, exp, log)` is o-minimal | DMM94, Cor. 5.13 (`(ℝ_an, exp)` is o-minimal); Knight–Pillay–Steinhorn 1986 (all models) | M2: `ominimal` |
| `HahnExpansion` | `ℝ((t^ℝ))` expands to an `L_an^D`-structure that is an elementary extension of `ℝ_an^D` through the constant series and has the Hahn field operations and order | van den Dries–Speissegger 2000, Cor. 10.3; for `T_an`, DMM94, Cor. 2.11 (`ℝ_an ≼ K` for real closed `K`, in particular `ℝ_an ≼ ℝ((t^Γ))_an` for divisible `Γ`) | M3–M5 (as the proposition `HahnExpansion`); its data, the structure, `e`, `he`, `hF`, are explicit arguments in P2.4–P2.5, P5, P6, P8, P11–P14, P16, M6 and P17 |
| `VdDL27` | in a model of `Th(ℝ_an^D)`, the convex hull of an elementary substructure is `T`-convex (generalized Euler's `ConvexHullOfElementarySubstructureIsTConvex`) | van den Dries–Lewenberg 1995, (2.7) | M3: `tconvex`; as an explicit argument of `hahnTKVFModel` and `hahnD`, also M4–M6, P5, P6 (`hahnKEquiv`, `exists_hahn_residue_LEquiv`), P16 and P17 |
| `ConvexHenselian` | a convex valuation ring of a real closed ordered field is henselian | Engler–Prestel, *Valued Fields*, Thm. 4.3.7 | P2.5: `henselian_hahnRing` only (decision S6) |
| `TConvexQE`, `ResidualStep`, `ValuationalStep` | Section 2's cited hypotheses of Theorem 2.13 | see Section 2's README | M4: `isComplete_TKVF_an`, `exists_prime_model_TKVF_an`; P16: `highlight_1` |
| `TConvexQE`, `TCVFExpansionInputs` | Section 2's cited inputs of the expansion to `TCVF` | see Section 2's README | P5: `hahn_TCVF` |
| `TConvexQE`, `ResidualStep`, `ValuationalStep`, `MarkerSteinhornTame`, `TheoremA`, `Prop58b`, `Lemma328`, `CellCover`, `TermContinuity` | Section 4's theory-level cited hypotheses of `Hyp4X` (Theorems 2.13 and 4.2, Remark 2.14, Section 3) | see Sections 2–4's READMEs | P17: `highlight_2`, `highlight_2_hahn` |
| `VdDEuler`, `YinCor56`, `YinLemma324`, `VdDFamily`, `YinLemma524`, `YinLemma526` | Section 4's model-level cited inputs (van den Dries's Euler characteristic and Yin I), asked of every model of `TKVF` for `T_an^D` | see Section 4's README | P17: `highlight_2`, `highlight_2_hahn` |
| `TConvexResidueModel` | the `L_T`-structure of the residue field of a `T`-convex valuation ring, with `L_T`-sections of `res` (generalized Euler; van den Dries–Lewenberg 1995, Theorem 2.12 and Remark 2.16) | see Section 2's README (`exists_resK_equiv`) | P2.4, P6: `exists_hahn_residue_LEquiv` |

P8, P11, P13 and P14 are proved for the Hahn field with any `L_an^D`-expansion that is an elementary
extension of `ℝ_an^D` through the constant series (the data of `HahnExpansion`); they use no
further citation. `DMMFacts` bundles the first eight. Knight–Pillay–Steinhorn 1986 and van den
Dries 1986 are now in the paper's bibliography. The one source outside it is Engler–Prestel,
approved by the author on 30 November 2026 where the bibliography does not cover the need.

## Corrections to the paper

The formalization led to three corrections of Section 1 of the paper, each approved by the author
on 30 November 2026:
- **Sources for `T_an`.** The paper cites van den Dries 1986, van den Dries–Lewenberg 1995, (1.2),
  Example 2 and Remark 4.3, and Knight–Pillay–Steinhorn 1986 for the o-minimality and polynomial
  boundedness of `T_an` and of its models, and DMM94, Theorem 2.14 and the remark after it, for the
  universal axiomatization of `T_an` and its quantifier elimination in `L_an((-)^{-1}, (ⁿ√-)_n)`.
  DMM94 proves neither o-minimality nor polynomial boundedness. The Lean hypotheses `OMinimalTan`,
  `PolyBoundedTan`, `DMM94UniversalTan` and `DMM94QETan` follow these sources; the formalization
  does not use van den Dries 1986.
- **Hypogenous theories.** The paper's definition says that `L_T` contains
  `L_an((-)^{-1}, (ⁿ√-)_n)`, and that `T` extends `T_an` in that language, where `T_an` is
  universally axiomatizable and has quantifier elimination. This is how `HypogenousPaper` reads it,
  through a language map `L_an^D →ᴸ L_T`.
- **The `TCVF`-structure on `ℝ((t^ℝ))`.** The paper justifies it as the unique expansion, up to
  isomorphism, of the proper `T`-convex pair `(ℝ((t^ℝ)), 𝒪)` to a model of `TCVF`, and cites
  Yin I, Example 2.10 for the same construction on `ℝ((t^ℚ))`. This is the route of `hahn_TCVF`,
  through Section 2's `exists_canonical_TCVF`.

## Hand-over

- **Done (30 November 2026):** M1–M5. The setting of Sections 2–4 has a model for the intended
  theories: `TKVF`, and `TCVF^♭`, are satisfiable from the cited results above. Also P4, P5, P8 and
  P10–P16. Then M6, S5 and P17: the saturated extension, the correspondence of definable sets and
  bijections over `𝕄` (both directions, and for Section 4's `VF_*`), and the second highlighted
  result for the `VF_*` of `ℝ((t^ℝ))`. Then P1 (`T_an^D ⊨ T_an`), P2.3–P2.5 (maximal ideal,
  residue field, real closedness; henselianity from Engler–Prestel), P4.3 (`res ∘ ac`) and P9
  (`Δ`, two-sorted `π`), and S7 (the paper's definition of "hypogenous"). After a review of the
  formalization on 30 November 2026:
  `highlight_1` and `hahn_TCVF` are stated for the Hahn model's own structures (`hahnD`; the
  field, order and `L_an^D`-structure of the expansion); `RV` is isomorphic to the group of leading
  terms; `ℝ_an^D ≅ K ≅ 𝕜` as `T`-models; and `highlight_2_hahn` identifies the bottom arrow as the
  groupification of the top one followed by Section 4's `DimEuler2.groupEquiv`; both P17 results
  state `∫ 1 = 1`.
- **Status:** every target is proved except what the author left out: the natural
  interpretation of restricted analytic functions (P2.6, decision S2), the non-extendability of
  `exp` to all of `ℝ((t^ℝ))` (P8.1, decision S6), the "ample supply" of epigenous theories (P7, S6),
  P15 (no claim), the closing Remark (S6), and the expansion for a field of exponents larger than
  `ℚ` (S3). Two are proved in a weaker form than the text, and their Status lines say so: P16, where
  the universal axiomatization is formalized as closure of the models of `TKVF` under substructures
  (Łoś–Tarski is not formalized); and P17, where the independence of `∫` from the choice of the
  saturated extension ("canonical") is not formalized.
- **Local setup:**
  - `.lake/packages` is an APFS clone of `section 2/.lake/packages`, with no download.
  - `lake-manifest.json` was written from Section 4's.
  - generalized Euler's `Section2.HahnCanonicalExample` was compiled in the clone; it was not built
    before.
  - Section 4 was compiled in place (`section 4/.lake/build`) by the first build of P17, as
    approved.
