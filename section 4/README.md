# Section 4 · Universal additive invariant

Lean 4 formalization of Section 4 of the paper, in progress. Run the following from this
directory.

```sh
lake build
```

The package uses the Lean and Mathlib revisions of the sibling projects and requires Section 3 by
path. Import `PseudoExpSection4` for the public declarations.

[TARGETS.md](TARGETS.md) lists every item of the section with its intended statement and
prerequisites. [REUSE.md](REUSE.md) holds the reuse survey and the decisions U1–U9, approved by the
author on 29 November 2026.

## Status

A result counts as proved when it compiles without `sorry`, its full type has been inspected, and
`#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`. The results below are
proved in this sense, under the cited hypotheses listed further down.

| Item | Lean | Module |
| --- | --- | --- |
| The base `S` is an elementary substructure: nonempty `S`-definable sets have points in `S` | `exists_mem_of_tkDef` | `Elementary` |
| Subsets of powers of `K`: `L_TK` over `S` versus `L_exp(K)` (Remark 2.14 and relativization) | `edef_toK`, `tkDef_ofK` | `KTransfer` |
| Moving the parameters of a definable bijection into `S` | `exists_bijOn_of_formula` | `DefK` |
| `Def^C_K`, read inside `𝕌` (decision U1) | `KObj`, `KObj.Iso` | `Theorem42` |
| Theorem 4.2 | `theorem_4_2` | `Theorem42` |
| Paragraph after Theorem 4.2: `gsk Def^C_K ≅ 𝒪`, with `+` the disjoint union and `·` the product; `(0, 0)` absorbing; `ℕ ⊆ 𝒪` | `GK.equiv`, `GK.mk_add`, `GK.mk_mul`, `DimEuler`, `DimEuler.ofNatHom` | `KGroth`, `DimEuler` |
| Paragraph after Theorem 4.2: `ggk Def^C_K ≅ ℤ` | `DimEuler.groupEquiv` | `Groupification` |
| Definition 4.3 and the paragraph after Remark 4.4: `Λ[≤ n]`, and `gsk Λ[*] = 𝒪[X]` (an object is determined up to isomorphism by its class) | `GObj`, `Hyp4K.gcls`, `Hyp4K.giso_iff` | `Blowups` |
| Notation before Definition 4.7: `Q`, of class `(2, 2)` | `Hyp4K.Q`, `Hyp4K.kcls_Q` | `Blowups` |
| Definition 4.7: blowups | `Hyp4K.IsBlowup`, `Hyp4K.BlowupStar` | `Blowups` |
| Definition 4.8: the Euler characteristic `χ([U])`; blowups do not change it | `gEuler`, `Hyp4K.gchi`, `toDE2_CBStar` | `GradedAlg`, `BlowupAlg` |
| Lemma 4.9 (`l ≥ 3`) | `Hyp4K.lemma_4_9` (on classes: `lemma_4_9_alg`) | `Blowups`, `BlowupAlg` |
| Lemma 4.10, and the observation after it | `Hyp4K.lemma_4_10`, `Hyp4K.not_isp_of_topFull` | `Blowups` |
| Definition 4.11: `isp` | `Hyp4K.Isp` | `Blowups` |
| Remark 4.12: `isp` is the kernel of the semiring map `gsk Λ[*] → 𝒪 ⌞ 𝒪`, which is onto; hence `gsk Λ[*] / isp ≅ 𝒪 ⌞ 𝒪` and `ggk Λ[*] / isp ≅ ℤ` | `Hyp4K.isp_iff`, `toDE2`, `ispCon`, `ispQuotEquiv`, `DimEuler2.groupEquiv` | `Blowups`, `GradedAlg`, `Groupification` |

Generic lemmas copied from generalized Euler (decision U4): `GenericInduction`.

## Cited hypotheses

| Hypothesis | Source | Used in |
| --- | --- | --- |
| `VdDEuler` | van den Dries, *Tame topology*, Chapter 4, §§1–2 (dimension and Euler characteristic of definable sets and of definable families) and Chapter 8, (2.11) (classification up to definable bijection), for the o-minimal `T_exp`-model `K` (decision U2) | Theorem 4.2 and everything after it |
| `TConvexQE`, `ResidualStep`, `ValuationalStep` | Section 2: the cited hypotheses of Theorem 2.13 | elementarity of `S`, Remark 2.14 |
| `MarkerSteinhornTame`, `TheoremA`, `Prop58b`, `Lemma328`, `CellCover` | Section 2: the cited hypotheses of Remark 2.14 | `edef_toK` (Theorem 4.2) |

They are bundled with the base `S` (closed under `L_TK`) in `Hyp4K`.

## Notes on the statements

- **Theorem 4.2** is stated for `Def^C_K` read inside `𝕌`: objects are `S`-definable subsets of
  powers of `K`, morphisms `S`-definable bijections. The cited classification gives a bijection
  definable in `K` with parameters from `K`; the parameters for which a formula defines a bijection
  between the two sets form a nonempty `S`-definable set, which has a point in `S` because `S` is an
  elementary substructure (`exists_bijOn_of_formula`).
- **Blowups** are defined up to isomorphism (the definition fixes `F` to be the identity of the
  locus `C`; any isomorphism `U → C` gives an isomorphic result). Lemma 4.9 is proved on classes
  first (`lemma_4_9_alg`, following the author's proof with the approved corrections) and each step
  is then realized by a blowup of objects, the loci being found with prescribed classes by the
  realization lemma `Hyp4K.exists_sub` (Theorem 4.2 and the surjectivity of the classes).
- **Remark 4.12** is proved as: `(U, V) ∈ isp` iff `U`, `V` have the same image in `𝒪 ⌞ 𝒪`
  (`isp_iff`). Lemma 4.10 gives the converse direction in positive top degree.

## Open

- Lemma 4.13 and everything from Definition 4.1 (`VF`-categories) on: the lifting map, Proposition
  4.6, Lemmas 4.14–4.24, Proposition 4.25, Theorem 4.26.
- **Dimension of `VF`-sets.** Definition 4.1 asks for `dim ≤ n`. The graded statements (Proposition
  4.6 for `VF_n`, the index `k + l` in Lemma 4.21, Theorem 4.26 for `VF_n`) need that `dim` is
  invariant under definable bijections and that an `RV`-polydisc with `i` coordinates not frozen has
  dimension `i`. Section 2 does not prove these (Remark 2.21 (b), (c) were left open, decision D7).
  The semiring statements for `VF_*` do not need them. A decision of the author is needed.
