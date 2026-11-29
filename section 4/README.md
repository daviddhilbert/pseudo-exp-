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
| Lemma 4.13 (blowups of exact length `m`: `BlowupN`) | `Hyp4K.lemma_4_13` (on classes: `cstepLe_diamond`, `diamond_same`, with `Generic.blowup_exact_grid`) | `Lemma413` |
| Remark 4.12: `isp` is the kernel of the semiring map `gsk Λ[*] → 𝒪 ⌞ 𝒪`, which is onto; hence `gsk Λ[*] / isp ≅ 𝒪 ⌞ 𝒪` and `ggk Λ[*] / isp ≅ ℤ` | `Hyp4K.isp_iff`, `toDE2`, `ispCon`, `ispQuotEquiv`, `DimEuler2.groupEquiv` | `Blowups`, `GradedAlg`, `Groupification` |
| Definition 4.1: `VF_*` (objects, definable bijections), `VF_n` (`InDim`); the iso classes form an additive monoid under disjoint union | `VFObj`, `VFObj.Iso`, `VFObj.InDim`, `GVF` | `VFCat`, `Lift` |
| Definition 4.5: `𝕃_i(X) = (1 + 𝔪)^i × X`, `𝕃U = ∐ 𝕃_i(U_i)`; on classes `𝒪[X] → gsk VF_*`, additive | `liftOne`, `liftG`, `Hyp4K.lbar`, `Hyp4K.lift_class` | `Lift2`, `Lemma420` |
| Proposition 4.6: every object of `VF_*` is isomorphic to `𝕃U`; `𝕃` is onto on classes | `Hyp4.exists_lift`, `Hyp4.prop_4_6` | `Prop46` |
| An `RV`-pullback is isomorphic to `𝕃` of its graded `lg`-data (the reading of an `RV`-pullback as an object of `Λ[≤ n]`) | `pullback_iso`, `pullbackG` | `Pullback`, `PullbackIso` |
| Lemma 4.20 | `Hyp4K.lemma_4_20` (via `Hyp4K.liftOne_blowup`: `𝕃_{j+1}(C) ≅ 𝕃_{j+1}(C × Q) ⊔ 𝕃_j(C)`) | `Lift3`, `Lemma420` |
| Proposition 4.25, "if" | `Hyp4K.lift_iso_of_isp` | `Lemma420` |
| Lemma 4.14, for `RV`-pullbacks: a special bijection on an `S`-definable `RV`-pullback `X` changes the class of its graded `lg`-data by blowups (one component: blowups at the codes of its locus in degrees `1, …, N`); so `τ = toDE2 ∘ gcls ∘ pullbackG` does not change | `Hyp4K.cbstar_comp`, `Hyp4K.cbstar_chain`, `Hyp4K.toDE2_chain` | `CompFrozen`, `CompClass` |
| In an `RV`-pullback, the number of coordinates not frozen at a point is at most `dim` (the polydisc projects onto an open box) | `card_le_projectionDimension_hull`, `card_compl_frozenFS_le_dimDef` | `DimGraded` |
| Proposition 4.6 for `VF_n`: every object of `VF_n` is isomorphic to `𝕃U` with `U ∈ Λ[≤ n]`; conversely `𝕃U ∈ VF_n` for `U ∈ Λ[≤ n]` | `Hyp4.prop_4_6_graded`, `liftG_inDim` (with `liftG_iso_of_parts`) | `Prop46Graded` |
| `𝕃U` is an `RV`-pullback whose graded `lg`-data has the class of `U` | `isRVPullback_liftG`, `Hyp4K.gcls_pullbackG_liftG` | `LiftPullback` |
| Lemma 4.14: for a special bijection `T` on `𝕃U`, `U_T` has the class of (is isomorphic in `Λ[*]` to) a blowup of `U` | `Hyp4K.lemma_4_14` | `LiftPullback` |
| Fubini over definable families in `K`: the base is cut into definable pieces where all fiber classes are constant; graded families with fiberwise equal classes in `𝒪 ⌞ 𝒪` have equal classes in `𝒪 ⌞ 𝒪` (the assembly step of Lemma 4.21, decision U6) | `Hyp4K.exists_levels`, `Hyp4K.toDE2_fubini` | `KFubini` |
| Definition 4.15: relatively unary and relatively special bijections (ambient arity kept, decision U8; a fiber is read through the chart `x ↦ (x_i, KΔ-coordinates)`, its special bijection is a chain valid over `tkClosure (S ∪ range a)`); the inverse of a relatively unary bijection is relatively unary | `KDTail`, `prOther`, `vfFiber`, `vfChart`, `RelUnary`, `RelSpecial`, `RelUnary.symm` | `RelUnary` |
| Example 4.16, **for `RV`-pullbacks** (a change from the paper; see the notes): a special bijection of length `1` on an `S`-definable `RV`-pullback `A ⊆ VF^(k+1) × KΔ^(N − k − 1)` that targets the `VF`-coordinate `i` is relatively special in the `(i, i)`-coordinate. On the way: a component on an `RV`-pullback restricts to a component on each slice (other coordinates fixed), over any base containing the constants of the slice | `example_4_16`, `IsComp.slice` (with `sliceEmb`, `frozen_slice_iff`, `hullPolydisc_slice`, `compFun_slice`) | `Example416` |
| Two `RV`-pullbacks parametrized compatibly (same `lg`-fibers, same degrees) have the same graded class; padding does not change it | `Hyp4K.gcls_eq_of_span`, `Hyp4K.gcls_padTo` | `Lemma419` |
| Lemma 4.19 (sets in `VF × KΔ^m`, any special bijections onto `RV`-pullbacks; the conclusion is the equality in `𝒪 ⌞ 𝒪`, which is `isp` by Remark 4.12) | `Hyp4.lemma_4_19`, `Hyp4.toDE2_eq_of_bijOn` | `Lemma419` |

Generic lemmas copied from generalized Euler (decision U4): `GenericInduction`.

## Cited hypotheses

| Hypothesis | Source | Used in |
| --- | --- | --- |
| `VdDEuler` | van den Dries, *Tame topology*, Chapter 4, §§1–2 (dimension and Euler characteristic of definable sets and of definable families) and Chapter 8, (2.11) (classification up to definable bijection), for the o-minimal `T_exp`-model `K` (decision U2) | Theorem 4.2 and everything after it |
| `VdDFamily` | van den Dries, *Tame topology*, Chapter 4, (1.5) and (2.10): for a definable family in `K`, the sets of parameters whose fiber has a given dimension, or a given Euler characteristic, are definable, and the fibers have finitely many Euler characteristics (author's standing decision of 28 November 2026 on results of van den Dries) | `Hyp4K.exists_levels`, `Hyp4K.toDE2_fubini` (for Lemma 4.21) |
| `TConvexQE`, `ResidualStep`, `ValuationalStep` | Section 2: the cited hypotheses of Theorem 2.13 | elementarity of `S`, Remark 2.14 |
| `MarkerSteinhornTame`, `TheoremA`, `Prop58b`, `Lemma328`, `CellCover` | Section 2: the cited hypotheses of Remark 2.14 | `edef_toK` (Theorem 4.2) |

| `YinCor56` | Section 3: Yin I, Corollary 5.6 | Proposition 4.6 (through Corollary 3.5) |
| `YinLemma324` | Section 3: Yin I, Lemma 3.24 | Lemma 4.19 (through Lemma 3.9); an explicit argument of `Hyp4.lemma_4_19` |

They are bundled with the base `S` (closed under `L_TK`) in `Hyp4K`; `Hyp4` adds those of
Corollary 3.5 (`YinCor56`, `Γ(S)` nontrivial, `κ`-saturation with `#S < κ`). `YinLemma324` and
`VdDFamily` are separate arguments of the results that use them.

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
- **Lemma 4.14** is proved for any `S`-definable `RV`-pullback `X`, not only for `𝕃U`: for one
  component `c`, the codes of `c(X)` in degree `k` are, up to `S`-definable bijections, the codes of
  `X ∖ L` in degree `k`, `C_k × Q` and `C_{k+1}`, where `C_k` are the codes of the locus `L` in
  degree `k` (the points with `x_i ≠ λ(x)` go to `C_k × Q` through `(ac, vv)` of
  `(x_i − λ(x)) / x_i`; those with `x_i = λ(x)` lose a degree). This is a chain of blowups at
  `C_1, …, C_N` in increasing degree (`cbstar_of_coeffs`).
- **Lemma 4.19** is proved with the invariant `τ` instead of an isomorphism `U_T ≅ V_R`: Lemma 3.9
  gives special bijections whose images correspond fiber by fiber, with the same degenerate fibers;
  with one `VF`-coordinate the degree of a polydisc is `0` or `1`, and `0` exactly on points, so the
  graded classes agree (`gcls_eq_of_span`), and Lemma 4.14 (for `RV`-pullbacks) compares with any
  other special bijections.
- **Lemma 4.13** is proved on classes: two steps from one class are completed to a common class by
  one step each, in the same degrees (steps in different degrees commute; in the same degree the
  complements are chosen by dimension and Euler characteristic), then the exact-length grid, and
  each step is realized by a blowup of objects.
- **Example 4.16 is stated for `RV`-pullbacks** (author's decision of 29 November 2026). The
  paper states it for every definable `A`, and in that generality it fails, in the paper's own
  definitions as well as in this representation. Counterexample: `N = 2`, `k = 1`, `t ≠ 0`, and
  `A = {(x, x) : rv(x) = t}`, the diagonal of `rv⁻¹(t)²`. No coordinate of `A` is frozen, so
  `RVH(A) = rv⁻¹(t)²`. The centripetal transformation `T(x₁, x₂) = (x₁ − x₂, x₂)` with focus map
  `λ(x₂) = x₂` (followed by regularization) is a special bijection of length `1` on `A`. Take the
  `(1, 1)`-coordinate and the fiber over `a = sn(t)`. That fiber is the single point `sn(t)`, which
  is an `RV`-polydisc (`{sn(t)} = sn({t})`, its coordinate frozen at `sn(t)`). So `RVH(A_a) = A_a`
  and the coordinate is frozen there. A special bijection on `A_a` keeps frozen coordinates, since
  they are counted among the `KΔ`-coordinates of the polydisc. But `T` sends `sn(t)` to `0`. So
  `T ↾ A_a` is not a special bijection and `T` is not relatively special. Over `a ≠ sn(t)` nothing
  goes wrong: the hull of the fiber is the disc `rv⁻¹(t)`, and the focus `a` is definable over
  `S⟨a⟩`.

  The reading of the paper's definitions behind this is confirmed:
  1. the `RV`-hull is the intersection of the `RV`-pullbacks containing the set, and is itself an
     `RV`-pullback;
  2. a single point `sn(t)` is its own `RV`-polydisc, with its coordinate frozen, so it is its own
     `RV`-hull;
  3. a special bijection of length `1` acts, on each polydisc `rv⁻¹(t) × a` of `RVH(A)`, by an
     `L_TRV`-definable special bijection on the whole of `rv⁻¹(t)` that targets a coordinate not
     frozen there.

  One precision: a point `c` not of the form `sn(t)` is not an `RV`-polydisc, and its hull is the
  whole disc `rv⁻¹(rv c)`. So the gap appears exactly when the trace of a fiber on an `rv`-fiber is
  frozen in the moved coordinate while that coordinate is not frozen in `RVH(A)`. For an
  `RV`-pullback this cannot happen. The trace of `A` on an `rv`-fiber is a polydisc, so the fiber's
  trace is a slice of it, with the same frozen coordinates (`frozen_slice_iff`). The restriction of
  the component to the slice is then a component over `S⟨a⟩` (`IsComp.slice`).
- **Remark 4.12** is proved as: `(U, V) ∈ isp` iff `U`, `V` have the same image in `𝒪 ⌞ 𝒪`
  (`isp_iff`). Lemma 4.10 gives the converse direction in positive top degree.

## Open

- Lemma 4.17; the standard contractions (Definition 4.18); Lemmas 4.21–4.24;
  Proposition 4.25 ("only if"); Theorem 4.26.
- **Dimension of `VF`-sets.** Section 2's dimension theory (Remark 2.21, under its bundle
  `DimHyp`: `ω`-saturation and the cited hypotheses of Remark 2.21 (a); no new cited hypothesis) is
  used for Proposition 4.6 for `VF_n`. Lemma 4.21's index `k + l` and Theorem 4.26 for `VF_n` will
  use it too.
- **Fubini over definable families in `K`** is proved (`KFubini`) from the cited `VdDFamily` and
  `VdDEuler.fiber`; it is the assembly step of Lemma 4.21.