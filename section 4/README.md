# Section 4 · Universal additive invariant

Lean 4 formalization of Section 4 of the paper. On 30 November 2026 the author corrected the
paper where the formalization showed it necessary (see the notes): Example 4.16 is stated for
`RV`-pullbacks, with a counterexample for other sets; the paragraph before Definition 4.18 records
the degree of each contracted coordinate and no longer lifts the steps; Lemma 4.23 holds modulo
`isp`; and Corollary 4.22, Lemma 4.23 and Lemma 4.24 are stated for sets with graded
`KΔ`-coordinates, with the proofs of the formalization. The items are proved under the cited
hypotheses below, with these exceptions, recorded in the notes:

- not formalized: the observation after Lemma 4.17 (accepted by the author with the paper
  unchanged); the converse remark of Example 4.16; and, in the paragraph after Definition 4.1,
  that `𝒪` is also the Grothendieck semiring of the definable sets in any other o-minimal field;
- stated in a restricted form: Lemma 4.17, for `k ≥ 1`; Lemma 4.19 for all of `VF_1`, for sets in
  the same `VF^{n₀+1}` and standard contractions in the default order;
- the steps of standard contractions form a wider class than the paper's (accepted by the author
  with the paper unchanged).

Run the following from this directory.

```sh
lake build
```

The package uses the Lean and Mathlib revisions of the sibling projects and requires Section 3 by
path. Generalized Euler is pinned, through Section 2, at commit `12da2d7` since 22 December 2026:
release v1.0.4 with seven generic modules imported from hilbert-mathlib, which also owns `DimEuler`,
`GradedAlg`, `Groupification` and `GroupRing` of this section. It was at v1.0.4 (`fc88d5f`) from
30 November 2026 (before that at v1.0.2, `1a631ea`, and at `b2682573`). v1.0.4 repairs
`MMSBijectionDimension`, its siblings and `RestrictedAnalyticHahnFacts.universal`, which Section 4
does not reach; Section 4 builds against it, and all its declarations use only `propext`,
`Classical.choice` and `Quot.sound`.
Import `PseudoExpSection4` for the public declarations.

[TARGETS.md](TARGETS.md) lists every item of the section with its intended statement and
prerequisites. [REUSE.md](REUSE.md) holds the reuse survey and the decisions U1–U9, approved by the
author on 29 November 2026.

## Status

A result counts as proved when it compiles without `sorry`, its full type has been inspected, and
`#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`. The results below are
proved in this sense, under the cited hypotheses listed further down.

Some results are stated with an input that is itself proved here from the cited hypotheses:
`Hyp4X.BijInv` (standard contractions of definably bijective sets have the same class),
`Lemma423Input` (Lemma 4.23) and `Lemma417Input` (Lemma 4.17). These inputs are not cited
hypotheses. They are discharged by `Hyp4X.bijInv_of_yin`, `Hyp4X.lemma423Input_of_yin` and
`Hyp4X.lemma417Input_of_yin`, from `VdDFamily`, `YinLemma524` and `YinLemma526`. The main results
with the inputs discharged, under the cited hypotheses only:

| Item | Lean | Module |
| --- | --- | --- |
| Lemma 4.19 for all of `VF_1` | `Hyp4X.lemma_4_19_vf1_yin` | `MainYinRing` |
| Lemma 4.23 | `Hyp4X.lemma423Input_of_yin` | `Lemma423Derive` |
| Lemma 4.24; the independence of the order of contraction | `Hyp4X.lemma_4_24_yin`, `Hyp4X.contrVal_perm_yin` | `MainYin` |
| Lemma 4.17 | `Hyp4X.lemma417Input_of_yin` | `Lemma417Full` |
| Proposition 4.25 | `Hyp4X.prop_4_25_yin` | `MainYin` |
| Theorem 4.26: `∫ : gsk VF_* ≃+* 𝒪 ⌞ 𝒪`, with `∫ [A] = [U] / isp` iff `[A] = [𝕃U]`; for `VF_n`; upon groupification | `Hyp4X.integralRingYin`, `Hyp4X.integralRingYin_mk_eq_iff`, `Hyp4X.integral_inDim_yin`, `Hyp4X.groupEquivYin` | `MainYin` |
| Theorem 4.26 onto `gsk Λ[*] / isp` (the quotient of the semiring `gsk Λ[*]` by the congruence `isp`); groupification as rings; `gsk VF_*` a commutative semiring | `Hyp4X.integralRingIspYin`, `Hyp4X.integralRingIspYin_mk_eq_iff`, `Hyp4X.ggkRingEquivYin`, `Hyp4X.ggk_of_mul_yin`, `Hyp4X.ggk_of_one_yin`, `Hyp4X.gvfCommSemiringYin` (also `Hyp4.gvfSemiring`, which needs no input) | `MainYinRing`, `Prop46Ring` |
| Theorem 4.26: the commuting square (the groupification sends `x ∈ gsk VF_*` to `χ(∫ x)`); `∫ 1 = 1` | `Hyp4X.groupEquivYin_of`, `Hyp4X.integral_one_yin` | `MainYinRing` |

All results:

| Item | Lean | Module |
| --- | --- | --- |
| The base `S` is an elementary substructure: nonempty `S`-definable sets have points in `S` | `exists_mem_of_tkDef` | `Elementary` |
| Subsets of powers of `K`: `L_TK` over `S` versus `L_exp(K)` (Remark 2.14 and relativization; definable in `K` over `A ⊆ K` gives `L_TK`-definable over `A`) | `edef_toK`, `tkDef_ofK_over`, `tkDef_ofK` | `KTransfer` |
| Moving the parameters of a definable bijection into `S` | `exists_bijOn_of_formula` | `DefK` |
| `Def^C_K`, read inside `𝕌` (decision U1) | `KObj`, `KObj.Iso` | `Theorem42` |
| Theorem 4.2 | `theorem_4_2` | `Theorem42` |
| Paragraph after Theorem 4.2: `gsk Def^C_K ≅ 𝒪`, with `+` the disjoint union and `·` the product; `(0, 0)` absorbing; `ℕ ⊆ 𝒪` | `GK.equiv`, `GK.mk_add`, `GK.mk_mul`, `DimEuler`, `DimEuler.ofNatHom` | `KGroth`, `DimEuler` |
| Paragraph after Theorem 4.2: `ggk Def^C_K ≅ ℤ` | `DimEuler.groupEquiv` | `Groupification` |
| Paragraph after Theorem 4.2: `ggk Def^C_K ≅ ℤ` as rings, with the multiplication for which `of` is multiplicative (the groupifications below are made rings in the same way: `commRingOfAddEquiv`) | `DimEuler.ringEquiv`, `DimEuler.of_mul`, `DimEuler.of_one`, `commRingOfAddEquiv`, `ringEquivOfAddEquiv` | `GroupRing` |
| Definition 4.3 and the paragraph after Remark 4.4: `Λ[≤ n]`; an object is determined up to isomorphism by its class in `𝒪[X]` | `GObj`, `Hyp4K.gcls`, `Hyp4K.giso_iff` | `Blowups` |
| Definition 4.3: `Λ[*]`, with padding, the graded disjoint union `(U ⊔ V)_i = U_i ⊔ V_i` and the graded product `(U × V)_k = ∐_{i + j = k} U_i × V_j`; `gcls` preserves them; **`gsk Λ[*] ≅ 𝒪[X]` as semirings** | `GObj.pad`, `Hyp4K.gsum`, `Hyp4K.gprod`, `Hyp4K.gcls_pad`, `Hyp4K.gcls_gsum`, `Hyp4K.gcls_gprod`, `LamObj`, `LamObj.Iso`, `Hyp4K.lamIso_iff`, `GLam`, `GLam.equiv` | `GradedSemiring` |
| Paragraph after Remark 4.4: `ggk Λ[*] ≅ ℤ[X]` (Euler characteristic on the coefficients), additively and as rings, for `gsk Λ[*]` read as `𝒪[X]` through `GLam.equiv` | `polyGroupEquiv`, `polyRingEquiv`, `poly_of_mul` | `GroupRing` |
| Notation before Definition 4.7: `Q`, of class `(2, 2)` | `Hyp4K.Q`, `Hyp4K.kcls_Q` | `Blowups` |
| Definition 4.7: blowups | `Hyp4K.IsBlowup`, `Hyp4K.BlowupStar` | `Blowups` |
| Notation before Definition 4.7: `Q₀ = Q ∪ {0}` (not used later) | `Hyp4K.Q0` | `Blowups` |
| Definition 4.8: the signature `sig(U) = (dim_K U_i, χ(U_i))_i`, which determines `U` up to isomorphism; the Euler characteristic `χ([U])`; blowups do not change it | `Hyp4K.sig`, `Hyp4K.sig_eq_iff`, `gEuler`, `Hyp4K.gchi`, `toDE2_CBStar` | `Blowups`, `GradedAlg`, `BlowupAlg` |
| Lemma 4.9 (`l ≥ 3`) | `Hyp4K.lemma_4_9`, `Hyp4K.lemma_4_9_sig` (on classes: `lemma_4_9_alg`) | `Blowups`, `BlowupAlg` |
| Lemma 4.10, and the observation after it (for `n > 0`, for `n = 0`, and for every `n`) | `Hyp4K.lemma_4_10`, `Hyp4K.not_isp_of_topFull`, `Hyp4K.not_isp_of_topFull_zero`, `Hyp4K.not_isp_of_topFull'` | `Blowups`, `LambdaPrime` |
| Definition 4.11: `isp` | `Hyp4K.Isp` | `Blowups` |
| Lemma 4.13 (blowups of exact length `m`: `BlowupN`) | `Hyp4K.lemma_4_13` (on classes: `cstepLe_diamond`, `diamond_same`, with `Generic.blowup_exact_grid`) | `Lemma413` |
| Remark 4.12: `(U, V) ∈ isp` iff `U`, `V` have the same image under the semiring map `gsk Λ[*] → 𝒪 ⌞ 𝒪`, which is onto | `Hyp4K.isp_iff`, `Hyp4K.lamIsp_iff`, `toDE2`, `toDE2_surjective` | `Blowups`, `GradedSemiring`, `GradedAlg` |
| Remark 4.12: `isp[n]` is a semigroup congruence (an equivalence compatible with the disjoint union of `Λ[≤ n]`) and **`isp[*]` is a semiring congruence on `gsk Λ[*]`**; under `gsk Λ[*] ≅ 𝒪[X]` it is the kernel `ispCon` of `toDE2`; hence `gsk Λ[*] / isp ≅ 𝒪 ⌞ 𝒪` and `ggk Λ[*] / isp ≅ ℤ` | `Hyp4K.isp_equivalence`, `Hyp4K.isp_gsumN`, `Hyp4K.LamIsp`, `Hyp4K.ispLam`, `Hyp4K.ispLam_eq`, `Hyp4K.ispLamQuotEquiv`, `ispCon`, `ispQuotEquiv`, `DimEuler2.groupEquiv` | `GradedSemiring`, `GradedAlg`, `Groupification` |
| Remark 4.12: `gsk Λ[0] / isp = gsk Λ[0] ≅ 𝒪 ≅ gsk Λ'[*] / isp` (`Λ'[*]`: finite objects in degree `0`; its classes are `finPart`); `ggk Λ[*] / isp ≅ ℤ` as rings | `Hyp4K.isp_zero_iff`, `Hyp4K.gobj_zero_iso_iff`, `finPart`, `Hyp4K.gcls_mem_finPart`, `Hyp4K.exists_gobj_finite`, `primeHom`, `primeHom_eq_iff`, `primeHom_surjective`, `DimEuler2.ringEquiv` | `LambdaPrime`, `GroupRing` |
| Definition 4.1: `VF_*` (objects, definable bijections), `VF_n` (`InDim`); the iso classes form an additive monoid under disjoint union | `VFObj`, `VFObj.Iso`, `VFObj.InDim`, `GVF` | `VFCat`, `Lift` |
| Paragraph after Definition 4.1: an `S`-definable subset of a power of `K` is definable in the `T_exp`-model `K` over `K(S)` (the parameters of Remark 2.14 moved into `S` by elementarity), and conversely, for a subset of `K^m`; two objects of `Def^C_K` are `S`-definably bijective if and only if their traces on `K` are bijective by a bijection with graph definable in `K` over `K(S)`. So `Def^C_K` read in `𝕌` and the `K(S)`-definable sets of `K` have the same objects and the same isomorphism relation (the bijections themselves are not matched one to one). `𝕃_0` is an equivalence of `Def^C_K` with `VF_0` (it lands in `VF_0`, is fully faithful and essentially surjective onto `VF_0`); on classes, `gsk Def^C_K ≅` the sub-semiring of `gsk VF_*` formed by the classes of `VF_0`, as semirings | `Hyp4K.edef_over`, `Hyp4K.edef_over_set`, `tkDef_ofK_kS`, `Hyp4K.tkDef_iff_edef_over`, `Hyp4K.iso_iff_edef_over`, `Hyp4.vf0_equiv_kObj`, `liftOne_zero_iso_iff`, `Hyp4.vf0RingHom`, `Hyp4.vf0Equiv`, `Hyp4.vf0Equiv_mk`, `Hyp4.mem_vf0RingHom_rangeS` | `VF0` |
| Definition 4.5: `𝕃_i(X) = (1 + 𝔪)^i × X`, `𝕃U = ∐ 𝕃_i(U_i)`; on classes `𝒪[X] → gsk VF_*`, additive | `liftOne`, `liftG`, `Hyp4K.lbar`, `Hyp4K.lift_class` | `Lift2`, `Lemma420` |
| Proposition 4.6: every object of `VF_*` is isomorphic to `𝕃U`; `𝕃` is onto on classes | `Hyp4.exists_lift`, `Hyp4.prop_4_6` | `Prop46` |
| Proposition 4.6: `𝕃 : gsk Λ[*] → gsk VF_*`, `[U] ↦ [𝕃U]`, is a surjective semiring homomorphism (on `GLam`, and on `𝒪[X]`); `gsk VF_*` is a commutative semiring (transported along `𝕃`, without Lemma 4.17) | `Hyp4.liftRingHom`, `Hyp4.liftRingHom_mk`, `Hyp4.liftRingHom_surjective`, `Hyp4K.lbar_mul`, `Hyp4K.lbar_one`, `Hyp4.gvfSemiring`, `Hyp4.lbarRingHom`, `Hyp4.lbarRingHom_surjective` | `Prop46Ring` |
| An `RV`-pullback is isomorphic to `𝕃` of its graded `lg`-data (the reading of an `RV`-pullback as an object of `Λ[≤ n]`) | `pullback_iso`, `pullbackG` | `Pullback`, `PullbackIso` |
| Lemma 4.20 | `Hyp4K.lemma_4_20` (via `Hyp4K.liftOne_blowup`: `𝕃_{j+1}(C) ≅ 𝕃_{j+1}(C × Q) ⊔ 𝕃_j(C)`) | `Lift3`, `Lemma420` |
| Proposition 4.25, "if" | `Hyp4K.lift_iso_of_isp` | `Lemma420` |
| Lemma 4.14, for `RV`-pullbacks: a special bijection on an `S`-definable `RV`-pullback `X` changes the class of its graded `lg`-data by blowups (one component: blowups at the codes of its locus in degrees `1, …, N`); so `τ = toDE2 ∘ gcls ∘ pullbackG` does not change | `Hyp4K.cbstar_comp`, `Hyp4K.cbstar_chain`, `Hyp4K.toDE2_chain` | `CompFrozen`, `CompClass` |
| In an `RV`-pullback, the number of coordinates not frozen at a point is at most `dim` (the polydisc projects onto an open box) | `card_le_projectionDimension_hull`, `card_compl_frozenFS_le_dimDef` | `DimGraded` |
| Proposition 4.6 for `VF_n`: every object of `VF_n` is isomorphic to `𝕃U` with `U ∈ Λ[≤ n]`; conversely `𝕃U ∈ VF_n` for `U ∈ Λ[≤ n]` | `Hyp4.prop_4_6_graded`, `liftG_inDim` (with `liftG_iso_of_parts`) | `Prop46Graded` |
| `𝕃U` is an `RV`-pullback whose graded `lg`-data has the class of `U` | `isRVPullback_liftG`, `Hyp4K.gcls_pullbackG_liftG` | `LiftPullback` |
| Lemma 4.14: for a special bijection `T` on `𝕃U`, `U_T` has the class of (is isomorphic in `Λ[*]` to) a blowup of `U` (`lemma_4_14` takes the definability of `T(𝕃U)` as an argument `hY`; `lemma_4_14'` derives it from the validity of `T`) | `Hyp4K.lemma_4_14`, `Hyp4K.lemma_4_14'` | `LiftPullback` |
| Fubini over definable families in `K`: the base is cut into definable pieces where all fiber classes are constant; graded families with fiberwise equal classes in `𝒪 ⌞ 𝒪` have equal classes in `𝒪 ⌞ 𝒪` (the assembly step of Lemma 4.21, decision U6) | `Hyp4K.exists_levels`, `Hyp4K.toDE2_fubini` | `KFubini` |
| Definition 4.15: relatively unary and relatively special bijections (ambient arity kept, decision U8; a fiber is read through the chart `x ↦ (x_i, KΔ-coordinates)`, its special bijection is a chain valid over `tkClosure (S ∪ range a)`); the inverse of a relatively unary bijection is relatively unary; the form `RelUnaryV` used for standard contractions is `RelUnary` with `A' = A`, `B' = B`, `j = i` | `KDTail`, `prOther`, `vfFiber`, `vfChart`, `RelUnary`, `RelSpecial`, `RelUnary.symm`, `relUnaryV_iff_relUnary` | `RelUnary`, `Prop425` |
| Example 4.16, **for `RV`-pullbacks** (as the paper states it since its correction of 30 November 2026; see the notes): a special bijection of length `1` on an `S`-definable `RV`-pullback `A ⊆ VF^(k+1) × KΔ^(N − k − 1)` that targets the `VF`-coordinate `i` is relatively special in the `(i, i)`-coordinate. On the way: a component on an `RV`-pullback restricts to a component on each slice (other coordinates fixed), over any base containing the constants of the slice | `example_4_16`, `IsComp.slice` (with `sliceEmb`, `frozen_slice_iff`, `hullPolydisc_slice`, `compFun_slice`) | `Example416` |
| Two `RV`-pullbacks parametrized compatibly (same `lg`-fibers, same degrees) have the same graded class; padding does not change it | `Hyp4K.gcls_eq_of_span`, `Hyp4K.gcls_padTo` | `Lemma419` |
| Lemma 4.19 (sets in `VF × KΔ^m`, any special bijections onto `RV`-pullbacks; the conclusion is the equality in `𝒪 ⌞ 𝒪`, which is `isp` by Remark 4.12) | `Hyp4.lemma_4_19`, `Hyp4.toDE2_eq_of_bijOn` | `Lemma419` |
| Lemma 4.19 for all of `VF_1` (sets of dimension at most `1`, both in the same `VF^{n₀+1}`; standard contractions in the default order, from the last coordinate to the first): the final objects of standard contractions of definably bijective sets are in `Λ[≤ 1]` with the same class; from `BijInv` (Lemma 4.17) and the index bound, not from Lemma 3.9 | `Hyp4X.lemma_4_19_vf1`; from Yin I: `Hyp4X.lemma_4_19_vf1_yin` | `Lemma419Gen`, `MainYinRing` |
| Base change to `𝕊⟨a⟩` for finitely many points `a` (the hypotheses are kept, with the same `VdDEuler`); fiberwise data glued by compactness into finitely many definable pieces | `Hyp4X`, `Hyp4X.change`, `exists_family`, `Hyp4X.exists_finite_cover`, `firstPiece` | `Uniform` |
| The paragraph before Definition 4.18 and Definition 4.18: one contraction step on the last `VF`-coordinate (`IsStep`), the `lg`-contracted set with the flag of the contracted coordinate (`contr`), sets with graded `KΔ`-coordinates (`KTail`, flags, `deg`, `gpart`) and their class `τG` in `𝒪 ⌞ 𝒪`; `ContrVal S Vd n m Fl A c`: some standard contraction of `A` has the class `c` (the paper records the degrees in the same way since its correction of 30 November 2026; see the notes) | `IsStep`, `contr`, `τG`, `ContrVal`; other orders: `permV` | `Contraction`, `OrderIndep` |
| Lemma 4.19 for sets with graded `KΔ`-coordinates | `Hyp4X.τG_eq_of_bijOn` | `ContrClass` |
| Standard contractions exist (Corollary 3.5 in the fibers over `𝕊⟨a⟩`, glued by compactness) | `Hyp4X.exists_fc`, `Hyp4X.exists_step`, `Hyp4X.exists_contrVal` | `FCPoint`, `FCGlue`, `ContrExist` |
| The standard contraction of an `RV`-pullback has the class of the set; that of `𝕃U` (padded) has the class of `U` | `Hyp4X.contrVal_of_isRVPullback`, `Hyp4X.contrVal_padN_liftG` | `ContrPullback`, `Prop425` |
| Lemma 4.21, the classes: fiberwise equal classes give equal classes of the standard contractions, in any common order | `Hyp4X.lemma_4_21_base`, `Hyp4X.lemma_4_21`, `Hyp4X.lemma_4_21_perm` | `Lemma421Base`, `Lemma421`, `OrderIndep` |
| A contraction step adds `1` to the degree only over a set of smaller dimension: the points with new flag `1` lie over `E` with `dim E + 1 ≤ dim(pr_VF A)` (a rank argument with Section 2's toolkit, under `DimHyp`) | `vfProj`, `Hyp4X.projDim_flag_one` | `DimFlag` |
| **Lemma 4.21 with the index `k + l`**: a standard contraction with its final object (`ContrEnd`); if the fibers have degrees at most `k` and `dim(pr_VF A) ≤ l`, the final object is in `Λ[≤ k + l]`; under the hypotheses of Lemma 4.21 the two objects are in `Λ[≤ k + l]` with the same class, that is, `isp`-related there | `ContrEnd`, `ContrEnd.tsl`, `Hyp4X.contrEnd_deg_le`, `Hyp4X.lemma_4_21_index`, `Hyp4X.lemma_4_21_index'` | `ContrIndex` |
| Corollary 4.22, for sets with graded `KΔ`-coordinates and a bijection that preserves the degrees (as the paper states it since its correction of 30 November 2026) | `Hyp4X.cor_4_22` | `Cor422` |
| Lemma 4.24 (from Lemma 4.23), for sets with graded `KΔ`-coordinates (as the paper states it since its correction of 30 November 2026) | `Hyp4X.lemma_4_24`, `Hyp4X.swap_two`; from Yin I: `Hyp4X.lemma_4_24_yin` | `Lemma424`, `MainYin` |
| The paragraph before Proposition 4.25, first part: the class of a standard contraction does not depend on the order of the coordinates; for a fixed order it is unique | `Hyp4X.ordInv`, `Hyp4X.contrVal_perm`, `Hyp4X.contrVal_unique` | `OrderIndep` |
| The paragraph before Proposition 4.25, second part: relatively unary bijections, and compositions of them, do not change the class of a standard contraction | `RelUnaryV`, `RUChainV`, `Hyp4X.contrVal_eq_of_relUnary`, `Hyp4X.contrVal_eq_of_chain` | `Prop425` |
| The class of a standard contraction is additive along a `KΔ`-coordinate and over definable finite partitions | `Hyp4X.contrVal_tsl`, `Hyp4X.contrVal_union`, `Hyp4X.contrVal_iUnion` | `TagAdd`, `Prop425` |
| Standard contractions of definably bijective sets have the same class | `Hyp4X.contrVal_eq_of_bij` | `Prop425` |
| Standard contractions over a larger base; the first `k` steps restrict to the fibers over the leading coordinates; comparison over the leading coordinates | `ContrVal.mono`, `Hyp4X.contrVal_fibK`, `Hyp4X.fiber_compare` | `ContrBase` |
| `KΔ`-coordinates copied in front as `VF`-coordinates keep the class; gluing classes over a `KΔ`-valued map; appended `KΔ`-coordinates; flags of constant degree | `Hyp4X.contrVal_frontJ`, `Hyp4X.glue_slices`, `Hyp4X.contrVal_appTail`, `Hyp4X.contrVal_flags_shift` | `ContrGlue`, `ContrTail` |
| The fibers of a `K`-partition are definable in the `T_convex`-reduct (an `L_TΓ`-formula compares values of terms only by `=` and the order, since the language of `T` is functional) | `cDefOn_realize_isTΓ`, `KPartition.cDefOn_slice` | `KPartReduct` |
| **Lemma 4.23** (from Yin I, Lemma 5.26, by a `K`-partition): for sets with graded `KΔ`-coordinates, the two orders of two coordinates give the same class in `𝒪 ⌞ 𝒪`, that is, **modulo `isp`** (as the paper states it since its correction of 30 November 2026); in the form `Lemma423Input` | `Hyp4X.swap2_of_yin`, `Hyp4X.lemma423Input_of_yin` | `Lemma423Derive` |
| **Lemma 4.17** (from Yin I, Lemma 5.24, by a `K`-partition of the graph and compactness): a definable bijection is, on the pieces of a definable finite partition, a composition of relatively unary bijections; in the form `Lemma417Input` (for `k ≥ 1`, with chains of `RelUnaryV`) | `Hyp4X.lemma417Input_of_yin` (with `FChain`, `Cert`, `FChain.glue_chain`) | `ChainFam`, `Lemma417Cert`, `Lemma417Glue`, `Lemma417Full` |
| Standard contractions of definably bijective sets have the same class (the use of Lemma 4.17 in Proposition 4.25): from Lemmas 4.17 and 4.23 (the paper's route), and directly from Yin I, Lemma 5.24 by gluing classes | `Hyp4X.BijInv`, `Hyp4X.bijInv_of_lemma417`, `Hyp4X.bijInv_of_lemmas_yin`, `Hyp4X.bijInv_of_yin` | `Prop425`, `Lemma417Full`, `Lemma417Derive` |
| **Proposition 4.25** | `Hyp4X.prop_4_25`; from Yin I: `Hyp4X.prop_4_25_yin` | `Prop425`, `MainYin` |
| **Theorem 4.26**: `∫ : gsk VF_* ≃+ 𝒪 ⌞ 𝒪`, with `∫ [A] = [U] / isp` iff `[A] = [𝕃U]`; for each `n`, `∫` maps the classes of `VF_n` bijectively onto those of `Λ[≤ n]` modulo `isp`; upon groupification `ggk VF_* ≃+ ℤ`, with the commuting square (`x ↦ χ(∫ x)`) | `Hyp4X.integral`, `Hyp4X.integral_mk_eq_iff`, `Hyp4X.integral_inDim`, `Hyp4X.groupEquiv`, `Hyp4X.groupEquiv_of`; from Yin I: `Hyp4X.integralRingYin_mk_eq_iff`, `Hyp4X.integral_inDim_yin`, `Hyp4X.groupEquivYin`, `Hyp4X.groupEquivYin_of` | `Theorem426`, `Prop46Ring`, `MainYin`, `MainYinRing` |
| **Theorem 4.26**, semirings: the product of `VF_*` on classes, `𝕃` multiplicative, `∫ : gsk VF_* ≃+* 𝒪 ⌞ 𝒪` and `≃+* gsk Λ[*] / isp` (the quotient of `GLam` by the semiring congruence `Hyp4K.ispLam`), with `∫ [A] = [U] / isp` iff `[A] = [𝕃U]`; `gsk VF_*` is a commutative semiring | `VFObj.prod_congr`, `VFObj.sigma_prod`, `liftOne_prod`, `Hyp4K.mk_liftG_mul`, `Hyp4X.integral_one`, `Hyp4X.integralRing`, `Hyp4X.integralRingIsp`, `Hyp4X.integralRingIsp_mk_eq_iff`, `Hyp4X.gvfCommSemiring`; from Yin I: `Hyp4X.integral_one_yin`, `Hyp4X.integralRingYin`, `Hyp4X.integralRingIspYin`, `Hyp4X.integralRingIspYin_mk_eq_iff`, `Hyp4X.gvfCommSemiringYin` | `Theorem426Ring`, `MainYin`, `MainYinRing` |
| **Theorem 4.26**, groupification as rings: `ggk VF_* ≃+* ℤ`, `of` multiplicative | `Hyp4X.ggkRingEquiv`, `Hyp4X.ggk_of_mul`, `Hyp4X.ggk_of_one`; from Yin I: `Hyp4X.ggkRingEquivYin`, `Hyp4X.ggk_of_mul_yin`, `Hyp4X.ggk_of_one_yin` | `Prop46Ring`, `MainYinRing` |

Generic lemmas copied from generalized Euler (decision U4), revision `b2682573`, section 5,
`Section5/BlowupIteration.lean` (unchanged at releases v1.0.2 and v1.0.4): `BlowupSteps`,
`blowupSteps_trans`, `blowup_exact_grid`, in `GenericInduction`. The two lemmas of
`Section5/ContractionOrderInduction.lean` also copied under U4 were removed on 30 November 2026,
unused: the independence of the order and the chain step are proved directly (`OrderIndep`,
`Hyp4X.contrVal_eq_of_chain`).

## Cited hypotheses

| Hypothesis | Source | Used in |
| --- | --- | --- |
| `VdDEuler` | van den Dries, *Tame topology*, Chapter 4, §§1–2 (dimension and Euler characteristic of definable sets and of definable families) and Chapter 8, (2.11) (classification up to definable bijection), for the o-minimal `T_exp`-model `K` (decision U2); these properties determine the invariant on the definable sets, by cell decomposition | Theorem 4.2 and everything after it |
| `VdDFamily` | van den Dries, *Tame topology*, Chapter 4, (1.5) and (2.10): for a definable family in `K`, the sets of parameters whose fiber has a given dimension, or a given Euler characteristic, are definable, and the fibers have finitely many Euler characteristics (author's standing decision of 28 November 2026 on results of van den Dries) | `Hyp4K.exists_levels`, `Hyp4K.toDE2_fubini` (the assembly step of Lemma 4.21); an argument of Lemma 4.21 (`Hyp4X.lemma_4_21`, `lemma_4_21_base`, `lemma_4_21_index`), Corollary 4.22 (`Hyp4X.cor_4_22`), the independence of the order and the uniqueness of the class (`Hyp4X.contrVal_perm`, `Hyp4X.contrVal_unique`), Lemma 4.24 (`Hyp4X.lemma_4_24`), the invariance steps of Proposition 4.25 (`Hyp4X.contrVal_eq_of_relUnary`, `contrVal_eq_of_chain`, `contrVal_eq_of_bij`), and `Hyp4X.bijInv_of_yin`, hence every result named `…_yin` or `…Yin` |
| `TConvexQE`, `ResidualStep`, `ValuationalStep` | Section 2: the cited hypotheses of Theorem 2.13 | elementarity of `S`, Remark 2.14 |
| `MarkerSteinhornTame`, `TheoremA`, `Prop58b`, `Lemma328`, `CellCover` | Section 2: the cited hypotheses of Remark 2.14 | `edef_toK` (Theorem 4.2) |
| `YinCor56` | Section 3: Yin I, Corollary 5.6 | Proposition 4.6 (through Corollary 3.5), Lemma 4.19 (through Lemma 3.9), the existence of standard contractions (Corollary 3.5 in the fibers, `Hyp4X.exists_contrVal`); it is bundled in `Hyp4`, so every result under `Hyp4` or `Hyp4X` takes it |
| `YinLemma324` | Section 3: Yin I, Lemma 3.24 | Lemma 4.19 (through Lemma 3.9); an explicit argument of `Hyp4.lemma_4_19` |
| `TermContinuity` | Section 2: the monotonicity theorem (van den Dries, *Tame topology*), as in Section 3 | `Hyp4X` (Theorem 3.8 in the fibers, for the existence of standard contractions) |
| `VFDimRankBound` | Section 2: the rank characterization of `dim_VF` (Yin I, discussion after Definition 2.25, as cited in the proof of Lemma 2.20), as in Section 2 | through `DimHyp` (`Hyp4X.dimHyp`): the index `k + l` of Lemma 4.21 (`Hyp4X.projDim_flag_one`, `Hyp4X.contrEnd_deg_le`, `Hyp4X.lemma_4_21_index`), Proposition 4.6 for `VF_n` (`Hyp4.prop_4_6_graded`), Theorem 4.26 for `VF_n` (`Hyp4X.integral_inDim`), `VF_0` (`Hyp4.vf0_equiv_kObj`, `liftOne_zero_inDim`), Lemma 4.19 for all of `VF_1` (`Hyp4X.lemma_4_19_vf1`, `Hyp4X.lemma_4_19_vf1_yin`) |
| `YinLemma524` | Yin I, Lemma 5.24 (a definable bijection is, on the pieces of a definable finite partition, a composition of relatively unary bijections), in the `T_convex`-reduct over parameters `P` with `Γ(P)` nontrivial, with the `RV`-coordinates read as `KΔ`-coordinates; the output is required to be definable in `L_TK` over `P` only (decision U5) | Lemma 4.17 (`Hyp4X.lemma417Input_of_yin`), Lemma 4.19 for all of `VF_1` (`Hyp4X.lemma_4_19_vf1_yin`), Proposition 4.25, Theorem 4.26 (through `Hyp4X.bijInv_of_yin`) |
| `YinLemma526` | Yin I, Lemma 5.26 (after appending definable `RV`-coordinates, a set in `VF^2 × RV^m` has standard contractions in the two orders with the same class), in the same reading; the equality of classes is taken in `𝒪 ⌞ 𝒪` (Remark 4.12), and the steps are required to be definable in `L_TK` over `P` only (decision U5) | Lemma 4.23, Lemma 4.24, the independence of the order, Lemma 4.19 for all of `VF_1` (`Hyp4X.lemma_4_19_vf1_yin`), Proposition 4.25, Theorem 4.26 |

**The cited results of Yin I.** `YinCor56`, `YinLemma524` and `YinLemma526` restate Yin I,
Corollary 5.6 and Lemmas 5.24 and 5.26 in this project's notions: the reduct of a model of `TKVF`
over a set of parameters `P` with `Γ(P)` nontrivial, with the `RV`-coordinates of Yin I read as
`KΔ`-coordinates through `lg` (Section 3's decision S1; decision U5). They are restrictions of
the sources, since the `KΔ`-tails of sets definable in the reduct take finitely many values. That
the translation is faithful is argued, not formalized. Generalized Euler formalizes Yin I in its
own two-sorted setting, and the bridge from a model of `TKVF` to that setting is not built (see
`YinCited` and Section 3).

They are bundled with the base `S` (closed under `L_TK`) in `Hyp4K`; `Hyp4` adds those of
Corollary 3.5 (`YinCor56`, `Γ(S)` nontrivial, `κ`-saturation with `#S < κ`); `Hyp4X` adds
`YinLemma324`, `TermContinuity` and `#(function symbols of L_TK) < κ`, for the changes of base.
`VdDFamily`, `YinLemma524` and `YinLemma526` are separate arguments of the results that use them.
The results about `VF_n` and the index of Lemma 4.21 take Section 2's `DimHyp`; under `Hyp4X` it
adds only `VFDimRankBound` (`Hyp4X.dimHyp`).

As planned in decision U5 and chosen by the author on 29 November 2026, Yin I, Lemmas 5.24 and 5.26
are the cited inputs, and Lemmas 4.17 and 4.23 are derived from them by `K`-partitions. The fibers
of a `K`-partition are definable in the `T_convex`-reduct with no new hypothesis: Section 2's
`Hypogenous` already requires the language of `T` to be functional, with the order as its only
relation symbol, so the `L_TΓ`-formula of a `K`-partition compares values of terms only by `=` and
the order (`KPartReduct`). The statements `Lemma423Input` and `Lemma417Input` are
derived (`Hyp4X.lemma423Input_of_yin`, `Hyp4X.lemma417Input_of_yin`).

## Notes on the statements

- **The paragraph after Definition 4.1.** `Def^C_K` is read inside `𝕌` (decision U1), and its
  agreement with the `K(S)`-definable sets of the field `K` is proved in both directions: an
  `S`-definable subset of `K^m` is definable in `K` over `K(S)` (`Hyp4K.edef_over`: Remark 2.14
  gives parameters from `K`, moved into `S` by elementarity), and a subset of `K^m` definable in
  `K` over `K(S)` is `S`-definable (`tkDef_ofK_kS`: its formula relativized to `K`); together,
  `Hyp4K.tkDef_iff_edef_over` for subsets of `K^m`. The isomorphism relations agree: two objects of
  `Def^C_K` are `S`-definably bijective if and only if their traces on `K` are bijective by a
  bijection with graph definable in `K` over `K(S)` (`Hyp4K.iso_iff_edef_over`: an `S`-definable
  bijection is read in `K`, and such a bijection of the traces, extended by `0` off `K`, is
  `S`-definable). This is what the Grothendieck semirings need; a one-to-one correspondence of the
  bijections themselves is not stated. Not
  formalized: that `𝒪` is also the Grothendieck semiring of the definable sets in any other
  o-minimal field. That is Theorem 4.2 for an arbitrary o-minimal field (van den Dries,
  Chapter 8, (2.11)) together with the computation of the semiring; the cited `VdDEuler` is stated
  for `K` only, and nothing in the section uses another o-minimal field. `𝒪` is the abstract
  semiring `DimEuler`, and `GK.equiv` identifies it with `gsk Def^C_K`.
- **The observation after Lemma 4.10** holds for every `n` (`Hyp4K.not_isp_of_topFull'`): for
  `n > 0` by the top degree (`not_isp_of_topFull`), for `n = 0` because `isp` is isomorphism in
  degree `0` and a nonempty set is not in bijection with the empty set (`not_isp_of_topFull_zero`).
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
  `C_1, …, C_N` in increasing degree (`cbstar_of_coeffs`). `Hyp4K.lemma_4_14` takes the
  definability of `T(𝕃U)` as an argument; `Hyp4K.lemma_4_14'` derives it from the validity of `T`
  over `S` (a valid chain is `S`-definable, `Valid.tkFunV_chainFun`).
- **Lemma 4.19** is proved with the invariant `τ` instead of an isomorphism `U_T ≅ V_R`: Lemma 3.9
  gives special bijections whose images correspond fiber by fiber, with the same degenerate fibers;
  with one `VF`-coordinate the degree of a polydisc is `0` or `1`, and `0` exactly on points, so the
  graded classes agree (`gcls_eq_of_span`), and Lemma 4.14 (for `RV`-pullbacks) compares with any
  other special bijections. **Lemma 4.19 for all of `VF_1`** (`Hyp4X.lemma_4_19_vf1`) is stated
  for definably bijective `A`, `B` in the same `VF^{n₀+1}` and for standard contractions in the
  default order (`ContrEnd`, from the last coordinate to the first); the paper allows `A ⊆ VF^n`,
  `B ⊆ VF^{n'}` and any standard contractions. It is proved from `Hyp4X.BijInv` and the index bound
  of Lemma 4.21, not from Lemma 3.9.
- **Lemma 4.13** is proved on classes: two steps from one class are completed to a common class by
  one step each, in the same degrees (steps in different degrees commute; in the same degree the
  complements are chosen by dimension and Euler characteristic), then the exact-length grid, and
  each step is realized by a blowup of objects.
- **Example 4.16 is stated for `RV`-pullbacks** (author's decision of 29 November 2026 for the
  formalization). The paper stated it for every definable `A`, and in that generality it fails, in
  the paper's own definitions as well as in this representation. On 30 November 2026 the author
  corrected the paper: the example is now stated for special bijections of length `1` on
  `RV`-pullbacks, and the paper gives the following counterexample for other sets.
  Counterexample: `N = 2`, `k = 1`, `t ≠ 0`, and `A = {(x, x) : rv(x) = t}`, the diagonal of
  `rv⁻¹(t)²`. No coordinate of `A` is frozen, so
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
  (`isp_iff`). Lemma 4.10 gives the converse direction in positive top degree. The congruence
  properties follow: `isp[n]` is compatible with the disjoint union of `Λ[≤ n]`, and `isp[*]`,
  defined on objects of `Λ[*]` after padding to a common degree, is a semiring congruence on
  `gsk Λ[*]` (`Hyp4K.ispLam`).
- **`gsk Λ[*]`** is the type `GLam` of isomorphism classes of objects of `Λ[*]` (an object of some
  `Λ[≤ n]`; padding with empty parts gives the same object), with the graded disjoint union and
  the graded product. Its semiring structure is pulled back along the class map to `𝒪[X]`, which
  is injective and preserves these operations (`Hyp4K.gcls_gsum`, `Hyp4K.gcls_gprod`); multiples,
  powers and the natural numbers are the iterated sums and products. So `GLam.equiv` is a
  semiring isomorphism for the geometric operations.
- **Standard contractions** (Definition 4.18) are represented by their classes.
  `ContrVal S Vd n m Fl A c` says that `A ⊆ VF^n × KΔ^m` (the `KΔ`-coordinates graded by the flags
  `Fl`) has a standard contraction, contracting the `VF`-coordinates from the last to the first with
  steps definable over `S`, whose object has the class `c` in `𝒪 ⌞ 𝒪` (equality there is `isp`,
  Remark 4.12). A step acts on the fibers over the other `VF`-coordinates: an injection
  `y ↦ (g(y), y_1, …, y_m, h(y))` with `h(y)` in `KΔ` and image an `RV`-pullback, followed by `lg`
  and the flag of the contracted coordinate (`1` where it is not frozen). This class of steps is
  wider than the paper's relatively special bijections; every standard contraction of the paper is
  one, and all results hold for the wider class. The author accepted the wider class for the
  formalization on 30 November 2026, with the paper unchanged. A contraction in another order `σ`
  is a contraction of `permV σ A`, the set with its `VF`-coordinates permuted.
- **The paragraph before Definition 4.18** was corrected in the paper with the author's approval
  on 30 November 2026, following the formalization. Each contraction step gives a point of the
  contracted set the degree `1` if the contracted coordinate is not frozen in its polydisc and `0`
  otherwise, added to the degree it already carries; the next step acts on the contracted set; and
  the object of a standard contraction is read from these degrees. The lift of the steps to the
  uncontracted sets, with the claims that its inverse is `rv`-contractible, that the image of the
  set under it is an `RV`-pullback, and that the set after a step is recovered from the contracted
  set, was dropped. Without the degrees the last two claims fail: `rv⁻¹(t)` and `{sn(t)}` have the
  same `lg`-image, and when a contracted coordinate is frozen at `sn(t)` over some points and not
  over others with the same `lg`-data, the image of the lift need not be an `RV`-pullback. The
  formalization's representation (`contr`, `flag0`, `newFl`, `ContrVal`, the class `τG`; decision
  U8) is now that of the paper, so the earlier deviations from this paragraph are resolved.
- **Relatively unary bijections** are used in the form of Definition 4.15 with `A' = A` and
  `i = j` (the simplification the paper allows), for sets in `VF^n × KΔ^m` (`RelUnaryV`). It is
  `RelUnary` with `A' = A`, `B' = B` and `j = i`, read in `M^(k+1+m)`, together with the
  definability of `B` (`relUnaryV_iff_relUnary`).
- **Lemma 4.23** is proved in the form that the proof of Lemma 4.24 uses in the fibers: for a
  definable `A ⊆ VF^2 × KΔ^m` with graded `KΔ`-coordinates, the two orders give the same class
  (`Hyp4X.swap2_of_yin`). The class is taken in `𝒪 ⌞ 𝒪`, so the equality holds modulo `isp`.
  The paper claimed the same class in `gsk Λ[≤ 2]`, which is not proved here (the cited input
  gives Yin I's equality only in `𝒪 ⌞ 𝒪`); Lemma 4.24 needs only the equality modulo `isp`. On
  30 November 2026 the author corrected the paper: Lemma 4.23 holds modulo `isp`, for sets with
  graded `KΔ`-coordinates (the injection preserving the degrees), with the proof below. The
  `K`-partition `p` is extended by the `KΔ`-coordinates of the point, so that the flags are constant
  in each fiber; appending `p(x)` does not change the class; Yin I, Lemma 5.26 applies in each
  fiber; and the classes are glued over the values of `p` (`glue_slices`: the values are copied in
  front as `VF`-coordinates and Lemma 4.21 compares the fibers). The paper glued the data of Yin I
  by compactness; gluing the classes avoids it, and the corrected paper does the same.
- **Corollary 4.22 and Lemma 4.24** are proved for sets `A ⊆ VF^n × KΔ^m` with graded
  `KΔ`-coordinates, Corollary 4.22 for a bijection that is relatively unary in the
  `(i, i)`-coordinate and preserves the degrees (`hdeg`; without it the identity of a set with two
  gradings would be a counterexample). The paper stated them for subsets of `VF^n`, the case
  `m = 0`, which no argument needs on its own: the chain step of Proposition 4.25 works with sets
  in `VF^k × KΔ^m`, and the independence of the order and the proof of Lemma 4.24 with sets that
  have graded `KΔ`-coordinates. On 30 November 2026 the author corrected the paper: both are stated
  for sets with graded `KΔ`-coordinates, and the proof of Lemma 4.24 is that of the formalization
  (Lemma 4.23 and Corollary 4.22 in the fibers over the other coordinates, then Lemma 4.21).
- **Not formalized** (not used by any result):
  1. the observation after Lemma 4.17 (a bijection that is piecewise a composition of
     relatively unary bijections is such a composition): it is not stated separately. Each
     piece carries an identity tag, so the steps on different pieces do not interfere; this
     is how the pieces are used in `contrVal_eq_of_pieces` (a tag in `K`, and the additivity
     of `TagAdd`), see the note on Lemma 4.17. The author accepted this for the formalization
     on 30 November 2026, with the paper unchanged;
  2. the converse remark of Example 4.16 (some relatively special bijection is not a special
     bijection of length `1`): an existence claim, which needs a particular bijection to be built
     in a model; the counterexample above concerns the other direction;
  3. in the paragraph after Definition 4.1, that `𝒪` is also the Grothendieck semiring of the
     definable sets in any other o-minimal field (see the note on that paragraph).
- **Lemma 4.17** is stated for `k ≥ 1` (`A ⊆ VF^{n₀+1} × KΔ^m`), the compositions being chains of
  relatively unary bijections in the form `RelUnaryV` (`RUChainV`). For `k = 0` there is no
  `VF`-coordinate for a relatively unary bijection to act on and the only composition is the
  identity, so the statement is read with `k ≥ 1`. It is proved (`Hyp4X.lemma417Input_of_yin`)
  following the paper: a `K`-partition of the graph; Yin I, Lemma 5.24 in each fiber, over the value
  `d` of the partition; compactness. For compactness, the pieces and chains in a fiber are recorded
  as definable families over the parameter `d` (`Cert`, `FChain`); the parameters at which such a
  certificate is valid form a definable set (`Cert.tkDef_valid`), so finitely many certificates
  cover the values of the partition. On each piece the chain is glued over `d` with `d` carried as a
  tag: `x ↦ (x, d)`, then the chain of the certificate on the tagged points (`FChain.glue_chain`),
  then `(y, d) ↦ y`. The parameters of the `K`-partition are then removed by elementarity: the data
  is a certificate valid at those parameters, and the parameters at which it is valid form a
  definable set over the base, which has a point in the base. The remark after Lemma 4.17 (a
  bijection that is piecewise a composition of relatively unary bijections is such a composition) is
  not used: in `contrVal_eq_of_pieces` the pieces are separated by a tag in `K`, and the class of a
  standard contraction is additive along a `KΔ`-coordinate (`TagAdd`).
- **Proposition 4.25** needs Lemma 4.17 only through `Hyp4X.BijInv` (definably bijective sets have
  standard contractions with the same class). This follows from Lemmas 4.17 and 4.23
  (`Hyp4X.bijInv_of_lemmas_yin`, the paper's route), and also directly from Yin I, Lemma 5.24 by
  gluing the classes over the values of the partition (`Hyp4X.bijInv_of_yin`).
- **Proposition 4.25** is proved through the stronger statement `Hyp4X.BijInv`, applied to `𝕃U`
  and `𝕃V` padded with zeros to a common arity, all coordinates read as `VF`-coordinates.
- **Theorem 4.26** is stated with `gsk Λ[*] / isp` identified with `𝒪 ⌞ 𝒪` (Remark 4.12,
  `Hyp4K.ispLamQuotEquiv`), and also onto the quotient `gsk Λ[*] / isp` itself
  (`Hyp4X.integralRingIsp`). For `VF_n` it uses Proposition 4.6 for `VF_n` (`Hyp4.prop_4_6_graded`,
  with Section 2's dimension theory under `DimHyp`), and not the index of Lemma 4.21.

## Remarks

- **The index `k + l` of Lemma 4.21** uses Section 2's dimension theory under its bundle `DimHyp`
  (`ω`-saturation and the cited hypotheses of Remark 2.21 (a); no new cited hypothesis): generic
  points (`exists_indep`), the rank bound (`indep_le_projectionDimension`) and definable closure
  (`mem_dclKΔ_of_unique`). The dimension of `A` is that of its `VF`-projection, as projection
  dimension; `Hyp4X.lemma_4_21_index'` states it with `dimDef`, which agrees under `DimHyp`.
  Theorem 4.26 for `VF_n` uses Proposition 4.6 for `VF_n` instead of the index.
- **Fubini over definable families in `K`** is proved (`KFubini`) from the cited `VdDFamily` and
  `VdDEuler.fiber`; it is the assembly step of Lemma 4.21.
