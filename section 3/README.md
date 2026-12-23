# Section 3 · Special bijections

Lean 4 formalization of Section 3 of the paper. Every item of the section is formalized, except
those listed under "Not formalized" below. Run the following from this directory.

```sh
lake build
```

The package uses the Lean and Mathlib revisions of the sibling projects and requires Section 2 by
path. Import `PseudoExpSection3` for the public declarations.

[TARGETS.md](TARGETS.md) lists every item of the section with its intended statement and
prerequisites. [REUSE.md](REUSE.md) holds the reuse survey and the decisions S1–S6 that the author
approved on 28 November 2026.

## Status

A result counts as proved when it compiles without `sorry`, its full type has been inspected, and
`#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`. All results below are
proved in this sense, under the cited hypotheses listed further down.

| Item | Lean | Module |
| --- | --- | --- |
| Definition 3.2: components, special bijections (chains), validity over the base `S` | `SComp`, `compFun`, `chainFun`, `GeoComp`, `GeoValid`, `IsComp`, `Valid`, `AppendForm` | `Special`, `Cited` |
| The paragraph before Convention 3.1: `RV`-polydiscs, `RV`-pullbacks, the `RV`-hull (the intersection of the `RV`-pullbacks containing the set, itself an `RV`-pullback; the hull of an `RV`-pullback, and of a set in `KΔ`, is itself) | `rvPolydisc`, `IsRVPullback`, `rvHull`, `rvHull_eq_sInter`, `isRVPullback_rvHull`, `rvHull_eq_self_iff`, `rvHull_of_subset_KΔ` | `Geometry` |
| The same paragraph: an `rv`-fiber contains more than one `RV`-polydisc | `rvPolydisc_ne_of_mem_diff` (any arity), `rvPolydisc_empty_ne_univ` | `Geometry` |
| Convention 3.1 (regularization) | built into `compFun`: a component writes `lg` of the moved coordinate into its slot (see Representation) | `Special` |
| Remark 3.3, first sentence: the image of an `RV`-pullback is an `RV`-pullback | `GeoValid.isRVPullback_image` | `Special` |
| Remark 3.3 (2), corrected (the form the paper now states): the extensions `R_i` (on each polydisc with the `lg`-data of a locus polydisc `𝔮` of `T_i`, a focus on `𝔮` after resetting the coordinates frozen in `𝔮`; the identity elsewhere) restrict to the `T_i` and compose to a special bijection on `RVH(A)`, valid over `S`, agreeing with `T` on `A`, with `R(RVH(A)) ⊇ RVH(A♯)` | `remark_3_3_two`, `remark_3_3_two_appendForm`, `HullExt`, `CompAgree` | `Remark33Hull` |
| Remark 3.3 (2) as it stood before the correction (extension by the identity outside `RVH(dom T_i)`): **fails**, counterexample | `remark_3_3_two_counterexample` | `Remark33Hull` |
| Remark 3.3 (3): `KΔ(𝔮) ⊆ KΔ(𝔭)` along a special bijection | `KΔof_mono_chainFun` | `Remark33` |
| Remark 3.3 (4), for `A` an `RV`-pullback (`R = T`): the graph of `R` between a polydisc of `A` and the polydisc `𝔭` of its image is `L_TRV`-definable over `S ∪ KΔ(𝔭)`; `R⁻¹(B)` lies in one polydisc; `R⁻¹(B)` is `L_TRV`-definable over `S ∪ KΔ(𝔭)` | `Valid.cDefOn_stepGraph`, `GeoValid.preimage_subset_hullPolydisc`, `Valid.cDefOn_preimage` | `Remark33`, `Remark33Inv` |
| Remark 3.3 (4), first two claims, for any definable `A`, with `R` the special bijection on `RVH(A)` of the corrected item (2): for every polydisc `𝔭` of `RVH(A♯)` and every `B ⊆ 𝔭` that is `L_TRV`-definable over `S ∪ KΔ(𝔭)`, `R⁻¹(B)` lies in one polydisc of `RVH(A)` and is `L_TRV`-definable over `S ∪ KΔ(𝔭)` | `remark_3_3_four` | `Remark33Hull` |
| Notation 2.16 (a), relative to the base `S` | `relNotation_2_16_a` | `RelNotation` |
| Notation 2.16 (a) with the definable closure (via Corollary 2.15) | `mem_KΔof_of_tkDef` | `Dcl` |
| Lemma 3.4 | `lemma_3_4`, `lemma_3_4_polydisc` | `Lemma34` |
| Corollary 3.5 | `cor_3_5` | `Cor35Restrict`, `Cor35Mod`, `Cor35Lit` |
| Corollary 3.5, ambient form (the construction in its proof) | `cor_3_5_ambient`, `cor_3_5_univ` | `Cor35` |
| The paragraph after Corollary 3.5: if `dim(A) = 0` then `A♯` is a set in `KΔ` | `cor_3_5_dim_zero` | `Cor35Dim` |
| The same paragraph: a nonempty `A` is definably bijective to a set in `K`, or equivalently in `KΔ`, if and only if `dim(A) = 0` (Remark 2.21 (c) of Section 2) | `dimDef_eq_zero_iff_K`, `dimDef_eq_zero_iff_KΔ` | `Cor35DimIff` |
| Lemma 3.6 | `SignedValuedData.lemma_3_6` | `Lemma36` |
| The paragraph after Lemma 3.6: for `C ⊆ B` with finite traces on the `rv`-fibers, `B ∖ C` is an `RV`-pullback iff every point of `C` is by itself the trace of `B` on its fiber; then `C` is an `RV`-pullback and a set in `KΔ`; being a set in `KΔ` is not enough | `isRVPullback_diff_of_singleton`, `isRVPullback_of_lgFiber_singleton`, `isRVPullback_diff_iff`, `not_isRVPullback_diff_point` | `Lemma36Remark` |
| The same paragraph, last sentence (different `RV`-polydiscs are disjoint), read as in the notes: `RV`-polydiscs with the same frozen coordinates, and the polydiscs of one set, are equal or disjoint | `rvPolydisc_eq_or_disjoint`, `hullPolydisc_eq_or_disjoint` | `Lemma36Remark` |
| Lemma 3.7 | `lemma_3_7` | `Lemma37` |
| Theorem 3.8 | `theorem_3_8`, `Hyp38.theorem_3_8` | `Thm38Hyp`, `Thm38Glue`, `Thm38Fiber`, `Thm38Fam`, `Thm38Param`, `Thm38Sch`, `Thm38Comp`, `Thm38Blocks`, `Thm38Data`, `Thm38T1`, `Thm38GlueV`, `Thm38Lift`, `Thm38Split`, `Thm38GlueC`, `Thm38` |
| Theorem 3.8 for `n = 1` (the base case of its proof) | `theorem_3_8_base`, `Hyp34.base_list` | `Thm38Slice`, `Thm38One`, `Thm38Base`, `Thm38Data` |
| Lemma 3.9 | `lemma_3_9`, `Hyp34.lemma39` | `Disc`, `Mirror`, `Dtdp`, `Lemma39Prep`, `Lemma39Dtdp`, `Lemma39` |
| Decision S2 (reuse): `rv`-contractibility is generalized Euler's `Contractible` on the subtype | `rvContr_iff_contractible` | `Reuse` |

Not formalized, with the reason in the notes below:

- The complexity `μ`, `ζ`-terms and top `ζ`-terms (paragraph before Lemma 3.4) are not defined: the
  proofs of Lemma 3.4 and Corollary 3.5 induct on terms instead (`zetas`, `ltPart` in the proof of
  Theorem 3.8 play the role of the `ζ`-terms of a term).
- The last claim of Remark 3.3 (4), that `R ↾ R⁻¹(B)` is a `KΔ(𝔭)`-`L_TRV`-definable special
  bijection. The author decided on 30 November 2026 that the claim means an `L_TRV`-definable
  special bijection, that is, one in the sense of [Yin I, Definition 5.2], and that it stays
  unformalized because no proof of Sections 3 or 4 uses it (see the notes).

## Representation

- Points of `VF^N` are `Fin N → M`. `RV`-fibers are `lg`-fibers (`rv x = rv y ↔ lg x = lg y`).
  An `RV`-polydisc is `rvPolydisc w F`: the points with `lg`-data `w`, with the coordinates in `F`
  frozen at `w`.
- A component (`SComp`) moves one coordinate by its focus on its locus and writes `lg` of the moved
  coordinate into a slot coordinate that was `0` (Convention 3.1, decision S3). A special bijection
  of length `ℓ` on `A ⊆ VF^N` is a list `cs` of components valid on `padTo ℓ A` (`A` followed by
  `ℓ` zero slots); in append form (`AppendForm`), component `k` writes into the coordinate
  `N + k`.
- `L_TRV`-definable over `B` means definable in the `T_convex`-reduct `(VF, 𝒪)` over `S ∪ B`
  (`CDefOn`); definable means `L_TK`-definable over `S` (`TKDef`). `KΔ(𝔭)` for a polydisc with
  `lg`-data `w` is `KΔof S w`, Section 2's `KΔrel (S ∪ range w)`.
- The base `S` is a set closed under the symbols of `L_TK` (`TKClosed`).
- A component never moves a coordinate that is frozen in the polydisc it acts on
  (`GeoComp.not_frozen`). The source is the revised Definition 3.2, which counts the coordinates of
  a polydisc that are frozen at a point `sn(t_i)` among its `KΔ`-coordinates, with the author's
  clarification that a component never targets them. The fact about Remark 3.3 (4) recorded below
  and the repair of the proof of Corollary 3.5 depend on this reading. The counterexample to
  Remark 3.3 (2) does not: of the conditions on a component it uses only `locus_sat`, `focus_dep`,
  `focus_mem`, `slot_zero` and `slot_ne` (it uses frozen coordinates only through the `RV`-hull).
- Definition 3.2 imposes its conditions for each `RV`-polydisc `𝔭 ⊆ RVH(A)`. They are imposed on
  the polydiscs *of* `RVH(A)`, that is, on its traces on the `rv`-fibers (`hullPolydisc A z` for
  `z ∈ RVH(A)`, in `GeoComp` and `IsComp`), not on every `RV`-polydisc contained in `RVH(A)`. Read
  literally, with frozen coordinates, the definition would leave almost no components. Let `x ∈ A`
  have its targeted coordinate `x_i` in `KΔ`, and let `F` be the frozen coordinates of the trace of
  `RVH(A)` through `x`. Then `x` lies in the polydisc `rvPolydisc (lgv x) (F ∪ {i}) ⊆ RVH(A)`, in
  which the coordinate `i` is frozen, so `T` would have to keep `x_i`; but a centripetal
  transformation on the trace through `x` moves the coordinate `i` of every point. So no component
  could act on a trace of `RVH(A)` that contains such a point. Every nonzero `rv`-fiber contains a
  point of `KΔ`, so no special bijection on `VF^n` would move any coordinate, and the proof of
  Corollary 3.5, which builds a special bijection on `VF^n`, would break down. Corollary 3.5 itself
  would fail, for instance for `A = rv⁻¹(1) ∖ {1 + d}` with `d ∈ KΔ` definable and
  `0 < |vv d| < 1`: `A` contains the point `1` of `KΔ`, so no component could move it, and `A` is
  not an `RV`-pullback. Definition 3.2 was corrected in the paper with the author's approval on 30
  November 2026: it now quantifies over the polydiscs of `RVH(A)`, the traces of `RVH(A)` on the
  `rv`-fibers.

## Cited hypotheses

| Hypothesis | Source | Used in |
| --- | --- | --- |
| `YinCor56` | Yin, *T-convex valued fields* I, Corollary 5.6, in the `T_convex`-reduct over a set of parameters with nontrivial `Γ` (decision S1) | Lemma 3.4, Corollary 3.5, Lemma 3.7, Theorem 3.8, Lemma 3.9 (through `Hyp34`, for Lemma 3.4) |
| `TConvexQE`, `ResidualStep`, `ValuationalStep` | Section 2: the cited hypotheses of Theorem 2.13: van den Dries–Lewenberg 1995, Theorem 3.10 (quantifier elimination for `T_convex`), and the one-generator extensions of its proof (§3, with van den Dries 1997, §5); see the table "Cited hypotheses" of Section 2's README | quantifier elimination, Corollary 2.15 and Notation 2.16 (a), in Lemma 3.4, Corollary 3.5, Lemma 3.7, Theorem 3.8 and Lemma 3.9 (through `Hyp34`), and in the paragraph after Corollary 3.5 (`cor_3_5_dim_zero`; through `DimHyp` for its second clause) |
| `YinLemma324` | Yin, *T-convex valued fields* I, Lemma 3.24 (disc-to-disc property on the pieces of a finite partition, Definition 3.23), for a bijection between subsets of `VF`, in the `T_convex`-reduct over a set of parameters with nontrivial `Γ` | Lemma 3.9 |
| `TermContinuity` | Section 2: the monotonicity theorem (van den Dries 1998, *Tame topology and o-minimal structures*, Chapter 3, (1.2)), through statement (*) of the proof of Lemma 2.20 (`maxIdealNotInDcl_of_isSat`, `hasNewPointExtension`); see Section 2's table | Theorem 3.8 (base case: `T(ran λ)` has dimension `0`; the inductive step uses the base case); the paragraph after Corollary 3.5 (both clauses; through `DimHyp` for the second) |
| `VFDimRankBound` | Section 2: the rank characterization of `dim_VF` (Yin I, discussion after Definition 2.25; Macpherson–Marker–Steinhorn 2000, Theorem 4.12, with van den Dries–Lewenberg 1995, Corollary 3.14), a cited hypothesis of Lemma 2.20 and Remark 2.21; see Section 2's table | the paragraph after Corollary 3.5 (both clauses; through `DimHyp` for the second) |

Standing hypotheses of Lemmas 3.4, 3.7, 3.9, Corollary 3.5 and Theorem 3.8, stated in each theorem:
the base `S` is closed under `L_TK` and `Γ(S)` is nontrivial (some `s ∈ S` with `|vv s| ≠ 1`), and
the model is `κ`-saturated (`SaturatedExtension.IsSat`) with `#S < κ`. Theorem 3.8 asks moreover
that the number of function symbols of `L_TK` be `< κ` (`Hyp38`; implied by decision S6,
`κ > |S| + |L| + ℵ₀`; the regularity of `κ` is not used), so that the bases `𝕊⟨a⟩ = tkClosure (S ∪ {a})` of its inductive step have cardinality `< κ`.

## Notes on the statements

- **Lemma 3.6** is proved for a disc followed by any constant `KΔ`-coordinates (`padSet k w`); the
  paper's statement is `k = 0`. The base case of Theorem 3.8 applies it to slices `𝔭 × {c}`.
- **Theorem 3.8, base case.** As in the revised proof: one special bijection `T'` on `𝔭 × KΔ^m`
  (Lemma 3.7, with the parameters as frozen coordinates) gives the `T_c` as its slices; `ran λ` is
  the union of their focus points (`focusSet`), definable over `S`; Corollary 3.5 (ambient form)
  separates it; Lemma 3.6 concludes. Where the paper says that `T(ran λ)` has dimension `0`, the
  formal proof shows that each point of `T(ran λ)` is alone in its `rv`-fiber: otherwise an open disc
  would lie in `ran λ ⊆ dcl_T(K ∪ Δ ∪ s₀)` for a finite `s₀ ⊆ S`, against statement (*) of
  Section 2. This brings in Section 2's cited `TermContinuity`, from which Section 2 derives (*).
  The paper's proof was corrected with the author's approval on 30 November 2026: it now justifies
  the dimension `0` by this argument through (*), whose proof in the paper is its own, so no new
  hypothesis enters the paper.

- **Theorem 3.8, inductive step.** The formal proof follows the revised proof, organized as
  follows. `Thm38Prop n` is the statement for `R` the identity and an `S`-definable `RV`-polydisc
  with at most `n` coordinates not frozen, over every base satisfying `Hyp38`; it is proved by
  induction on `n` (`thm38Prop`). In the step, a coordinate `i` that is not frozen is chosen (the
  manuscript takes the first one). For each `a` in the `rv`-disc `𝔡` of the coordinate `i`, the
  inductive hypothesis over `𝕊⟨a⟩` gives `R_a` on the polydisc `𝔭'` of the other coordinates
  (`fiber_chain`). `R_a` is described by a *scheme* (`Sch`): families of loci and foci definable over
  `S` in the parameter `a`, and, per component, finitely many *options*, `L_TRV`-formulas whose
  parameters are `L_TK`-terms in `S`, `a` and the `lg`-data (they play the role of `E(a, d)` and
  `χ_k`). Compactness gives finitely many schemes, combined by cases into one that works at every
  `a ∈ 𝔡` (`exists_sch_global`). Its data (indicators of the polydiscs, frozen coordinates and loci
  of its stages, of where each option works, the values of the `ζ`-subterms of the parameters of the
  options, and the contraction `G(a, d, c)`) are definable functions of `a` and of parameters in
  `KΔ`. The base case, for finitely many functions at once (`Hyp34.base_list`), gives `T_1` on `𝔡`
  after which all of them are constant on the preimages of polydiscs (`exists_T1`). `T_1` is lifted
  to `𝔭` (`lift_T1`) and the scheme is glued over `T_1(𝔡)` (`glue_sch_valid`). The glued foci are
  `L_TRV`-definable over `S` and `KΔ` of the product polydisc (`locDef_sch`): on that polydisc one
  option works throughout, the values of its `ζ`-subterms are constant there and hence lie in `KΔ` of
  the polydisc (`Hyp34.const_mem`), and `a = T_1⁻¹(u)` is `L_TRV`-definable there by Remark 3.3 (4).
  The base `𝕊⟨a⟩` is small because the saturation exceeds the number of function symbols of `L_TK`
  (`Hyp38`); the paper's proof was corrected with the author's approval on 30 November 2026 to say
  so (`|𝕊⟨a⟩| ≤ |𝕊| + |L_TK| + ℵ₀`).
- **Theorem 3.8 for a general `R`** follows from the case `R = id` (`thm38Prop`, on `𝔭`) and
  Lemma 3.4 for a vector of functions (`Hyp34.contractV`), applied on `A = R(𝔭)` to the composite of
  `R⁻¹` with the special bijections found on `𝔭`. As in the base case, `𝔭` is `S`-definable and
  `τ` takes its parameters from `S`. The paper was corrected with the author's approval on 30
  November 2026: Theorem 3.8 asks for a definable `RV`-polydisc `𝔭` (implicit before, as the domain
  of `R`), and its inductive step reduces to `R = id` in this way, by Lemma 3.7 applied to the
  coordinate functions of the special bijection found on `𝔭`.

- **Lemmas 3.4 and 3.7** are stated for an `S`-definable `RV`-pullback `X` in place of the
  `RV`-polydisc `𝔭`, since the proof of Corollary 3.5 applies Lemma 3.4 with `VF^n`. The form with
  an `RV`-polydisc is `lemma_3_4_polydisc`; it asks that `𝔭` be `S`-definable, as the domain of a
  special bijection is. The term `τ` takes its parameters from `S`. The paper was corrected with the
  author's approval on 30 November 2026: Lemma 3.4 is stated for a definable `RV`-pullback (Lemma
  3.7 follows it), and the proof of Lemma 3.7 cites the proof of Corollary 3.5 for the subsets
  `R(B_i)` of `A`.
- **Remark 3.3, last sentence and item (2).** The proofs of Section 3 use neither the last claim
  of the remark nor item (2) (a component is a map on all of `VF^N`, and the conditions of
  Definition 3.2 are read on the polydiscs of the `RV`-hull of its domain; see Representation).
  - *Item (4), first two claims.* The proofs use them for `A` an `RV`-pullback, where `RVH(A) = A`
    and `R = T` (`GeoValid.preimage_subset_hullPolydisc`, `Valid.cDefOn_preimage`). For a general
    definable `A` they are `remark_3_3_four`: `R` is the special bijection on `RVH(A)` given by the
    corrected item (2) (below), `RVH(A)` is an `RV`-pullback, a polydisc `𝔭` of `RVH(A♯)` lies in a
    polydisc of `R(RVH(A)) ⊇ RVH(A♯)`, and the case of an `RV`-pullback applies to `R`. The
    statement carries the hypotheses of `remark_3_3_two`.
  - *`R ↾ R⁻¹(B)` is a `KΔ(𝔭)`-`L_TRV`-definable special bijection.* The author decided on
    30 November 2026 that this means an `L_TRV`-definable special bijection, which by the paper's
    convention just before Definition 3.2 is a special bijection in the sense of [Yin I, Definition
    5.2], and that the claim stays unformalized, because nothing downstream uses it (no proof of
    Sections 3 or 4). What Lemma 3.4 and Theorem 3.8 use is that `R⁻¹(B)` lies in one
    polydisc and is `KΔ(𝔭)`-`L_TRV`-definable, and that the graph of `R` on that polydisc is too
    (`GeoValid.preimage_subset_hullPolydisc`, `Valid.cDefOn_preimage`,
    `Valid.cDefOn_stepGraph`). For special bijections in the sense of
    Definition 3.2 as formalized, the restriction can fail to be one, because frozen coordinates are
    never moved: `exists_restriction_to_point_not_geoValid` (in `VF²`, `A = {(a, 0) : lg a = 1}`,
    `T` moves the first coordinate by the focus `1`; the polydisc `{(0, 1)}` of `T(A)` has preimage
    `{(1, 0)}`, on which every special bijection of Definition 3.2 keeps the first coordinate `1`,
    `GeoValid.chainFun_point`). This is not a counterexample to the claim: in Yin I the `RV`-hull of
    `{1}` is `rv⁻¹(1)`, and the translation is a special bijection there.
  - *Item (2), with each `R_i` extended by the identity outside `RVH(dom T_i)`, fails*
    (`remark_3_3_two_counterexample`). This was the statement before item (2) was corrected in the
    paper with the author's approval on 30 November 2026. In `VF²` (with two slots), let
    `A = {w, b} × rv⁻¹(1)` with `w = 1`, `b = 1 + d`, `d ∈ KΔ`, `0 < |vv d| < 1`. `T_1` moves the
    first coordinate by the focus
    `w`; `T_2` moves the second coordinate by the focus `1` on the polydisc `{d} × rv⁻¹(1)` of
    `RVH(T_1(A)) = T_1(A)`. Any `R_1` valid on `RVH(A)` that agrees with `T_1` on `A` sends `RVH(A)`
    onto a set containing the polydisc `rv⁻¹(d) × rv⁻¹(1)`. There an `R_2` that agrees with `T_2` on
    `RVH(T_1(A))` and does not move its targeted coordinate outside it moves exactly the points with
    first coordinate `d`, so it is not a component valid on `R_1(RVH(A))`, even geometrically.
  - *Item (2), corrected* (`remark_3_3_two`). On each polydisc `𝔭` of `R_{i-1} ∘ ⋯ ∘ R_1(RVH(A))`
    with the `lg`-data of a polydisc `𝔮` of the locus of `T_i`, `R_i` is a focus of `T_i` on `𝔮` after
    resetting the coordinates frozen in `𝔮` to their values (which lie in `KΔ(𝔭) = KΔ(𝔮)`); it is the
    identity on the other polydiscs (`HullExt`). The local foci are chosen uniformly by compactness,
    with parameters given by recipes in the `lg`-data (`FocOpt`, `exists_focOpts`, as in the proof of
    Lemma 3.4). Then each `T_i` is the restriction of `R_i` (`CompAgree`), `R` is a special bijection
    on `RVH(A)` valid over `S`, it agrees with `T` on `A`, and `R(RVH(A)) ⊇ RVH(A♯)`. The statement
    assumes the base `S` closed under `L_TK` and `κ`-saturation with `#S < κ`, and slots that are
    pairwise distinct and `0` on `A`, as for a special bijection in append form
    (`remark_3_3_two_appendForm`). This is the form of item (2) that the paper now states (corrected
    with the author's approval on 30 November 2026); there the slot condition holds automatically,
    since regularization appends new coordinates, and the uniform choice is made by compactness in
    the saturated `𝕌`.
  - The two examples (`remark_3_3_two_counterexample`, `exists_restriction_to_point_not_geoValid`)
    take the base `S = VF` (`Set.univ`), over which every set is definable. Their content is
    geometric: the failing condition is one of `GeoComp`/`GeoValid`, which do not involve the base.
- **Corollary 3.5.** The proof in the manuscript built a special bijection `T` on `VF^n` such that
  each polydisc of `T(VF^n)` lies in `T(A)` or misses it, and then restricted `T` to `A`. The first
  part is `cor_3_5_ambient` (for any `S`-definable `RV`-pullback in place of `VF^n`; also
  `T(B ∩ X)` and `T(B ∖ X)` are `RV`-pullbacks), the form that Lemma 3.7 and Theorem 3.8 use. The
  restriction `T ↾ A` need not be a special bijection on `A` in the sense of Definition 3.2: a
  component of `T` may move a coordinate that is frozen in the trace of (the image of) `A`. The
  statement `cor_3_5` is proved with a repaired argument: `T` is built on the `RV`-hull of `A` and
  run on `A` with the polydiscs where this happens dropped from its loci (`modChain`); the points
  never dropped end in an `RV`-pullback, and the dropped ones have fewer non-frozen coordinates and
  are treated by induction on that number. The statement is the paper's. The paper's proof was
  corrected with the author's approval on 30 November 2026: it now builds `T` on a definable
  `RV`-pullback containing `A` (the form that Lemma 3.7 and Theorem 3.8 cite) and replaces the
  restriction by this argument, by induction on the largest number of coordinates that are not
  frozen in a polydisc of `RVH(A)`.
- **Lemma 3.9** is stated as revised: `A ⊆ VF × KΔ^m`, `B ⊆ VF × KΔ^{m'}`, `f` a bijection, all
  `S`-definable. The conclusion gives `T_A`, `T_B` (append form, valid over `S`), `A♯`, `B♯`
  `RV`-pullbacks, and the bijection `f♯_↓ : lg(A♯) → lg(B♯)` making the diagram commute; it also
  states the equivalence of `lg`-data behind it (`T_B ∘ f ∘ T_A⁻¹` and its inverse are
  `rv`-contractible), and the addendum of the revised proof that degenerate polydiscs (points) of
  `A♯` and `B♯` correspond. In the proof the
  manuscript takes a `K`-partition of `f` and applies [Yin I, Lemma 3.24] to each piece. The formal
  proof instead uses that `f` is, after Lemma 3.4, locally `L_TRV`-definable (on each polydisc `𝔮`
  over `S ∪ KΔ(𝔮)`): the cited lemma is applied on each polydisc, and the partitions are made
  uniform by compactness (finitely many partition schemes, with parameters given by recipes in the
  `lg`-data, as in the proof of Lemma 3.4). The disc-to-disc property is then used on each polydisc
  in the form needed by the construction of [Yin I, Lemma 5.10]: the image of a polydisc is an open
  disc, and `rv` of differences is preserved (`Dtdp.lg_sub_iff`). The focus of a mirrored component
  is definable over `S` and the `lg`-data of its polydisc, hence `L_T`-definable over `S` and `KΔ`
  of the polydisc (`cFun1_const_of_mem_tkClosure`), as the revised proof says.
- **The paragraph after Lemma 3.6.** The paper has `T(A_i)` of dimension `0`; the converse
  direction (`lgFiber_eq_singleton_of_isRVPullback_diff`) assumes that `C` has finite traces on the
  `rv`-fibers, which is what its argument uses. The direction used in the proofs needs no such
  hypothesis (`isRVPullback_diff_of_singleton`). That `T(A_i)` is then an `RV`-pullback and a set in
  `KΔ` is `isRVPullback_of_lgFiber_singleton`; the paper infers `KΔ` from `dim T(A_i) = 0`, the
  formal proof from the fact that a point which is a polydisc by itself lies in `KΔ`. The last
  sentence of the paragraph contrasts this with Yin I's two-sorted setting, where an `RV`-polydisc
  is `rv⁻¹(t) × {s}` and different ones are disjoint. Here a polydisc with more frozen coordinates
  can lie inside another (`rvPolydisc_ne_of_mem_diff`), which is why a set in `KΔ` can be a proper
  subset of an `RV`-pullback; the disjointness holds for polydiscs with the same frozen coordinates
  (`rvPolydisc_eq_or_disjoint`) and for the polydiscs of one set (`hullPolydisc_eq_or_disjoint`),
  since two such polydiscs that meet have the same `lg`-data.
- **The paragraph after Corollary 3.5** is stated for any special bijection `T` on `A` with `T(A)`
  an `RV`-pullback (in particular the one of Corollary 3.5), with `dim` Section 2's `dimDef`
  (Remark 2.21 (a)), under the cited hypotheses of Remark 2.21 (a) (decision S5). The proof uses
  `VFDimRankBound` to place the points of a set of dimension `0` in `dcl_T(K ∪ Δ ∪ c)`, and statement
  (*) to exclude an `rv`-disc there, as in the base case of Theorem 3.8.
  The second clause, that `A` is definably bijective to a set in `K`, or equivalently in `KΔ`, if
  and only if `dim(A) = 0`, is Section 2's Remark 2.21 (c) in its setting `DimHyp` (definability
  with parameters, as there); `dimDef_eq_zero_iff_KΔ` adds the form with `KΔ`. Both assume `A`
  nonempty, as `remark_2_21_c` does: `dimDef ∅ = ⊥`, while `∅` is definably bijective to the empty
  subset of `K^0`. The paper was corrected with the author's approval on 30 November 2026: this
  clause now asks for `A` nonempty. `cor_3_5_dim_zero` does not assume Yin I, Corollary 5.6.

## The cited results of Yin I as translations

`YinCor56` and `YinLemma324` are translations of [Yin I, Corollary 5.6] and [Yin I, Lemma 3.24] into
the representation of this project: a model of `TKVF`, its `T_convex`-reduct `(VF, 𝒪)` with
parameters `P` (`CDefOn P`), `Γ(P)` nontrivial, and special bijections as chains (`YinValid`,
`AppendForm`) or the disc-to-disc property `Dtdp`. Yin I proves them in a sufficiently saturated
model of `TCVF` over a small base with nontrivial `Γ` [Yin I, Hypothesis 4.1]. The transfer is argued,
not formalized. `(VF, 𝒪)` is a model of `TCVF` (`T` is polynomially bounded, hence power-bounded).
The statements as written are not formulas of the reduct: `lg` is not in it, and `frozen`,
`GeoComp.not_frozen` and `hullPolydisc` compare coordinates with points of `KΔ`, which the reduct
cannot express. They are used only on a full polydisc with data among the parameters and on its
images under a chain, and there the only frozen coordinates are the slots, the coordinates in `F`
and the coordinates equal to `0` (`Cited`), frozen at `0` or at `lg`-data among the parameters.
Otherwise `lg` enters only through `rv` (`rv x = rv y ↔ lg x = lg y`, with `lg`-values in the slots
read as `RV`-values). So read, the statements are first-order in the reduct over the parameters. A
statement then passes to `(VF, 𝒪)` through an elementary extension of `𝕌` as an `L_TK`-structure
that is saturated enough: its reduct is a model of `TCVF` and an elementary extension of
`(VF, 𝒪)`, Yin I applies there over the parameters, and the conclusion comes down by elementarity.
`YinValid` matches [Yin I, Definition 5.2] once `RV`-sorted coordinates are read through `sn`, which
is why `KΔ`-coordinates appear as frozen coordinates.

generalized Euler formalizes both results in its own sorted `(VF, RV)` setting. The names below
are those of release v1.0.4, unchanged at the current pin `12da2d7` (before v1.0.4 it was v1.0.2, whose
sections 3 and 5 have the same names; see `REUSE.md`, "Revision"):
- Lemma 3.24: `GeneralizedEuler.Section3.definable_mixed_discToDisc_partition` and
  `mixed_discToDisc_partition` (in the package already required); they assemble the partition from
  index functions whose pieces send open discs to points or open discs, which its section 5
  supplies in its canonical model (`PositioningChartHypotheses.unary_chart_partition`,
  `canonical_elementary_extension_named_disc_results`);
- Corollary 5.6: `GeneralizedEuler.Section5.preparedMap_of_definable`, `PreparedMap.graph_contracts`,
  `PreparedMap.domain_image_whole` (its section 5, not a dependency), for its `canonicalStructure`
  with the inputs `sat` and `immediate`, and for its own `SpecialChain`.

Replacing the named hypotheses by these needs a bridge from a model of `TKVF` to generalized Euler's
canonical sorted structure, translations of definability, discs and special chains, and for
Corollary 5.6 a dependency on generalized Euler's section 5 (see `REUSE.md`, option (B)). Section 2
is in the same position with Yin I, Lemma 3.28 (`Lemma328`). The author chose to cite the two results
(decision S1, approved on 28 November 2026, option (A) of `REUSE.md`); replacing them later by
theorems imported through such a bridge (option (B)) remains possible and has not been decided.

## Namespaces

The declarations of this package are in the namespace `PseudoExp.Section2`, the namespace of
Section 2, so that the definitions of Section 2 (`SignedValuedData`, `TKVFModel`, …) are extended in
place and dot notation works on them; the results of the paper are in its subnamespaces
`SignedValuedData` and `TKVFModel`. The exceptions are general facts of model theory, stated for an
arbitrary language: the compactness lemma of `Compactness` (`exists_finite_subcover`,
`formulaToBounded`) is in `FirstOrder.Language`, and the calculus below is in
`FirstOrder.Language.Calc`.

The calculus of definable sets and functions in `Calculus` (`DefFun`, `DefFun1`, `definable_exists`,
…) is stated for an arbitrary language and lives in `FirstOrder.Language.Calc`; `Cor35` and `Reach`
add a few lemmas there. These are general facts about Mathlib's `Set.Definable`, not results of the
paper. They stay there because Section 4 opens `Calc`; moving them would rename public declarations
used by Section 4.
