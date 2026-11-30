# Section 4 · Universal additive invariant: targets

This file lists every numbered item of Section 4 of the paper, and the unnumbered definitions and
claims that later items use. For each one it gives the statement, the Lean declarations that
formalize it, and its prerequisites, and says where each prerequisite comes from. The marks of the
prerequisites and the proof plans record how the work was planned; the **Lean.** lines record what
is proved. Where a statement was changed or is not formalized, the **Lean.** line says so, with the
author's decision. [REUSE.md](REUSE.md) is the reuse survey; the decisions U1–U9, approved by the
author on 29 November 2026, are listed there.

The statements follow the corrected manuscript that the author approved, including the corrections
that the author approved on 30 November 2026 after the formalization (Example 4.16, the paragraph
before Definition 4.18, Corollary 4.22, Lemmas 4.23 and 4.24); for those items the earlier form is
recorded too. Notation is the author's.
Numbers are those of the manuscript (one counter for all numbered environments of the section).

The **Lean.** lines were brought up to date with the code on 30 November 2026: they name the
declarations that exist, and say where a statement was changed by a decision of the author.
The proof plans and prerequisites are kept as they were planned. The [README](README.md) is the
record of what is proved and under which hypotheses.

## How prerequisites are marked

| Mark | Meaning |
| --- | --- |
| **import** | Already proved, without `sorry`, in Section 2 or 3 of this project or in a sibling package. It may carry that package's own cited hypotheses. |
| **bridge** | To be proved here. It links our structures to another package's structures, or it is a small lemma with a complete argument in the paper. |
| **cited** | A published result that is not formalized here. It is taken as an explicit, named hypothesis and listed in the README. |
| **plan** | To be proved here, following the paper's proof. **plan (hand)** means the argument was added during the revision and has been checked by hand only. It is treated as a proof plan, and if it fails in Lean, that is reported to the author. |
| **infra** | General infrastructure that the paper uses tacitly ("by compactness", "assembled in the obvious way"). To be proved here. |

## Standing setting

- As in Section 3: a model `𝕌` of `TKVF` presented as `D : TKVFModel hT hexp M`, with
  `M : Type u`, `L : Language.{u, u}`, and the base `S : Set M` closed under the symbols of `L_TK`
  (`TKClosed D S`) with `Γ(S)` nontrivial. "Definable" means `L_TK`-definable over `S`
  (`TKDef S`); a definable map is `TKFunV S`.
- Saturation: `SaturatedExtension.IsSat (L := LTK L) M κ` with `#S < κ` and, wherever a base is
  changed to `𝕊⟨a⟩` (fiberwise arguments, Lemma 4.21, Proposition 4.25), also
  `#(function symbols of L_TK) < κ`, as in Section 3's `Hyp38` (decision U7).
- The cited hypotheses of Sections 2 and 3 are carried where their results are used:
  `TConvexQE`, `ResidualStep`, `ValuationalStep` (Theorem 2.13); `MarkerSteinhornTame`,
  `TheoremA`, `Prop58b`, `Lemma328`, `CellCover` (Remark 2.14); `TermContinuity`, `VFDimRankBound`
  (Remark 2.21 (a), the paragraph after Corollary 3.5); `YinCor56`, `YinLemma324` (Section 3). The
  new cited hypotheses of this section are `VdDEuler` (U2), `VdDFamily`, `YinLemma524` and
  `YinLemma526` (U5). (`OminimalDimInvariant`, Remark 2.21 (d), was listed here in the plan; it is
  not used.)
- `S` is an elementary substructure: since `TKVF` eliminates quantifiers and `S` is a model
  (`TKVF.substructure_models`), every nonempty `S`-definable set has a point in `S`. This is used to
  move parameters into `S` (Theorem 4.2, the paragraph after Definition 4.1). **bridge**.

## Unnumbered paragraph at the head of the section

Motivation. No target.

## Definition 4.1 · the categories `VF_n`, `VF_*`

- **Statement.** `VF_n` has as objects the definable sets of dimension at most `n` and as
  morphisms the definable bijections between them; `VF_*` is the union over `n`.
- **Lean.**
  - `VFObj`: an arity `m` and an `S`-definable carrier `A : Set (Fin m → M)`; `VFObj.InDim n`:
    `D.dimDef A ≤ n` (Section 2's dimension), so `VF_n` is the full subcategory of `InDim n`.
  - `VFObj.Iso`: an `S`-definable bijection; an equivalence relation.
  - Disjoint union `VFObj.sigma` (by a tag coordinate in `K`, padding arities) and Cartesian
    product `VFObj.prod`.
  - `GVF hS`: the classes of `VF_*`, an `AddCommMonoid` under disjoint union, with the product as
    multiplication; `Hyp4.gvfSemiring`: a commutative semiring. The classes of `VF_n` are the
    classes of objects with `InDim n` (no separate type).
- **Prerequisites:** `dimDef`, `remark_2_21_a_saturated` (Section 2, **import**); the behaviour of
  `dimDef` under `⊔`, `×`, subsets and definable bijections (**bridge**, from Section 2's dimension
  theory and generalized Euler's `projectionDimension`).

## Paragraph after Definition 4.1 · `VF_0` and `Def^C_K`

- **Statement.** `VF_0` is equivalent to the core `Def^C_K` of the category of `K(𝕊)`-definable
  sets in the o-minimal field `K`: a definable subset of a power of `K` is definable in the field
  `K`, and over `K(𝕊)`. By Theorem 4.2 its Grothendieck semiring is that of definable sets in any
  o-minimal field; it is written `𝒪`.
- **Lean.**
  - `structure KObj`: an arity `m` and `U : Set (Fin m → M)` with `TKDef S U` and `U ⊆ K^m`;
    isomorphisms are definable bijections. This is `Def^C_K` read inside `𝕌` (decision U1).
  - `Hyp4K.edef_over`: such a `U` is `L_exp`-definable in `K` with parameters from `K(𝕊)`.
    Proof: Remark 2.14 gives parameters from `K`; the set of parameter tuples that define `U` is
    `S`-definable and nonempty, hence has a point in `S`.
  - The converse: `tkDef_ofK_kS` (a subset of `K^m` definable in `K` over `K(𝕊)` is
    `S`-definable in `𝕌`, by relativizing its formula to `K`: `tkDef_ofK_over`). Together:
    `Hyp4K.tkDef_iff_edef_over` (for `U ⊆ K^m`, the same objects) and `Hyp4K.iso_iff_edef_over`
    (the same isomorphism relation: two objects are `S`-definably bijective if and only if their
    traces on `K` are bijective by a bijection with `K(𝕊)`-definable graph; an `S`-definable
    bijection is read in `K`, and such a bijection, extended by `0` off `K`, is `S`-definable).
    A one-to-one correspondence of the bijections themselves is not stated; the Grothendieck
    semirings need only the isomorphism relation.
  - Not formalized: that the Grothendieck semiring is also that of the definable sets in any other
    o-minimal field. It is Theorem 4.2 for an arbitrary o-minimal field (van den Dries, Chapter 8,
    (2.11)) together with the computation of the semiring, and the cited `VdDEuler` is stated for
    `K` only; only `K` is used. `𝒪` is the abstract semiring `DimEuler` (`GK.equiv`).
  - `Hyp4.vf0_equiv_kObj`: `𝕃_0` lands in `VF_0`, is fully faithful (`liftOne_zero_iso_iff`) and
    essentially surjective onto `VF_0` (through Proposition 4.6 for `VF_n`).
  - `Hyp4.vf0Equiv : GK ≃+*` the sub-semiring of `gsk VF_*` formed by the classes of `VF_0`
    (`Hyp4.mem_vf0RingHom_rangeS`).
- **Prerequisites:** `remark_2_14`, `bijOn_av` (Section 2, **import**); `cor_3_5`,
  `cor_3_5_dim_zero` (Section 3, **import**); elementarity of `S` (**bridge**).

## Theorem 4.2 · classification in `Def^C_K`

- **Statement.** For objects `A`, `B` of `Def^C_K`, `[A] = [B]` if and only if
  `dim_K(A) = dim_K(B)` and `χ(A) = χ(B)`, where `χ` is the o-minimal Euler characteristic.
- **Lean.** `theorem_4_2`: `U.Iso V ↔ H.dimK U = H.dimK V ∧ H.chi U = H.chi V`, with `Hyp4K.dimK`
  and `Hyp4K.chi` read off the class `Hyp4K.kcls` supplied by `VdDEuler` (decision U2).
  - "⇒": the graph of an `S`-definable bijection is `L_exp(K)`-definable (Remark 2.14), and
    `VdDEuler` gives invariance.
  - "⇐": `VdDEuler` gives an `L_exp(K)`-definable bijection with parameters; the parameters that
    work form a nonempty `S`-definable set, which has a point in `S`.
- **Prerequisites:** van den Dries, *Tame topology*, Chapter 4, §2 and Chapter 8, (2.11)
  (**cited**, `VdDEuler`); `remark_2_14` (**import**); elementarity of `S` (**bridge**).

## Paragraph after Theorem 4.2 · the semiring `𝒪`

- **Statement.** `gsk Def^C_K` is the set `({0} × ℕ) ∪ (ℕ⁺ × ℤ)` with
  `(a, b) + (c, d) = (max{a, c}, b + d)` and `(a, b)(c, d) = (a + c, bd)` for nonzero factors,
  `(0, 0)` (the class of `∅`) being absorbing. Its groupification is `ℤ`. The sub-semiring on
  `{0} × ℕ` is `ℕ`.
- **Lean.**
  - `DimEuler` (constructors `zero`, `fin b` for `b + 1` points, `pos a b` for dimension `a + 1`
    and `χ = b`), a `CommSemiring` with `zero` absorbing.
  - `GK.equiv : GK ≃+* DimEuler`, `[U] ↦ Hyp4K.kcls U`; `GK.mk_add` (disjoint union),
    `GK.mk_mul` (product).
  - `DimEuler.euler : DimEuler →+* ℤ` and `DimEuler.groupEquiv : ggk 𝒪 ≃+ ℤ` (decision U3);
    `DimEuler.ringEquiv` as rings.
  - `DimEuler.ofNatHom : ℕ →+* DimEuler`.
- **Prerequisites:** Theorem 4.2; `VdDEuler` (**cited**); the rest **bridge**.

## Definition 4.3 and Remark 4.4 · the categories `Λ[n]`, `Λ[≤ n]`, `Λ[*]`

- **Statement.** `Λ[n]` is a copy of `Def^C_K` for each `n`; `Λ[≤ n]` is the coproduct over
  `i ≤ n`, `Λ[*]` over all `n`. `[U]_n` is the class of `U` in `gsk Λ[n]`. An object of `Λ[≤ n]`
  is a coproduct `∐_{i ≤ n} U_i`, and `U ∈* Λ[≤ n]` means `U_n ≠ ∅`.
- **Lean.** `GObj n`: `part : Fin (n + 1) → KObj`; `GObj.Iso` degreewise; `GObj.TopFull` for
  `U ∈* Λ[≤ n]`; padding `GObj.pad` by empty parts; the graded disjoint union `Hyp4K.gsum` and
  product `Hyp4K.gprod`, `(U × V)_k = ∐_{i + j = k} U_i × V_j`; objects of `Λ[*]`: `LamObj`,
  `LamObj.Iso`.
- **Prerequisites:** **bridge**.

## Paragraph after Remark 4.4 · `gsk Λ[*] ≅ 𝒪[X]`, `ggk Λ[*] ≅ ℤ[X]`

- **Lean.** `GLam.equiv : GLam H ≃+* DimEuler[X]`, the coefficient of `X^i` being the class of the
  degree-`i` part (`Hyp4K.gcls`, `Hyp4K.gcls_gsum`, `Hyp4K.gcls_gprod`); `GLam H` is the
  Grothendieck semiring of `Λ[*]`. The groupification: `polyGroupEquiv`, `polyRingEquiv` (U3).
- **Prerequisites:** `GK.equiv`; **bridge**.

## Definition 4.5 · the canonical lifting `𝕃`

- **Statement.** `𝕃_n(U) = (1 + 𝔪)^n × U`; `𝕃_{≤ n} = ∐_{i ≤ n} 𝕃_i`; `𝕃 = ⋃_n 𝕃_{≤ n}`.
- **Lean.** `liftOne hS n U : VFObj`, the points whose first `n` coordinates lie in `1 + 𝔪` and
  whose last coordinates lie in `U`; `liftG hS U = ∐_i liftOne i U_i`; `liftG_inDim`.
- **Prerequisites:** `dimDef` of `(1 + 𝔪)^i × U` (**bridge**: a `K`-partition with fibers
  `(1 + 𝔪)^i × {u}`).

## Proposition 4.6 · `𝕃` is a surjective homomorphism

- **Statement.** `𝕃` induces a surjective semiring homomorphism `gsk Λ[*] → gsk VF_*`; every class
  of `VF_n` is the image of a class of `Λ[≤ n]`.
- **Lean.** `Hyp4.liftRingHom : GLam →+* GVF` with `Hyp4.liftRingHom_mk : [U] ↦ [liftG U]`;
  `Hyp4.liftRingHom_surjective`; on polynomials `Hyp4.lbarRingHom`; `Hyp4.exists_lift`,
  `Hyp4.prop_4_6`; the graded form `Hyp4.prop_4_6_graded`.
- **Proof plan.** Well defined, additive and multiplicative by coordinate shuffles. Surjective:
  Corollary 3.5 makes `A` an `RV`-pullback `A♯`; a polydisc of `A♯` with `i` coordinates not frozen
  has `i ≤ dim A`; `x ↦ (x_j / lg(x_j))_{j not frozen}, av(lg x)` maps it onto
  `(1 + 𝔪)^i × {point}`, uniformly and definably.
- **Prerequisites:** `cor_3_5` (**import**); `lg`, `av`, `abs_vv_lg_div_sub_one_lt` (Section 2,
  **import**); dimension of an `RV`-polydisc and monotonicity of `dimDef` (**bridge**).

## Notation · `Q⁺`, `Q⁻`, `Q`, `Q₀`

- `Q⁺ = K⁺ × (0, 1)`, `Q⁻ = K⁻ × (−1, 0)` (subsets of `Λ ⊆ K²`), `Q = Q⁺ ∪ Q⁻`, `Q₀ = Q ∪ {0}`.
  `dim_K Q = 2`, `χ(Q) = 2` (from `VdDEuler`). **bridge**.
- **Lean.** `Hyp4K.Qplus`, `Hyp4K.Qminus`, `Hyp4K.Q`, `Hyp4K.Q0`; `Hyp4K.kcls_Q`. (`Q₀` is not used
  later in the section.)

## Definition 4.7 · blowups

- **Statement.** For `n > 0` and `U ∈ Λ[n]`, the elementary blowup is `U♯ = U ∐ (U × Q)` in
  `Λ[n−1] ∐ Λ[n]`. For `V ∈ Λ[n]`, `C ⊆ V` and an isomorphism `F : U → C` of `Λ[n]`,
  `V♯_F = U♯ ⊎ (V ∖ C)` is a blowup of `V` with locus `C`; a blowup of length `n` is a composition
  of `n` blowups; for `n = 0` the only blowup is the identity.
- **Lean.** `Hyp4K.IsBlowup U W` (up to isomorphism: `C` removed from degree `j ≥ 1`, `C × Q`
  added in degree `j`, `C` added in degree `j − 1`), `Hyp4K.BlowupN` (exact length),
  `Hyp4K.BlowupStar` (some length).
- **Prerequisites:** **bridge**.

## Definition 4.8 · signature and Euler characteristic

- **Statement.** `sig(U) = (dim_K U_i, χ(U_i))_i`, determined by `[U]` (Theorem 4.2);
  `χ([U]) = Σ_i (−1)^i χ(U_i)`. Since `χ(Q) = 2`, a blowup does not change `χ([U])`.
- **Lean.** `Hyp4K.sig`, `Hyp4K.sig_eq_iff`; `Hyp4K.gchi` (and `gEuler` on `DimEuler[X]`);
  blowups keep it: `toDE2_CBStar`, `Hyp4K.cbstar_of_blowupStar`.
- **Prerequisites:** Theorem 4.2; `χ(Q) = 2`; **bridge**.

## Lemma 4.9 · prescribed signatures

- **Statement** (with `l ≥ 3`, as the author approved). Let `n > 0`, `U ∈* Λ[≤ n]`, integers
  `m_i` (`i ≤ n`) with `Σ_i (−1)^i m_i = 0`, and `l ≥ max{3, dim_K(U_i) + 2 : i ≤ n}`. Then some
  blowup `U♯` of `U` has
  `sig(U♯) = ((l − 2, m_0 + χ(U_0)), (l, m_1 + χ(U_1)), …, (l, m_n + χ(U_n)))`.
- **Lean.** `Hyp4K.lemma_4_9` (part by part) and `Hyp4K.lemma_4_9_sig` (with `Hyp4K.sig`); on
  classes `lemma_4_9_alg`.
- **Proof plan** (the author's, as corrected in the revision). It needs `S`-definable cells of
  dimension `0` and `1` inside a set of dimension `≥ 2`, pairwise disjoint and with prescribed `χ`:
  points of `S` exist by elementarity of `S`; a definable subset of each class `(e, x)` with
  `e < dim_K U` exists by Theorem 4.2 applied to a box inside `U` (**plan (hand)** for the parts
  added in the revision).
- **Prerequisites:** Theorem 4.2, `VdDEuler` (cell existence, dimensions of products).

## Lemma 4.10 · when blowups can be made isomorphic

- **Statement.** For `U, V ∈* Λ[≤ n]` with `n > 0`, `U`, `V` have isomorphic blowups if and only if
  `χ([U]) = χ([V])`. If `U ∈* Λ[≤ n]` and `V ∉* Λ[≤ n]`, they have no isomorphic blowups.
- **Lean.** `Hyp4K.lemma_4_10` (`H.Isp U V ↔ H.gchi U = H.gchi V` for `U`, `V` with `TopFull`);
  `Hyp4K.not_isp_of_topFull` (`n > 0`), `Hyp4K.not_isp_of_topFull_zero` (`n = 0`, where `isp` is
  isomorphism), `Hyp4K.not_isp_of_topFull'` (every `n`).
- **Proof plan.** "Only if": blowups do not change the class in `𝒪 ⌞ 𝒪` (`toDE2_CBStar`), hence
  `χ`. "If" by Lemma 4.9 with `l` large, then Theorem 4.2.
- **Prerequisites:** Lemma 4.9, Theorem 4.2.

## Definition 4.11 · `isp`

- **Statement.** `isp[n]` is the set of pairs `(U, V)` of objects of `Λ[≤ n]` with isomorphic
  blowups; `isp[*] = ⋃_n isp[n]`.
- **Lean.** `Hyp4K.Isp` on `Λ[≤ n]`; `Hyp4K.LamIsp` on `Λ[*]`.
- **Prerequisites:** Definition 4.7.

## Remark 4.12 · `isp` as a congruence; `𝒪 ⌞ 𝒪`

- **Statement.**
  1. On classes, for `n > 0`: `([U], [V]) ∈ isp[n]` iff `χ([U]) = χ([V])` (both `∈* Λ[≤ n]`);
     `isp[0]` is equality, since the only blowups in degree `0` are identities.
  2. `isp[n]` is a semigroup congruence and `isp[*]` a semiring congruence.
  3. With `Λ'[*]` (finite objects in degree `0`): sums and products behave as in `𝒪`, with
     `χ([U] + [V]) = χ([U]) + χ([V])` and `χ([U][V]) = χ([U])χ([V])`; hence
     `gsk Λ[0] / isp = gsk Λ[0] ≅ 𝒪 ≅ gsk Λ'[*] / isp`.
  4. `𝒪 ⌞ 𝒪` is two copies of `𝒪` glued along `{0} × ℕ` (the second is the dominator), with the
     operations of `𝒪` inside each copy and, for `(c, d)` in the dominator,
     `(a, b) + (c, d) = (c, b + d)`, `(a, b)(c, d) = (c, bd)`, `(0, 0)` absorbing. Then
     `gsk Λ[*] / isp ≅ 𝒪 ⌞ 𝒪` and `ggk Λ[*] / isp ≅ ℤ`.
- **Lean.** `Hyp4K.isp_iff`, `Hyp4K.isp_zero_iff` (1); `Hyp4K.isp_equivalence`,
  `Hyp4K.isp_gsumN`, `Hyp4K.ispLam : RingCon (GLam H)` (2); `finPart`, `primeHom`,
  `primeHom_eq_iff`, `Hyp4K.exists_gobj_finite` (3); `DimEuler2` with `CommSemiring`,
  `Hyp4K.ispLamQuotEquiv : H.ispLam.Quotient ≃+* DimEuler2` and the groupification
  `DimEuler2.groupEquiv`, `DimEuler2.ringEquiv` (4, U3). On polynomials: `toDE2`,
  `ispCon = ker toDE2` (`Hyp4K.ispLam_eq`), `ispQuotEquiv`.
- **Proof plan.** By Lemma 4.10 the invariant of a class is (top degree, `χ`) in positive top degree
  and `(dim, χ)` in top degree `0`; congruence and the operations are then computations in
  `Polynomial DimEuler`. The absorbing `(0, 0)` is part of the statement as approved.
- **Prerequisites:** Lemma 4.10; `GLam.equiv`.

## Lemma 4.13 · lengths of blowups

- **Statement.** If `U, V ∈* Λ[≤ k]`, `[U] = [V]`, and `U₁`, `V₁` are blowups of `U`, `V` of lengths
  `m`, `n`, then `U₁`, `V₁` have blowups `U₂`, `V₂` of lengths `n`, `m` with `[U₂] = [V₂]`.
- **Lean.** `Hyp4K.lemma_4_13` (with `Generic.blowup_exact_grid`).
- **Proof plan.** As [Yin I, Lemma 5.29]: a one-step diamond for blowups up to isomorphism
  (transport of loci along isomorphisms; blowups at disjoint or nested loci commute), then the
  exact-length grid. The grid is the generic `blowup_exact_grid` of generalized Euler (U4).
- **Prerequisites:** Definition 4.7; generic grid lemma (**import** or copied, U4).

## Paragraph before Lemma 4.14 · `U_T`

- **Statement.** For `U ∈* Λ[≤ n]` and a special bijection `T` on `𝕃U`, `U_T = (av ∘ lg ∘ T)(𝕃U)`,
  read as an object of `Λ[≤ n]` (the degree of a point is the number of coordinates of its polydisc
  that are not frozen; `T(𝕃U)` is an `RV`-pullback).
- **Lean.** `pullbackG`: the graded `lg`-data of an `RV`-pullback, an object of `Λ[≤ N]`;
  `pullback_iso`, `isRVPullback_liftG`, `Hyp4K.gcls_pullbackG_liftG`.
- **Prerequisites:** `IsRVPullback`, `frozen`, `chainFun` (Section 3, **import**); **bridge**.

## Lemma 4.14 · special bijections give blowups

- **Statement.** `U_T` is isomorphic to a blowup of `U`.
- **Lean.** `Hyp4K.lemma_4_14` (the class of `U_T` is that of a blowup of `U`, with the
  definability of `T(𝕃U)` as an argument `hY`), `Hyp4K.lemma_4_14'` (without `hY`, which follows
  from the validity of `T`); for any
  `RV`-pullback: `Hyp4K.cbstar_comp`, `Hyp4K.cbstar_chain`, `Hyp4K.toDE2_chain`.
- **Proof plan.** Induction on the length. One component on an `RV`-pullback `X`: a polydisc of the
  locus with `lg`-data `w` and targeted coordinate `i` goes to the points whose coordinate `i` is
  `0` (one degree lower) or has `lg` in the open ball of radius `|vv w_i|`, which `av` and the
  rescaling by `w_i` identify with `Q`. This is an elementary blowup of the locus, uniformly in `w`.
  Blowups transport along isomorphisms. (Lemma 4.13 is not needed in this form; recorded if used.)
- **Prerequisites:** Section 3's representation (**import**); Definition 4.7; **plan**.

## Definition 4.15 · relatively unary and relatively special bijections

- **Statement.** For `A ⊆ A' ⊆ VF^n`, `B ⊆ B' ⊆ VF^{n'}` definable, `A ⊆ VF^k × KΔ^{n−k}`,
  `B ⊆ VF^k × KΔ^{n'−k}`, `i, j ≤ k`, a definable bijection `G : A' → B'` with `G(A) = B` is
  relatively unary in the `(i, j)`-coordinate if it is the identity off `A` and
  `pr_{j̃} ∘ G = pr_{ĩ}` on `A`; relatively special if moreover each `G ↾ A_a`,
  `a ∈ pr_{ĩ}(A)`, is a special bijection. Up to a permutation of coordinates one may take `i = j`.
- **Lean.** `RelUnary S hk hk' A' A B' B i j G`, `RelSpecial …`, `RelUnary.symm`. A special
  bijection on a fiber `A_a` is one valid over `tkClosure (S ∪ range a)`; the fiber maps have one
  ambient length, padded with empty components (decision U8). In the representation of standard
  contractions: `RelUnaryV` (`A' = A`, `i = j`), with `relUnaryV_iff_relUnary`.
- **Prerequisites:** `Valid`, `AppendForm`, `tkClosure` (Sections 2, 3, **import**).

## Example 4.16

- **Statement.** A special bijection of length `1` on an `RV`-pullback is relatively special in the
  coordinate it targets; not conversely. For a set that is not an `RV`-pullback the first claim
  fails (the diagonal of `rv⁻¹(t)²`, with the focus map `λ(x₂) = x₂`). Corrected in the paper with
  the author's approval on 30 November 2026; it was stated for every definable set.
- **Lean.** `example_4_16`, **for `RV`-pullbacks** (author's decision of 29 November 2026 for the
  formalization; the counterexample is in the README). The converse
  remark is not formalized: it asserts that some relatively special bijection is not a special
  bijection of length `1`, which needs a particular bijection to be built in a model, and nothing
  uses it.
- **Prerequisites:** **bridge**.

## Lemma 4.17 · bijections are piecewise chains of relatively unary bijections

- **Statement.** For `A ⊆ VF^k × KΔ^m`, `B ⊆ VF^k × KΔ^{m'}` and a definable bijection
  `f : A → B`, there is a definable finite partition `(A_i)` of `A` with each `f ↾ A_i` a
  composition of relatively unary bijections. A bijection that is piecewise such a composition is
  such a composition.
- **Lean.** The first sentence: `Lemma417Input` (for `k ≥ 1`, with chains of `RelUnaryV`; for
  `k = 0` the only composition is the identity), derived from `YinLemma524` in
  `Hyp4X.lemma417Input_of_yin`, by the paper's route (decision of 29 November 2026). The second
  sentence is not stated: in `Hyp4X.contrVal_eq_of_pieces` the pieces are separated by a tag in
  `K` (see the README); the author accepted this for the formalization on 30 November 2026, with
  the paper unchanged.
- **Proof plan.** The paper: a `K`-partition of `f`, [Yin I, Lemma 5.24] in each fiber, compactness.
  Alternative (as Section 3 did for Lemma 3.9): Lemma 3.4 makes `f` locally `L_TRV` on polydiscs,
  the cited lemma is applied per polydisc over `S ∪ KΔ(𝔮)`, and the partitions are made uniform by
  compactness with partition schemes. The paper's route was taken (U6, the author's choice of
  29 November 2026; see the README).
- **Prerequisites:** [Yin I, Lemma 5.24] (**cited**, `YinLemma524`, U5); `lemma_2_18` or Section 3's
  `Hyp34.contract` and compactness schemes (**import**); **infra**.

## Paragraph before Definition 4.18 · fiberwise contraction, graded `KΔ`-coordinates

- **Statement.** For `A ⊆ VF^n` and a bijection `T_i` relatively special in the `(i, i)`-coordinate,
  passing on the `KΔ`-coordinates of `A`, with each `T_i(A_a)` an `RV`-pullback over `a`:
  `A_{−i} = ⋃_a a × lg(T_i(A_a)) ⊆ VF^{n−1} × KΔ^{m_i}`, a point having the degree `1` if the
  contracted coordinate is not frozen in its polydisc and `0` otherwise, added to the degree it
  already carries; and `T̂_i : A → A_{−i}`. The next step is a relatively special bijection on
  `A_{−i}`, the degrees carried along. Repeating along a permutation `σ` gives `T̂_σ : A → KΔ^l`,
  and `T̂_σ(A)` with its degrees is an object of `Λ[≤ n]`. In general, a subset of `KΔ^m` with such
  a degree function has graded `KΔ`-coordinates. Corrected in the paper with the author's approval
  on 30 November 2026. Before, the steps were lifted to the uncontracted sets,
  `T_σ = T_{σ(n)} ∘ ⋯ ∘ T_{σ(1)}`, with `T_σ⁻¹` `rv`-contractible and `T_σ(A)` an `RV`-pullback,
  and the degrees were read from `T_σ(A)`; without the degrees the set after a step is not
  determined by the contracted set, and `T_σ(A)` need not be an `RV`-pullback (see the README).
- **Lean.**
  - Sets `A ⊆ VF^n × KΔ^m` with graded `KΔ`-coordinates: `KTail`, flags `Fl`, `deg`, `gpart`, and
    the class `τG` in `𝒪 ⌞ 𝒪`.
  - `IsStep`, `contr`: one step on the last `VF`-coordinate, the coordinate replaced by `lg` of its
    image and the flag of the contracted coordinate.
  - `ContrVal S Vd n m Fl A c`: some standard contraction of `A` has the class `c`; `ContrEnd`:
    with its final object. Other orders through `permV`.
  - `Hyp4X.exists_contrVal`: standard contractions exist (Corollary 3.5 in the fibers over
    `𝕊⟨a⟩`, glued by compactness).
  - No lift is built, as in the corrected paper. The steps (`IsStep`) form a wider class than the
    paper's relatively special bijections, accepted by the author for the formalization on
    30 November 2026, with the paper unchanged.
- **Prerequisites:** `cor_3_5`, `Reach`, `tkClosure`, the `Thm38Param`/`Thm38Sch`/`Thm38Comp`
  infrastructure (Section 3, **import**); **infra**.

## Definition 4.18 · standard contraction

- **Statement.** `T̂_σ`, or the object `T̂_σ(A) ∈ Λ[≤ n]`, is a standard contraction of `A`. They
  exist for every definable set (Corollary 3.5).
- **Lean.** `ContrVal`, `ContrEnd` above; `Hyp4X.exists_contrVal`.

## Lemma 4.19 · the kernel in dimension `1`

- **Statement.** If `[A] = [B]` in `gsk VF_1` and `U`, `V ∈ Λ[≤ 1]` are standard contractions of
  `A`, `B`, then `(U, V) ∈ isp`.
- **Lean.** `Hyp4.lemma_4_19` (sets in `VF × KΔ^m`); `Hyp4X.τG_eq_of_bijOn` (graded
  `KΔ`-coordinates); `Hyp4X.lemma_4_19_vf1`, `Hyp4X.lemma_4_19_vf1_yin` (all of `VF_1`, for `A`,
  `B` in the same `VF^{n₀+1}` and standard contractions in the default order).
- **Proof plan.** `𝕃U ≅ A ≅ B ≅ 𝕃V`; Lemma 3.9 gives special bijections `T`, `R` on `𝕃U`, `𝕃V`
  with `U_T ≅ V_R` (its `f♯_↓` is definable, its graph being the image of `A`; degrees match by its
  addendum on degenerate polydiscs); then Lemma 4.14 and Lemma 4.10.
- **Prerequisites:** `lemma_3_9` (Section 3, **import**); Lemmas 4.10, 4.14.

## Lemma 4.20 · blowups do not change `𝕃`

- **Statement.** If `U♯` is a blowup of `U ∈ Λ[≤ n]` of length `l`, then `𝕃U♯ ≅ 𝕃U`.
- **Lean.** `Hyp4K.lemma_4_20` (with `Hyp4K.liftOne_blowup`); `Hyp4K.lift_iso_of_isp`.
- **Proof plan.** Length `1`: on `𝕃_n(C) = (1 + 𝔪)^n × C`, the last coordinate `1 + 𝔪` is split
  into `1` and `(1 + 𝔪) ∖ {1}`; `t ↦ t − 1` and `lg` identify the second part with
  `(1 + 𝔪) × Q` and the first with `(1 + 𝔪)^{n−1} × C × {point}`.
- **Prerequisites:** **bridge**.

## Lemma 4.21 · fiberwise `isp` gives `isp`

- **Statement** (with graded `KΔ`-coordinates, as approved). Let `A', A'' ⊆ VF^n × KΔ^m` be
  definable with graded `KΔ`-coordinates, `pr_{≤ n}(A') = pr_{≤ n}(A'') = A`, `dim(A) = l`. If for
  some `k` and every `a ∈ A`, `(A'_a, A''_a) ∈ isp[k]`, then for standard contractions `T̂_σ`, `R̂_σ`
  of `A'`, `A''`, `(T̂_σ(A'), R̂_σ(A'')) ∈ isp[k + l]`. Whether `(A'_a, A''_a) ∈ isp[k]` depends
  only on the classes of the two fibers (Lemma 4.10, Theorem 4.2), not on the base used to read
  it. For `dim(A) = 0` the conclusion is in `isp[k]`.
- **Lean.** `Hyp4X.lemma_4_21_base`, `Hyp4X.lemma_4_21`, `Hyp4X.lemma_4_21_perm` (the classes);
  `Hyp4X.lemma_4_21_index`, `Hyp4X.lemma_4_21_index'` (the index `k + l`).
- **Proof plan** (**plan (hand)** for the parts added in the revision): reduction to `n = 1`;
  Theorem 3.8 for the signature function and the top terms; `B' = ⋃ F(a) × A'_a`; Lemma 4.19 in the
  fibers over `e`; the fiberwise results assembled; the gluing over each polydisc of `A♯`. The
  assembly can be done on invariants instead of on blowups: by Remark 4.12 (1), membership in
  `isp` is the equality of (top degree, `χ`), or of the class in top degree `0`, and these are
  additive over definable families in `K` (Fubini for `dim` and `χ`, part of `VdDEuler`). This
  replaces the explicit assembly of blowups of bounded length (decision U6).
- **Prerequisites:** Theorem 3.8 (Section 3, **import**; it is stated there for an `S`-definable
  `RV`-polydisc, and this proof needs it on an `S`-definable set `A ⊆ VF` with `KΔ`-parameters,
  see U7); Lemma 4.19; Remark 4.12; `VdDEuler`; **infra** (compactness, base change to `𝕊⟨a⟩`).

## Corollary 4.22 · contractions starting with the coordinate of a relatively unary bijection

- **Statement.** If `A' ⊆ VF^n × KΔ^{m'}`, `A'' ⊆ VF^n × KΔ^{m''}` with graded `KΔ`-coordinates
  admit a definable bijection relatively unary in the `(i, i)`-coordinate that preserves the
  degrees, then for every permutation `σ` with `σ(1) = i` and all standard contractions `T̂_σ`,
  `R̂_σ` of `A'`, `A''`, `(T̂_σ(A'), R̂_σ(A'')) ∈ isp`. Corrected in the paper with the author's
  approval on 30 November 2026; it was stated for `A', A'' ⊆ VF^n`.
- **Lean.** `Hyp4X.cor_4_22` (the degrees preserved: `hdeg`); two standard contractions along the
  same order have the same class: `Hyp4X.contrVal_unique`.
- **Prerequisites:** Lemmas 4.19, 4.21.

## Lemma 4.23 · a relatively unary injection with equal contractions in both orders

- **Statement.** For definable `A ⊆ VF^2 × KΔ^m` with graded `KΔ`-coordinates there are a
  definable injection `f : A → VF^2 × KΔ^l`, relatively unary in both coordinates, with `f(A)`
  graded so that `f` preserves the degrees, and standard contractions `T̂_12`, `R̂_21` of `f(A)` with
  `(T̂_12(f(A)), R̂_21(f(A))) ∈ isp`. Corrected in the paper with the author's approval on
  30 November 2026, with the proof below (gluing the classes over the values of the
  `K`-partition); it was stated without grading and with `[T̂_12(f(A))] = [R̂_21(f(A))]` in
  `gsk Λ[≤ 2]`, which is not proved here.
- **Lean.** `Lemma423Input`, derived from `YinLemma526` in `Hyp4X.lemma423Input_of_yin`
  (through `Hyp4X.swap2_of_yin`). The two classes agree in `𝒪 ⌞ 𝒪`, that is, modulo `isp`; this is
  what Lemma 4.24 uses.
- **Proof plan.** A `K`-partition `p` of `A`, `a ↦ (a, p(a))`, [Yin I, Lemma 5.26] in the fibers,
  compactness.
- **Prerequisites:** [Yin I, Lemma 5.26] (**cited**, `YinLemma526`, U5); `lemma_2_18`
  (**import**); **infra**.

## Lemma 4.24 · exchange of the first two coordinates

- **Statement.** For definable `A ⊆ VF^n × KΔ^m` with graded `KΔ`-coordinates, distinct `i, j`
  and permutations `σ₁`, `σ₂` with `σ₁(1) = σ₂(2) = i`, `σ₁(2) = σ₂(1) = j`, `σ₁ = σ₂` on
  `{3, …, n}`, any standard contractions `T̂_σ₁`, `T̂_σ₂` of `A` are `isp`-related. Corrected in the
  paper with the author's approval on 30 November 2026, with the proof of the formalization; it
  was stated for `A ⊆ VF^n`, with the proof of [Yin I, Lemma 5.38] quoted.
- **Lean.** `Hyp4X.lemma_4_24` (sets with graded `KΔ`-coordinates), `Hyp4X.swap_two`;
  `Hyp4X.lemma_4_24_yin`.
- **Proof plan.** As [Yin I, Lemma 5.38]: Lemma 4.21 reduces to the fibers `A_a` over the other
  coordinates; Lemma 4.23 gives `f`; Corollary 4.22 compares.
- **Prerequisites:** Lemmas 4.21, 4.23, Corollary 4.22.

## Paragraph before Proposition 4.25 · order independence, then chains

- **Statement.** The proof of the proposition first shows that the class modulo `isp` of a
  standard contraction does not depend on the order: a common order by Corollary 4.22 with the
  identity map; an exchange of adjacent coordinates by Lemma 4.24 in the fibers over the
  `KΔ`-coordinates, assembled as in Lemma 4.21; adjacent exchanges generate all permutations. Then
  the chains of relatively unary bijections, of every length, are handled map by map.
- **Lean.** `Hyp4X.ordInv`, `Hyp4X.contrVal_perm`, `Hyp4X.contrVal_perm_yin` (order
  independence); `Hyp4X.contrVal_eq_of_relUnary`, `Hyp4X.contrVal_eq_of_chain` (chains). Both are
  proved directly; the generic lemmas of generalized Euler planned here (U4) were not needed and
  were removed.
- **Prerequisites:** Corollary 4.22, Lemmas 4.21, 4.24.

## Proposition 4.25 · the kernel of `𝕃`

- **Statement.** For `U, V ∈ Λ[≤ n]`, `[𝕃U] = [𝕃V]` if and only if `([U], [V]) ∈ isp`.
- **Lean.** `Hyp4X.prop_4_25` (from `Hyp4X.BijInv`) and `Hyp4X.prop_4_25_yin`:
  `(liftG U).Iso (liftG V) ↔ H.Isp U V`.
- **Proof plan.** "If": Lemma 4.20. "Only if", the stronger claim that standard contractions of
  isomorphic sets are `isp`-related: a definable bijection `F : 𝕃U → 𝕃V`; Lemma 4.17 partitions
  `𝕃U` into pieces on which `F` is a chain of relatively unary bijections; Corollary 3.5 (ambient
  form) makes the pieces and their images `RV`-pullbacks; Lemma 4.14 reduces to the pieces; order
  independence and the chain step conclude. The standard contraction of `𝕃U` itself is `U`.
- **Prerequisites:** Proposition 4.6, Lemmas 4.14, 4.17, 4.19, 4.20, 4.24, Corollary 4.22,
  `cor_3_5_ambient` (Section 3, **import**).

## Theorem 4.26 · the universal additive invariant

- **Statement.** For each `n` there is a canonical isomorphism of Grothendieck semigroups
  `∫₊ : gsk VF_n → gsk Λ[≤ n] / isp` with `∫₊[A] = [U]/isp` iff `[A] = [𝕃U]`. Together they give a
  canonical isomorphism of Grothendieck semirings `gsk VF_* → gsk Λ[*] / isp ≅ 𝒪 ⌞ 𝒪`, and on
  groupification a ring isomorphism `ggk VF_* → ggk Λ[*] / isp ≅ ℤ`.
- **Lean.** `Hyp4X.integral : GVF ≃+ DimEuler2`, `Hyp4X.integral_mk_eq_iff`;
  `Hyp4X.integral_inDim` (for each `n`, a bijection from the classes of `VF_n` onto those of
  `Λ[≤ n]` modulo `isp`); `Hyp4X.integralRing : GVF ≃+* DimEuler2`,
  `Hyp4X.integralRingIsp : GVF ≃+* H.ispLam.Quotient`, `Hyp4X.integralRingIsp_mk_eq_iff`;
  `Hyp4X.integral_one`; `Hyp4X.gvfCommSemiring`; `Hyp4X.groupEquiv` with the commuting square
  `Hyp4X.groupEquiv_of` (the groupification sends `x` to `χ(∫ x)`), `Hyp4X.ggkRingEquiv`,
  `Hyp4X.ggk_of_mul`, `Hyp4X.ggk_of_one` (U3). Each from `Hyp4X.BijInv`, and from Yin I:
  `Hyp4X.integralRingYin`, `Hyp4X.integralRingYin_mk_eq_iff`, `Hyp4X.integralRingIspYin`,
  `Hyp4X.integralRingIspYin_mk_eq_iff`, `Hyp4X.integral_inDim_yin`, `Hyp4X.integral_one_yin`,
  `Hyp4X.gvfCommSemiringYin`, `Hyp4X.groupEquivYin`, `Hyp4X.groupEquivYin_of`,
  `Hyp4X.ggkRingEquivYin`, `Hyp4X.ggk_of_mul_yin`, `Hyp4X.ggk_of_one_yin`.
- **Prerequisites:** Propositions 4.6, 4.25, Remark 4.12.

## Not targets

- The motivation paragraphs, and the remark that `isp`-classes in `Λ[*]` cannot be compared across
  top degrees (it is part of Lemma 4.10).
