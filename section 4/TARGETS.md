# Section 4 · Universal additive invariant: targets

This file lists every numbered item of Section 4 of the paper, and the unnumbered definitions and
claims that later items use. For each one it gives the intended Lean statement and its
prerequisites, and says where each prerequisite comes from. The Lean statements are sketches. They
will be fixed once the definitions exist, and they will not be weakened without the author's
approval. [REUSE.md](REUSE.md) is the reuse survey; the decisions U1–U9 that the author is asked to
make are listed there.

The statements follow the corrected manuscript that the author approved. Notation is the author's.
Numbers are those of the manuscript (one counter for all numbered environments of the section).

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
  `TheoremA`, `Prop58b`, `Lemma328`, `CellCover` (Remark 2.14); `OminimalDimInvariant`
  (Remark 2.21 (d)); `TermContinuity`, `VFDimRankBound` (Remark 2.21 (a), the paragraph after
  Corollary 3.5); `YinCor56`, `YinLemma324` (Section 3). The new cited hypotheses of this section are
  `VdDEuler` (U2), `YinLemma524` and `YinLemma526` (U5).
- `S` is an elementary substructure: since `TKVF` eliminates quantifiers and `S` is a model
  (`TKVF.substructure_models`), every nonempty `S`-definable set has a point in `S`. This is used to
  move parameters into `S` (Theorem 4.2, the paragraph after Definition 4.1). **bridge**.

## Unnumbered paragraph at the head of the section

Motivation. No target.

## Definition 4.1 · the categories `VF_n`, `VF_*`

- **Statement.** `VF_n` has as objects the definable sets of dimension at most `n` and as
  morphisms the definable bijections between them; `VF_*` is the union over `n`.
- **Lean.**
  - `structure VFObj (n : ℕ)`: an arity `m`, a carrier `A : Set (Fin m → M)` with `TKDef S A` and
    `D.dimDef A ≤ n` (Section 2's dimension, Remark 2.21 (a)).
  - `VFObj.Iso A B : ∃ f, TKFunV S f ∧ Set.BijOn f A B`; an equivalence relation.
  - Disjoint union (by a tag coordinate in `K`, padding arities) and Cartesian product, with
    `dimDef (A ⊔ B) = max`, `dimDef (A × B) ≤ dimDef A + dimDef B`.
  - The Grothendieck semigroup `GVF n := Quotient (VFObj.setoid n)` with `+` from `⊔`
    (`AddCommMonoid`), and the Grothendieck semiring `GVFStar` of `VF_*` (`CommSemiring`), with the
    maps `GVF n → GVFStar`.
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
  - `kObj_edef_over`: such a `U` is `L_exp`-definable in `K` with parameters from `K(𝕊)`. Proof:
    Remark 2.14 gives parameters from `K`; the set of parameter tuples that define `U` is
    `S`-definable and nonempty, hence has a point in `S`.
  - `vf0_equiv_kObj`: every object of `VF_0` is definably bijective to a `KObj` (Corollary 3.5 and
    the paragraph after it put `A♯` in `KΔ^N`; `av` maps `KΔ` bijectively onto `Λ₀ ⊆ K²`), and a
    morphism of `VF_0` between `KObj`s is a morphism of `Def^C_K`. Hence `GVF 0 ≃+ GK`, the
    Grothendieck semiring of `KObj`.
- **Prerequisites:** `remark_2_14`, `bijOn_av` (Section 2, **import**); `cor_3_5`,
  `cor_3_5_dim_zero` (Section 3, **import**); elementarity of `S` (**bridge**).

## Theorem 4.2 · classification in `Def^C_K`

- **Statement.** For objects `A`, `B` of `Def^C_K`, `[A] = [B]` if and only if
  `dim_K(A) = dim_K(B)` and `χ(A) = χ(B)`, where `χ` is the o-minimal Euler characteristic.
- **Lean.** `theorem_4_2 (H : VdDEuler …) (U V : KObj) : KObj.Iso U V ↔ dimK U = dimK V ∧ χ U = χ V`.
  - `dimK` is the projection dimension in `K` (Section 2's `remark_2_21_d` setting); `χ` is the
    Euler characteristic supplied by `VdDEuler` (decision U2).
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
  - `inductive DimEuler | fin (b : ℕ) | pos (a : ℕ+) (b : ℤ)`, with `CommSemiring DimEuler`
    (`(0, 0) = fin 0` absorbing).
  - `kClass : GK ≃+* DimEuler`, `[U] ↦ (dim_K U, χ U)` (with `fin (card U)` in dimension `0` and
    `fin 0` for `∅`). Injective by Theorem 4.2; surjective by explicit sets (finite sets, boxes,
    disjoint unions); additive and multiplicative by `VdDEuler`.
  - `DimEuler.euler : DimEuler →+* ℤ`, `(a, b) ↦ b`, and the groupification: every additive map
    `DimEuler →+ G` into an abelian group factors uniquely through `euler`; equivalently
    `Algebra.GrothendieckAddGroup DimEuler ≃+ ℤ` (decision U3).
  - `ℕ →+* DimEuler`, `b ↦ fin b`, injective with image `{0} × ℕ`.
- **Prerequisites:** Theorem 4.2; `VdDEuler` (**cited**); the rest **bridge**.

## Definition 4.3 and Remark 4.4 · the categories `Λ[n]`, `Λ[≤ n]`, `Λ[*]`

- **Statement.** `Λ[n]` is a copy of `Def^C_K` for each `n`; `Λ[≤ n]` is the coproduct over
  `i ≤ n`, `Λ[*]` over all `n`. `[U]_n` is the class of `U` in `gsk Λ[n]`. An object of `Λ[≤ n]`
  is a coproduct `∐_{i ≤ n} U_i`, and `U ∈* Λ[≤ n]` means `U_n ≠ ∅`.
- **Lean.** `structure GObj (n : ℕ)`: `part : Fin (n + 1) → KObj`; `GObj.Iso` degreewise;
  `TopDeg U = n` for `U ∈* Λ[≤ n]`; padding `Λ[≤ n] → Λ[≤ n']` by empty parts; sums degreewise,
  products by `(U × V)_k = ∐_{i + j = k} U_i × V_j`.
- **Prerequisites:** **bridge**.

## Paragraph after Remark 4.4 · `gsk Λ[*] ≅ 𝒪[X]`, `ggk Λ[*] ≅ ℤ[X]`

- **Lean.** `gClass : GLam ≃+* Polynomial DimEuler`, the coefficient of `X^i` being the class of the
  degree-`i` part; `GLam` is the Grothendieck semiring of `Λ[*]`. The groupification statement via
  `Polynomial.map DimEuler.euler` and the universal property (U3).
- **Prerequisites:** `kClass`; **bridge**.

## Definition 4.5 · the canonical lifting `𝕃`

- **Statement.** `𝕃_n(U) = (1 + 𝔪)^n × U`; `𝕃_{≤ n} = ∐_{i ≤ n} 𝕃_i`; `𝕃 = ⋃_n 𝕃_{≤ n}`.
- **Lean.** `liftSet n U : Set (Fin (n + m) → M)`, the points whose first `n` coordinates lie in
  `1 + 𝔪` and whose last `m` coordinates lie in `U`; `liftObj : GObj n → VFObj n`
  (`dimDef (liftSet i U) ≤ i`).
- **Prerequisites:** `dimDef` of `(1 + 𝔪)^i × U` (**bridge**: a `K`-partition with fibers
  `(1 + 𝔪)^i × {u}`).

## Proposition 4.6 · `𝕃` is a surjective homomorphism

- **Statement.** `𝕃` induces a surjective semiring homomorphism `gsk Λ[*] → gsk VF_*`; every class
  of `VF_n` is the image of a class of `Λ[≤ n]`.
- **Lean.** `liftHom : GLam →+* GVFStar` with `liftHom [U] = [liftObj U]`; `liftHom_surjective`;
  and the graded form `∀ A : VFObj n, ∃ U : GObj n, VFObj.Iso A (liftObj U)`.
- **Proof plan.** Well defined, additive and multiplicative by coordinate shuffles. Surjective:
  Corollary 3.5 makes `A` an `RV`-pullback `A♯`; a polydisc of `A♯` with `i` coordinates not frozen
  has `i ≤ dim A`; `x ↦ (x_j / lg(x_j))_{j not frozen}, av(lg x)` maps it onto
  `(1 + 𝔪)^i × {point}`, uniformly and definably.
- **Prerequisites:** `cor_3_5` (**import**); `lg`, `av`, `abs_vv_lg_div_sub_one_lt` (Section 2,
  **import**); dimension of an `RV`-polydisc and monotonicity of `dimDef` (**bridge**).

## Notation · `Q⁺`, `Q⁻`, `Q`, `Q₀`

- `Q⁺ = K⁺ × (0, 1)`, `Q⁻ = K⁻ × (−1, 0)` (subsets of `Λ ⊆ K²`), `Q = Q⁺ ∪ Q⁻`, `Q₀ = Q ∪ {0}`.
  `dim_K Q = 2`, `χ(Q) = 2` (from `VdDEuler`). **bridge**.

## Definition 4.7 · blowups

- **Statement.** For `n > 0` and `U ∈ Λ[n]`, the elementary blowup is `U♯ = U ∐ (U × Q)` in
  `Λ[n−1] ∐ Λ[n]`. For `V ∈ Λ[n]`, `C ⊆ V` and an isomorphism `F : U → C` of `Λ[n]`,
  `V♯_F = U♯ ⊎ (V ∖ C)` is a blowup of `V` with locus `C`; a blowup of length `n` is a composition
  of `n` blowups; for `n = 0` the only blowup is the identity.
- **Lean.** On graded objects: `GObj.blowupAt (V : GObj n) (j : Fin (n + 1)) (C ⊆ V_j)`, the
  object with `C` removed from degree `j`, `C × Q` added in degree `j`, and `C` added in degree
  `j − 1` (empty locus for `j = 0`); `IsBlowup V W` (up to isomorphism), `BlowupN k V W`,
  `BlowupStar V W` (some length).
- **Prerequisites:** **bridge**.

## Definition 4.8 · signature and Euler characteristic

- **Statement.** `sig(U) = (dim_K U_i, χ(U_i))_i`, determined by `[U]` (Theorem 4.2);
  `χ([U]) = Σ_i (−1)^i χ(U_i)`. Since `χ(Q) = 2`, a blowup does not change `χ([U])`.
- **Lean.** `GObj.sig`, `GObj.euler : GObj n → ℤ` (also on `Polynomial DimEuler`, as
  `p ↦ Σ (−1)^i euler(p_i)`); `euler_blowup : IsBlowup U W → W.euler = U.euler`.
- **Prerequisites:** Theorem 4.2; `χ(Q) = 2`; **bridge**.

## Lemma 4.9 · prescribed signatures

- **Statement** (with `l ≥ 3`, as the author approved). Let `n > 0`, `U ∈* Λ[≤ n]`, integers
  `m_i` (`i ≤ n`) with `Σ_i (−1)^i m_i = 0`, and `l ≥ max{3, dim_K(U_i) + 2 : i ≤ n}`. Then some
  blowup `U♯` of `U` has
  `sig(U♯) = ((l − 2, m_0 + χ(U_0)), (l, m_1 + χ(U_1)), …, (l, m_n + χ(U_n)))`.
- **Lean.** `lemma_4_9 (hn : 0 < n) (hU : U.TopDeg = n) (m : Fin (n + 1) → ℤ)
  (hm : Σ i, (−1)^i * m i = 0) (hl : 3 ≤ l ∧ ∀ i, dimK (U.part i) + 2 ≤ l) :
  ∃ W, BlowupStar U W ∧ W.sig = …`.
- **Proof plan** (the author's, as corrected in the revision). It needs `S`-definable cells of
  dimension `0` and `1` inside a set of dimension `≥ 2`, pairwise disjoint and with prescribed `χ`:
  points of `S` exist by elementarity of `S`; a definable subset of each class `(e, x)` with
  `e < dim_K U` exists by Theorem 4.2 applied to a box inside `U` (**plan (hand)** for the parts
  added in the revision).
- **Prerequisites:** Theorem 4.2, `VdDEuler` (cell existence, dimensions of products).

## Lemma 4.10 · when blowups can be made isomorphic

- **Statement.** For `U, V ∈* Λ[≤ n]` with `n > 0`, `U`, `V` have isomorphic blowups if and only if
  `χ([U]) = χ([V])`. If `U ∈* Λ[≤ n]` and `V ∉* Λ[≤ n]`, they have no isomorphic blowups.
- **Lean.** `lemma_4_10 (hn : 0 < n) (hU : U.TopDeg = n) (hV : V.TopDeg = n) :
  (∃ U' V', BlowupStar U U' ∧ BlowupStar V V' ∧ GObj.Iso U' V') ↔ U.euler = V.euler`;
  `topDeg_blowup` (blowups keep the top degree).
- **Proof plan.** "Only if" by `euler_blowup`. "If" by Lemma 4.9 with `l` large, then Theorem 4.2.
- **Prerequisites:** Lemma 4.9, Theorem 4.2.

## Definition 4.11 · `isp`

- **Statement.** `isp[n]` is the set of pairs `(U, V)` of objects of `Λ[≤ n]` with isomorphic
  blowups; `isp[*] = ⋃_n isp[n]`.
- **Lean.** `Isp n U V : Prop`.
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
- **Lean.** `isp_iff` (1); `ispCon : RingCon GLam`, with `ispCon_iff` (2); `DimEuler2` with
  `CommSemiring`, `lamQuot : ispCon.Quotient ≃+* DimEuler2` (4), the `Λ'[*]` statement (3), and the
  groupification through `DimEuler2.euler : DimEuler2 →+* ℤ` (U3).
- **Proof plan.** By Lemma 4.10 the invariant of a class is (top degree, `χ`) in positive top degree
  and `(dim, χ)` in top degree `0`; congruence and the operations are then computations in
  `Polynomial DimEuler`. The absorbing `(0, 0)` is part of the statement as approved.
- **Prerequisites:** Lemma 4.10; `gClass`.

## Lemma 4.13 · lengths of blowups

- **Statement.** If `U, V ∈* Λ[≤ k]`, `[U] = [V]`, and `U₁`, `V₁` are blowups of `U`, `V` of lengths
  `m`, `n`, then `U₁`, `V₁` have blowups `U₂`, `V₂` of lengths `n`, `m` with `[U₂] = [V₂]`.
- **Lean.** `lemma_4_13`.
- **Proof plan.** As [Yin I, Lemma 5.29]: a one-step diamond for blowups up to isomorphism
  (transport of loci along isomorphisms; blowups at disjoint or nested loci commute), then the
  exact-length grid. The grid is the generic `blowup_exact_grid` of generalized Euler (U4).
- **Prerequisites:** Definition 4.7; generic grid lemma (**import** or copied, U4).

## Paragraph before Lemma 4.14 · `U_T`

- **Statement.** For `U ∈* Λ[≤ n]` and a special bijection `T` on `𝕃U`, `U_T = (av ∘ lg ∘ T)(𝕃U)`,
  read as an object of `Λ[≤ n]` (the degree of a point is the number of coordinates of its polydisc
  that are not frozen; `T(𝕃U)` is an `RV`-pullback).
- **Lean.** `GObj.ofPullback (X : Set (Fin N → M)) (hX : IsRVPullback X) : GObj N` (graded
  `KΔ`-coordinates, with `av` into `K^{2N}`), and `U_T := ofPullback (chainFun T '' padTo ℓ (liftSet U))`.
- **Prerequisites:** `IsRVPullback`, `frozen`, `chainFun` (Section 3, **import**); **bridge**.

## Lemma 4.14 · special bijections give blowups

- **Statement.** `U_T` is isomorphic to a blowup of `U`.
- **Lean.** `lemma_4_14 (hT : Valid S (padTo ℓ (liftSet U)) T) (hpb : IsRVPullback …) :
  ∃ W, BlowupStar U W ∧ GObj.Iso (U_T) W`.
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
- **Lean.** `RelUnary (A A' B B') (i j) G`, `RelSpecial …`. A special bijection on a fiber `A_a` is
  one valid over `tkClosure (S ∪ range a)`; the fiber maps have one ambient length, padded with
  empty components (decision U8).
- **Prerequisites:** `Valid`, `AppendForm`, `tkClosure` (Sections 2, 3, **import**).

## Example 4.16

- **Statement.** A special bijection of length `1` is relatively special; not conversely.
- **Lean.** `relSpecial_of_length_one` (the converse is not stated).
- **Prerequisites:** **bridge**.

## Lemma 4.17 · bijections are piecewise chains of relatively unary bijections

- **Statement.** For `A ⊆ VF^k × KΔ^m`, `B ⊆ VF^k × KΔ^{m'}` and a definable bijection
  `f : A → B`, there is a definable finite partition `(A_i)` of `A` with each `f ↾ A_i` a
  composition of relatively unary bijections. A bijection that is piecewise such a composition is
  such a composition.
- **Lean.** `lemma_4_17`, `relUnaryChain_of_piecewise`.
- **Proof plan.** The paper: a `K`-partition of `f`, [Yin I, Lemma 5.24] in each fiber, compactness.
  Alternative (as Section 3 did for Lemma 3.9): Lemma 3.4 makes `f` locally `L_TRV` on polydiscs,
  the cited lemma is applied per polydisc over `S ∪ KΔ(𝔮)`, and the partitions are made uniform by
  compactness with partition schemes. To be decided when the lemma is reached (U6).
- **Prerequisites:** [Yin I, Lemma 5.24] (**cited**, `YinLemma524`, U5); `lemma_2_18` or Section 3's
  `Hyp34.contract` and compactness schemes (**import**); **infra**.

## Paragraph before Definition 4.18 · fiberwise contraction, graded `KΔ`-coordinates

- **Statement.** For `A ⊆ VF^n` and a bijection `T_i` relatively special in the `(i, i)`-coordinate,
  passing on the `KΔ`-coordinates of `A`, with each `T_i(A_a)` an `RV`-pullback over `a`:
  `A_{−i} = ⋃_a a × lg(T_i(A_a)) ⊆ VF^{n−1} × KΔ^{m_i}`, and `T̂_i : A → A_{−i}`. Repeating along a
  permutation `σ` gives `T̂_σ : A → KΔ^l` and its lift `T_σ = T_{σ(n)} ∘ ⋯ ∘ T_{σ(1)}`;
  `T_σ⁻¹` is `rv`-contractible and `T_σ(A)` is an `RV`-pullback. `T̂_σ(A)` is an object of
  `Λ[≤ n]`: the degree of a point is the number of coordinates of its polydisc that are not frozen.
  In general, a subset of `KΔ^m` with such a degree function has graded `KΔ`-coordinates.
- **Lean.**
  - `GradedSet m k`: `X ⊆ KΔ^m` with a definable `deg : X → Fin (k + 1)`, read as an object of
    `Λ[≤ k]` through `av`. More generally sets `A ⊆ VF^n × KΔ^m` with graded `KΔ`-coordinates
    (the degree depends on the `KΔ`-part only; head start in the sense of Yin I).
  - `ContractStep A i T_i A₋ᵢ`: one step, `T_i` relatively special in coordinate `i`, the
    coordinate `i` replaced by `lg` of its image and the degree raised by one where it is not
    frozen.
  - `StdContr A σ U`: a chain of `n` such steps along `σ`, ending in the graded object `U`.
  - `exists_stdContr A σ`: standard contractions exist along every `σ`. **infra**: Corollary 3.5 in
    each fiber over `𝕊⟨a⟩`, made uniform in `a` by compactness (Section 3's scheme machinery of the
    proof of Theorem 3.8, or an extension of it, U7).
- **Prerequisites:** `cor_3_5`, `Reach`, `tkClosure`, the `Thm38Param`/`Thm38Sch`/`Thm38Comp`
  infrastructure (Section 3, **import**); **infra**.

## Definition 4.18 · standard contraction

- **Statement.** `T̂_σ`, or the object `T̂_σ(A) ∈ Λ[≤ n]`, is a standard contraction of `A`. They
  exist for every definable set (Corollary 3.5).
- **Lean.** `StdContr` above; `exists_stdContr`.

## Lemma 4.19 · the kernel in dimension `1`

- **Statement.** If `[A] = [B]` in `gsk VF_1` and `U`, `V ∈ Λ[≤ 1]` are standard contractions of
  `A`, `B`, then `(U, V) ∈ isp`.
- **Lean.** `lemma_4_19`.
- **Proof plan.** `𝕃U ≅ A ≅ B ≅ 𝕃V`; Lemma 3.9 gives special bijections `T`, `R` on `𝕃U`, `𝕃V`
  with `U_T ≅ V_R` (its `f♯_↓` is definable, its graph being the image of `A`; degrees match by its
  addendum on degenerate polydiscs); then Lemma 4.14 and Lemma 4.10.
- **Prerequisites:** `lemma_3_9` (Section 3, **import**); Lemmas 4.10, 4.14.

## Lemma 4.20 · blowups do not change `𝕃`

- **Statement.** If `U♯` is a blowup of `U ∈ Λ[≤ n]` of length `l`, then `𝕃U♯ ≅ 𝕃U`.
- **Lean.** `lemma_4_20 : BlowupStar U W → VFObj.Iso (liftObj U) (liftObj W)`.
- **Proof plan.** Length `1`: on `𝕃_n(C) = (1 + 𝔪)^n × C`, the last coordinate `1 + 𝔪` is split
  into `1` and `(1 + 𝔪) ∖ {1}`; `t ↦ t − 1` and `lg` identify the second part with
  `(1 + 𝔪) × Q` and the first with `(1 + 𝔪)^{n−1} × C × {point}`.
- **Prerequisites:** **bridge**.

## Lemma 4.21 · fiberwise `isp` gives `isp`

- **Statement** (with graded `KΔ`-coordinates, as approved). Let `A', A'' ⊆ VF^n × KΔ^m` be
  definable with graded `KΔ`-coordinates, `pr_{≤ n}(A') = pr_{≤ n}(A'') = A`, `dim(A) = l`. If for
  some `k` and every `a ∈ A`, `(A'_a, A''_a) ∈ isp[k]`, then for standard contractions `T̂_σ`, `R̂_σ`
  of `A'`, `A''`, `(T̂_σ(A'), R̂_σ(A'')) ∈ isp[k + l]`. The fiber condition is a condition on the
  two sets alone (Lemma 4.10, Theorem 4.2), so it holds over any base over which they are
  definable. For `dim(A) = 0` the conclusion is in `isp[k]`.
- **Lean.** `lemma_4_21`.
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

- **Statement.** If `A', A'' ⊆ VF^n` admit a definable bijection relatively unary in the
  `(i, i)`-coordinate, then for every permutation `σ` with `σ(1) = i` and all standard
  contractions `T̂_σ`, `R̂_σ` of `A'`, `A''`, `(T̂_σ(A'), R̂_σ(A'')) ∈ isp`.
- **Lean.** `cor_4_22`; with the identity map, `stdContr_same_order` (two standard contractions
  along the same `σ` are `isp`-related).
- **Prerequisites:** Lemmas 4.19, 4.21.

## Lemma 4.23 · a relatively unary injection with equal contractions in both orders

- **Statement.** For definable `A ⊆ VF^2 × KΔ^m` there are a definable injection
  `f : A → VF^2 × KΔ^l`, relatively unary in both coordinates, and standard contractions `T̂_12`,
  `R̂_21` of `f(A)` with `[T̂_12(f(A))] = [R̂_21(f(A))]` in `gsk Λ[≤ 2]`.
- **Lean.** `lemma_4_23`.
- **Proof plan.** A `K`-partition `p` of `A`, `a ↦ (a, p(a))`, [Yin I, Lemma 5.26] in the fibers,
  compactness.
- **Prerequisites:** [Yin I, Lemma 5.26] (**cited**, `YinLemma526`, U5); `lemma_2_18`
  (**import**); **infra**.

## Lemma 4.24 · exchange of the first two coordinates

- **Statement.** For definable `A ⊆ VF^n`, distinct `i, j` and permutations `σ₁`, `σ₂` with
  `σ₁(1) = σ₂(2) = i`, `σ₁(2) = σ₂(1) = j`, `σ₁ = σ₂` on `{3, …, n}`, any standard contractions
  `T̂_σ₁`, `T̂_σ₂` of `A` are `isp`-related.
- **Lean.** `lemma_4_24`, and its form for sets with graded `KΔ`-coordinates, needed by
  Proposition 4.25 (exchange at an intermediate stage).
- **Proof plan.** As [Yin I, Lemma 5.38]: Lemma 4.21 reduces to the fibers `A_a` over the other
  coordinates; Lemma 4.23 gives `f`; Corollary 4.22 compares.
- **Prerequisites:** Lemmas 4.21, 4.23, Corollary 4.22.

## Paragraph before Proposition 4.25 · order independence, then chains

- **Statement.** The proof of the proposition first shows that the class modulo `isp` of a
  standard contraction does not depend on the order: a common order by Corollary 4.22 with the
  identity map; an exchange of adjacent coordinates by Lemma 4.24 in the fibers over the
  `KΔ`-coordinates, assembled as in Lemma 4.21; adjacent exchanges generate all permutations. Then a
  chain of relatively unary bijections of any length is treated one map at a time.
- **Lean.** `contraction_order_independent : StdContr A σ U → StdContr A τ V → Isp U V`, through
  the generic `contraction_order_of_adjacent_exchange`; the chain step through the generic
  `contraction_class_along_unary_chain` (both from generalized Euler, section 5, U4).
- **Prerequisites:** Corollary 4.22, Lemmas 4.21, 4.24; generic lemmas (U4).

## Proposition 4.25 · the kernel of `𝕃`

- **Statement.** For `U, V ∈ Λ[≤ n]`, `[𝕃U] = [𝕃V]` if and only if `([U], [V]) ∈ isp`.
- **Lean.** `prop_4_25 : VFObj.Iso (liftObj U) (liftObj V) ↔ Isp n U V`.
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
- **Lean.** `integral n : GVF n ≃+ GLamLe n ⧸ isp[n]` with `integral_spec`;
  `integralStar : GVFStar ≃+* ispCon.Quotient`, `integralStar_dimEuler : GVFStar ≃+* DimEuler2`;
  the groupification `GVFStar → ℤ` with its universal property (U3).
- **Prerequisites:** Propositions 4.6, 4.25, Remark 4.12.

## Not targets

- The motivation paragraphs, and the remark that `isp`-classes in `Λ[*]` cannot be compared across
  top degrees (it is part of Lemma 4.10).
