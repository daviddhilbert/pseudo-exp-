# Section 3 · Special bijections: targets

This file lists every numbered item of Section 3 of the paper, and the unnumbered definitions and
claims that later items use. For each one it gives the intended Lean statement and the
prerequisites, and it says where each prerequisite comes from. The **Lean.** entries name the
declarations that were built; statements are not weakened without the author's approval.
[REUSE.md](REUSE.md) is the reuse survey and records the decisions.

The statements follow the corrected manuscript that the author approved. Where an item was corrected
in the paper with the author's approval on 30 November 2026, after its formalization, the statement
below is the corrected one and the item says so. Notation is the author's.

Progress is recorded in [README.md](README.md) (status table, cited hypotheses, notes on the
statements).

## How prerequisites are marked

| Mark | Meaning |
| --- | --- |
| **import** | Already proved, without `sorry`, in Section 2 of this project or in a sibling package. It may carry that package's own cited hypotheses. |
| **bridge** | To be proved here. It links our structures to another package's structures, or it is a small lemma with a complete argument in the paper. |
| **cited** | A published result that is not formalized here. It is taken as an explicit, named hypothesis and listed in the README. |
| **plan** | To be proved here, following the paper's proof. **plan (hand)** means the argument was added during the revision and has been checked by hand only. It is treated as a proof plan, and if it fails in Lean, that is reported to the author. |
| **infra** | General infrastructure that the paper uses tacitly (compactness arguments, gluing special bijections). To be proved here. |

The marks record how each prerequisite was classified when the targets were set. Every
prerequisite marked **bridge**, **plan** or **infra** has since been proved here; the cited inputs
are the named hypotheses listed at the end.

## Standing setting

- Everything happens in a model `𝕌` of `TKVF`, presented as in Section 2: `D : TKVFModel hT hexp M`,
  with `M : Type u` and `L : Language.{u, u}`, and `D.toLTKStructure` for its `L_TK`-structure.
  The cited hypotheses of Theorem 2.13 (`TConvexQE`, `ResidualStep`, `ValuationalStep`) are
  carried wherever quantifier elimination or Corollary 2.15 is used.
- **The base `𝕊`.** A fixed small substructure `𝕊` of `𝕌` that is a model of `TKVF` and is
  regarded as part of the language. Lean: `S : Set M` closed under the
  symbols of `L_TK` (`TKClosed D S`), with `Γ(S)` nontrivial. "Definable" means `TKDef S`
  (`(S : Set M).Definable (LTK L)`); the base stays visible in every statement.
- **Saturation.** "Small" and "by compactness" refer to the saturation of `𝕌`. Lean:
  `SaturatedExtension.IsSat (L := LTK L) M κ` with `#S < κ` (and, in Theorem 3.8, fewer than `κ`
  function symbols of `L_TK`); the regularity of `κ` is not used. Each item records whether
  saturation is used.
- **`L_TRV`-definable over `B`.** `RV` is not a sort of `L_TK`; it is the definable sort
  `VF^× / (1 + 𝔪)`, represented inside `VF` by `sn` (Notation 2.16 (d), `existsUnique_sn`). An
  `L_TRV`-definable set in `VF^n` with parameters `B ⊆ VF` is a set definable in the
  `T_convex`-reduct `(VF, 𝒪)` over `S ∪ B`, since `L_TRV` is a definitional expansion of the
  `T_convex`-reduct. Lean: `D.CDefOn (S ∪ B) X`, that is
  `(S ∪ B).Definable (convexLanguage L) X` in `convexStructure D.valuationSubring L`.
- **`KΔ(𝔭)`.** For an `RV`-polydisc `𝔭` with `lg`-data `w`, `KΔ(𝔭)` is `KΔ(S ∪ {w})` in the sense
  of Notation 2.16: `KΔof S w`, Section 2's `KΔrel (S ∪ range w)`, built from `dclK`.

## Unnumbered paragraph before Convention 3.1: `RV`-polydiscs, `RV`-pullbacks, `RV`-hulls

- **Statement.** The translation `sn(A) = {(a, sn(t)) : (a, t) ∈ A} ⊆ VF^n × KΔ^m`. A set in `VF^n`
  is an `RV`-polydisc if it is `sn(𝔭)` for an `RV`-polydisc `𝔭 ⊆ VF^m × RV^{n-m}` in the sense of
  [Yin I, Definition 2.32]; it is an `RV`-pullback if `rv⁻¹(t) ∩ A` is an `RV`-polydisc for every
  `t ∈ rv(A)`. The `RV`-hull `RVH(A)` is the intersection of all `RV`-pullbacks containing `A`, and it
  is an `RV`-pullback. The `RV`-hull of an `RV`-pullback is itself; the `RV`-hull of a set in `KΔ`
  is itself. A set `rv⁻¹(t)` contains more than one `RV`-polydisc.
- **Lean** (`Geometry`). `lg` replaces `rv`: `rv x = rv y ↔ lg x = lg y` (`lg_eq_lg_iff`), so the
  `rv`-fibers are the `lg`-fibers.
  - `rvPolydisc w F = {x | lgv x = w ∧ ∀ i ∈ F, x i = w i}`, for `w` in `KΔ^n`. The coordinates in
    `F` are frozen at `w i = sn(t_i)`; they are the `KΔ`-coordinates of the polydisc.
  - `IsRVPolydisc`, `lgFiber`, `IsRVPullback A : ∀ x ∈ A, ∃ F, lgFiber A (lgv x) = rvPolydisc (lgv x) F`.
  - `rvHull A`, defined fiber by fiber with `frozen A w`; `rvHull_eq_sInter`: it is the
    intersection of the `RV`-pullbacks containing `A`. `hullPolydisc A x` is its polydisc through `x`.
  - Claims: `isRVPullback_rvHull`, `rvHull_eq_self_iff`, `rvHull_of_subset_KΔ`, and
    `rvPolydisc_ne_of_mem_diff` (an `rv`-fiber over nonzero `lg`-data contains several
    `RV`-polydiscs; `rvPolydisc_empty_ne_univ` for `n = 1`). Proved.
- **Prerequisites:** `lg`, `KΔ`, `sn` (Section 2, **import**).
- Saturation: not used.

## Convention 3.1 · regularization

- **Statement.** `can : A → can(A) = {(a, lg(a)) | a ∈ A} ⊆ VF^n × KΔ^n`, tacitly substituted for
  `A`.
- **Lean.** Sets carry their `KΔ`-coordinates as ordinary coordinates (frozen in every polydisc).
  Regularization writes `lg` of the coordinate that a component moves into the component's slot
  (`compFun`; in append form the slots are the appended coordinates, `AppendForm`). Appending `lg`
  of the coordinates that do not move adds coordinates determined by the others; it changes no
  fiber over `lg`-data and no statement below (decision S3).

## Unnumbered sentence: `L_TRV`-definable special bijections

- **Statement.** A special bijection in the sense of [Yin I, Definition 5.2] is an
  `L_TRV`-definable special bijection.
- **Lean.** Only those of length at most `1` on a single `RV`-polydisc are needed, in Definition
  3.2. On `𝔭 = 𝔭' × a`, `𝔭' = rv⁻¹(t)`, such a map is the identity or the centripetal
  transformation `x ↦ (x_i - λ(x_{≠i}), x_{≠i}, lg x_i)` with focus `λ : pr_{≠i}(𝔭) → VF` whose
  graph lies in `𝔭`; its locus is all of `𝔭`, since `RVH(𝔭' × a) = 𝔭' × a` is a single polydisc of
  [Yin I]. In Lean this is the local condition `IsComp.local_def` (the focus agrees on the polydisc
  with a function whose graph is `CDefOn (S ∪ KΔof S w)`), and `YinValid P X cs` is a chain whose
  loci and foci are `CDefOn P` (`Cited`).

## Definition 3.2 · special bijections

- **Statement** (corrected in the paper with the author's approval on 30 November 2026: the
  polydiscs `𝔭` are those of `RVH(A)`, its traces on the `rv`-fibers). A definable bijection
  `T : A → A^♯` is a special bijection on `A` of length `1` if, for each `RV`-polydisc `𝔭 = 𝔭' × a`
  of `RVH(A)` with `𝔭' = rv⁻¹(t)`, `t ∈ RV_0^k`, `a ∈ KΔ^m` (tuples; frozen coordinates count among
  the `KΔ`-coordinates `a`), there is a `KΔ(𝔭)`-`L_TRV`-definable special bijection
  `T_𝔭 : 𝔭' × a → 𝔭'^♯ × a` of length at most `1` with `T ↾ (𝔭 ∩ A) = T_𝔭 ↾ (𝔭 ∩ A)`; all `T_𝔭` of
  length `1` target the same coordinate, which is not frozen in `𝔭`. The locus `C ⊆ RVH(A)` is the
  union of the `𝔭` with `T_𝔭` of length `1`; the focus map is `λ = ⋃_𝔭 λ_𝔭 ↾ (𝔭 ∩ A)_{>1}`. A
  special bijection of length `n` is a composition of `n` special bijections of length `1`, its
  components.
- **Lean** (`Special`, `Cited`).
  - `SComp M N`: the targeted coordinate, the slot, the locus, the focus. `compFun c`: the
    centripetal transformation on the locus, the identity elsewhere, followed by regularization into
    the slot. `chainFun cs`: a chain of components applied from the head of the list.
  - `GeoComp A c`: the geometric conditions on `A` (the locus is a union of polydiscs of `rvHull A`
    in which the targeted coordinate is not frozen; the focus depends only on the other coordinates
    and `lg` of the targeted one, and lies in its `rv`-fiber). `IsComp S A c`: in addition, locus and
    focus are definable over `S` and the local condition (`local_def`) holds on each polydisc.
    `GeoValid A cs`, `Valid S A cs`: each component on the image of the previous ones.
  - A special bijection of length `ℓ` on `A ⊆ VF^n` is a chain on `padTo ℓ A` in append form
    (`AppendForm`). Basic facts: `GeoValid.injOn`, `GeoValid.lgv_eq_of_lgv_eq`,
    `GeoValid.isRVPullback_image`. Proved.
  - *Reading of the quantifier over the `RV`-polydiscs `𝔭 ⊆ RVH(A)`.* The conditions are imposed
    on the polydiscs *of* `RVH(A)`, its traces on the `rv`-fibers (`hullPolydisc A z`,
    `z ∈ RVH(A)`), not on every `RV`-polydisc contained in `RVH(A)`. Read literally, with frozen
    coordinates, a point `x ∈ A` whose targeted coordinate lies in `KΔ` is in a polydisc inside
    `RVH(A)` in which that coordinate is frozen, so no component could act on the trace through `x`.
    Every nonzero `rv`-fiber contains a point of `KΔ`, so the proof of Corollary 3.5 (on `VF^n`)
    would break down, and Corollary 3.5 would fail, for instance for `A = rv⁻¹(1) ∖ {1 + d}` with
    `d ∈ KΔ` definable and `0 < |vv d| < 1`. Recorded in the README (Representation). Definition 3.2
    was corrected in the paper with the author's approval on 30 November 2026 to say this.
- **Prerequisites:** `KΔrel`, `dclK` (Section 2, **import**).
- Saturation: not used.

### Unnumbered paragraph after Definition 3.2

Motivation (why `K`-partitions are not allowed in special bijections). No target.

## Remark 3.3 · special bijections and `RV`-hulls

- **Statement.** Let `T : A → A^♯` be a special bijection with components `T_i`.
  1. If `A` is an `RV`-pullback then so is `A^♯`.
  2. (corrected in the paper with the author's approval on 30 November 2026.) Each `T_i` is a
     restriction of a special bijection `R_i` on `R_{i-1} ∘ ⋯ ∘ R_1(RVH(A))`: on a polydisc `𝔭` of
     it that contains a polydisc `𝔮` of `RVH(dom T_i)` in the locus of `T_i`, `R_i` targets the same
     coordinate as `T_i`, with focus `λ_𝔮 ∘ ρ_𝔮`, where `ρ_𝔮` resets the coordinates frozen in `𝔮`
     to their values there; on the other polydiscs it is the identity. The composition `R` is a
     special bijection `RVH(A) → R(RVH(A)) ⊇ RVH(A^♯)`, and `R ↾ A = T`.
  3. `KΔ(𝔮) ⊆ KΔ(𝔭)` whenever `𝔭 ⊆ R_i(𝔮)` (regularization keeps the earlier `lg`-data).
  4. For every `RV`-polydisc `𝔭 ⊆ RVH(A^♯)` and every `KΔ(𝔭)`-`L_TRV`-definable `B ⊆ 𝔭`, the set
     `R⁻¹(B) ⊆ RVH(A)` lies in one `RV`-polydisc and is `KΔ(𝔭)`-`L_TRV`-definable, and
     `R ↾ R⁻¹(B)` is a `KΔ(𝔭)`-`L_TRV`-definable special bijection.
- **Lean** (`Special`, `Remark33`, `Remark33Inv`, `Remark33Hull`). (1) `GeoValid.isRVPullback_image`.
  (2), corrected (each `R_i` extended to whole polydiscs by resetting the frozen coordinates; each
  `T_i` is the restriction of `R_i`, `CompAgree`): `remark_3_3_two`, `remark_3_3_two_appendForm`.
  (3) `KΔof_mono_chainFun`. (4), first two claims, for `A` an `RV`-pullback (`R = T`):
  `GeoValid.preimage_subset_hullPolydisc`, `Valid.cDefOn_preimage`, and the graph form
  `Valid.cDefOn_stepGraph`; for a general definable `A`, with `R` the special bijection on `RVH(A)`
  of the corrected (2): `remark_3_3_four`. Proved.
- **Failed as stated before the correction:** (2) with each `R_i` on `RVH(dom T_i)` extended by the
  identity outside it (`remark_3_3_two_counterexample`). Not used by the proofs; reported to the
  author, who asked for the corrected (2) to be formalized, and the paper now states the corrected
  (2) above (corrected in the paper with the author's approval on 30 November 2026).
- **Not formalized:** the last claim of (4), that `R ↾ R⁻¹(B)` is a `KΔ(𝔭)`-`L_TRV`-definable
  special bijection. The author decided on 30 November 2026 that it means an `L_TRV`-definable
  special bijection, one in the sense of [Yin I, Definition 5.2] (the unnumbered sentence above),
  and that it stays unformalized, because no proof of Sections 3 or 4 uses it. For special bijections
  in the sense of Definition 3.2 as formalized, the restriction can fail to be one, because frozen
  coordinates are never moved (`exists_restriction_to_point_not_geoValid`, `GeoValid.chainFun_point`;
  over the base `VF`). This is a fact about Definition 3.2, not a counterexample to the claim: in
  Yin I the `RV`-hull of `{1}` is `rv⁻¹(1)`.
- **Prerequisites:** Definition 3.2; the description of `rvHull` (above); recipes and compactness
  (as in Lemma 3.4) for the corrected (2).
- Saturation: used for the corrected (2) (compactness), not otherwise.

## The complexity `μ` and top `ζ`-terms (paragraph before Lemma 3.4)

- **Statement.** `μ` is the nesting depth of `vv, ac, π, exp, log` (as in the proof of Lemma 2.18);
  `ζ` ranges over these five symbols; `ζ`-terms and top `ζ`-terms of a quantifier-free formula or
  term.
- **Lean.** Not defined. As Section 2 (Lemma 2.18, Lemma 2.8), the proofs induct on terms instead
  of on `μ`; the `ζ`-subterms of a term are handled by `zetas` and `ltPart` (proof of Theorem 3.8).
  Recorded in the README.

## Lemma 3.4 · special bijections for a term

- **Statement** (corrected in the paper with the author's approval on 30 November 2026: `𝔭` an
  `RV`-pullback instead of an `RV`-polydisc, since the proof of Corollary 3.5 applies the lemma to
  `VF^n`). Let `τ(X) : VF^n → VF` be a term, `𝔭 ⊆ VF^n` a definable `RV`-pullback and `R : 𝔭 → A` a
  special bijection. Then there is a special bijection `T` on `A` such that `τ ∘ R⁻¹ ∘ T⁻¹` is
  `rv`-contractible.
- **Lean.** `lemma_3_4` (`𝔭` an `S`-definable `RV`-pullback) and `lemma_3_4_polydisc` (`𝔭` an
  `S`-definable `RV`-polydisc). Parameters of `τ` come from `S`. Proved.
- **Proof plan (the corrected proof).** Finitely many terms at once; induction on the complexity
  of the `ζ`-terms `ζ(F_{ki})`. At each stage, on one polydisc `𝔭_0`:
  1. `R ↾ R⁻¹(𝔭_0)` is `KΔ(𝔭_0)`-`L_TRV`-definable (Remark 3.3 (4));
  2. [Yin I, Corollary 5.6], applied over `KΔ(𝔭_0)` to `rv ∘ F_{0i} ∘ R⁻¹ ↾ 𝔭_0`, gives a
     `KΔ(𝔭_0)`-`L_TRV`-definable special bijection making each `rv(B^𝔮_{0i})` a singleton;
  3. for `ζ ∈ {π, exp, log}` with `vv(B) = ±1`, one more application separates `lg(B)` from the
     rest, so that `ζ(B^𝔮_{0i})` is a singleton in `KΔ(𝔮)`;
  4. replace `ζ(F_{0i})` by that constant and repeat for the next complexity, and once more for the
     `L_T`-term that `τ` has become;
  5. assemble the local special bijections into one: compactness bounds their lengths by `N`; run
     `N` rounds through the coordinates, a polydisc using the identity whenever its next step
     targets another coordinate.
- **Prerequisites:**
  - [Yin I, Corollary 5.6] relative to parameters (**cited**: the named hypothesis `YinCor56`,
    decision S1; see REUSE.md);
  - Remark 3.3, the image of an `RV`-pullback and the first two claims of (4) (proved here:
    `GeoValid.isRVPullback_image`, `Valid.cDefOn_preimage`, `Valid.cDefOn_stepGraph`); Remark 2.17,
    top terms (Section 2, **import**);
  - the gluing lemma (**infra**, below);
  - `vv`, `ac` constant on `rv`-fibers, and `π`, `exp`, `log` vanishing off `K` (Section 2,
    **import**: `zeta_eq_of_lg_eq` and the axioms).
- Saturation: used (compactness in steps 2–5).

## Corollary 3.5 · every definable set is a deformed `RV`-pullback

- **Statement.** For any definable `A ⊆ VF^n` there is a special bijection `T : A → A^♯` such that
  `A^♯` is an `RV`-pullback.
- **Lean.** `cor_3_5`; the ambient form `cor_3_5_ambient` (the images of `B ∩ X` and `B ∖ X` are
  both `RV`-pullbacks), which Lemma 3.7 and Theorem 3.8 use. The restriction step of the paper's
  proof is repaired (`modChain`; see the README). Proved. The paper's proof was corrected with the
  author's approval on 30 November 2026: it builds `T` on a definable `RV`-pullback
  containing `A` and replaces the restriction by the repaired argument, by induction on the largest
  number of coordinates that are not frozen in a polydisc of `RVH(A)`.
- **Proof plan (the paper's).** A quantifier-free defining formula (Theorem 2.13, Section 2,
  **import**); Lemma 3.4 for its top `ζ`-terms; on each polydisc the formula becomes an `L_T`-formula
  with parameters in `KΔ(𝔭)` (Remark 2.17: `K` eliminated); convert to an `L_TRV`-formula with all
  `L_T`-terms under `rv` [Yin I, Convention 3.1] (**bridge**: for an ordered field, `f ≤ g` iff
  `rv(f - g) ≤ 0`); Lemma 3.4 for its top `L_T`-terms; then each `T⁻¹(𝔭)` lies in `A` or outside it.
- **Paragraph after the corollary.** If `dim(A) = 0` then `A^♯` is a set in `KΔ`. Lean:
  `cor_3_5_dim_zero`, with `dim` Section 2's `dimDef`, under the cited `TermContinuity` and
  `VFDimRankBound`. The second clause (a nonempty `A` is definably bijective to a set in `K`, or
  `KΔ`, if and only if `dim A = 0`; the word "nonempty" was corrected in the paper with the author's
  approval on 30 November 2026) is Section 2's Remark 2.21 (c):
  `dimDef_eq_zero_iff_K`, `dimDef_eq_zero_iff_KΔ` (`Cor35DimIff`), for `A` nonempty (as
  `remark_2_21_c`; `dimDef ∅ = ⊥`). Proved.
- Saturation: used.

## Lemma 3.6 · comparison of two special bijections on an `RV`-disc

- **Statement.** Let `T`, `R` be special bijections on an `RV`-disc `𝔭 ⊆ VF`. Let `R_i` enumerate
  the components of `R`, `R̂_i = R_i ∘ ⋯ ∘ R_1`, `R̂_0 = id`, `λ_i` the focus map of `R_i`, and
  `A_i ⊆ 𝔭` the image of the graph of `λ_i` under `R̂_{i-1}⁻¹`. If `T(𝔭) ∖ T(A_i)` is an
  `RV`-pullback for every `i`, then `R ∘ T⁻¹` is `rv`-contractible.
- **Lean.** `SignedValuedData.lemma_3_6`, for a disc followed by constant `KΔ`-coordinates
  (`padSet k w`), with `focusPts` for the sets `A_i`. Proved.
- **Proof plan.** By contradiction, take the least `i` and an `RV`-polydisc `𝔮 ⊆ T(𝔭)` with
  `(rv ∘ R̂_i ∘ T⁻¹)(𝔮)` a singleton and `(rv ∘ R̂_{i+1} ∘ T⁻¹)(𝔮)` not. Then
  `(R̂_i ∘ T⁻¹)(𝔮) = 𝔞 × a` is an open polydisc; since `rv` is constant on `𝔞 - c` for `c ∉ 𝔞`,
  `λ_{i+1}` meets it, so `T(A_{i+1}) ∩ 𝔮 ≠ ∅`. The paper concludes from the dimension `0` of
  `T(A_{i+1})` that `𝔮 ∖ T(A_{i+1})` is neither `𝔮`, nor a point, nor empty. In Lean the same
  follows without dimension theory: `λ_{i+1}` is a function of the `KΔ`-coordinates, which are
  constant on `𝔞 × a`, so `T(A_{i+1}) ∩ 𝔮` is a single point, and an `RV`-disc minus one point is
  neither empty, nor a point, nor the disc. This is a detail of the proof, not a change of the
  statement.
- **Prerequisites:** Definition 3.2; the image of a polydisc under a component (**bridge**); the
  disc facts (**bridge**, elementary valuation theory on `SignedValuedData`).
- Saturation: not used.

### Paragraph after Lemma 3.6

- **Statement.** The hypothesis means that every point of `T(A_i)` is by itself the trace of `T(𝔭)`
  on its `rv`-fiber; then `T(A_i)` is an `RV`-pullback (in `KΔ`); requiring only that `T(A_i)` be a
  set in `KΔ` is not enough.
- **Lean** (`Lemma36Remark`). `isRVPullback_diff_of_singleton` (the direction used),
  `isRVPullback_of_lgFiber_singleton` (then `T(A_i)` is an `RV`-pullback and a set in `KΔ`, without
  dimension theory: a point that is a polydisc by itself lies in `KΔ`), `isRVPullback_diff_iff` (for
  `C` with finite traces on the `rv`-fibers), and the example `not_isRVPullback_diff_point`. Proved.
- **Last sentence** (in the `TCVF`-model, different `RV`-polydiscs are disjoint). Read as a contrast with Yin I's two-sorted setting, where an `RV`-polydisc is
  `rv⁻¹(t) × {s}`. Here a polydisc with more frozen coordinates can lie inside another
  (`rvPolydisc_ne_of_mem_diff`); polydiscs with the same frozen coordinates, and the polydiscs of
  one set, are equal or disjoint (`rvPolydisc_eq_or_disjoint`, `hullPolydisc_eq_or_disjoint`).
  Proved.

## Lemma 3.7 · special bijections for a definable function

- **Statement.** Lemma 3.4 holds for a definable function `τ : VF^n → VF` in place of a term.
- **Lean.** `lemma_3_7` (`𝔭` an `S`-definable `RV`-pullback). Proved.
- **Proof plan (the paper's).** Corollary 2.15 (Section 2, **import**:
  `terms_cover_params_TKVF`) gives a partition `B_i` of `𝔭` with `τ = τ_i` on `B_i`; Remark 3.3 and
  the proof of Corollary 3.5 make each `(T ∘ R)(B_i)` an `RV`-pullback; Lemma 3.4 for the `τ_i`.
  (The citation of the proof of Corollary 3.5, and the statement for an `RV`-pullback inherited
  from Lemma 3.4, were corrected in the paper with the author's approval on 30 November 2026.)
- Note: `terms_cover_params_TKVF` gives a term at each point; compactness gives finitely many
  (`Hyp34.terms_cover`), and Corollary 3.5 in ambient form makes each piece a union of polydiscs of
  the image (`Hyp34.sepFin`). Proved (`Lemma37`).
- Saturation: used (through Lemma 3.4 and Corollary 3.5).

## Theorem 3.8 · special bijections uniform in `KΔ`-parameters

- **Statement** (the word "definable" for `𝔭` was corrected in the paper with the author's
  approval on 30 November 2026; it was implicit, since `𝔭` is the domain of `R`). Let
  `τ : VF^n × KΔ^m → VF` be definable, `𝔭 ⊆ VF^n` a definable `RV`-polydisc and `R : 𝔭 → A` a
  special bijection. Then there is a special bijection `T` on `A` such that, for every
  `c ∈ KΔ^m`, `τ(-, c) ∘ R⁻¹ ∘ T⁻¹` is `rv`-contractible.
- **Lean.** `theorem_3_8` (proved; see README.md), and `Hyp38.theorem_3_8` with the hypotheses
  bundled: for an `S`-definable `RV`-polydisc `𝔭 = rvPolydisc w F ⊆ VF^N` (`w` in `KΔ`), a
  special bijection `R` valid over `S` on `padTo ℓ 𝔭`, and `τ : VF^N × VF^m → VF` definable over
  `S`, there is a special bijection `Tc` on `padTo ℓ' (R(padTo ℓ 𝔭))`, in append form and valid
  over `S`, such that for every `c ∈ KΔ^m`, `lg τ(z, c) = lg τ(z', c)` whenever `Tc(R(z))` and
  `Tc(R(z'))` have the same `lg`-data. `Tc` does not depend on `c`. The base case alone is
  `theorem_3_8_base`.
- **Proof plan (the corrected proof, checked by hand only).** Finitely many `τ` at once. Induction on `n`.
  - *Base case `n = 1`.* Lemma 3.7 gives, for each `c`, a `KΔ(c)`-definable `T_c` making
    `rv ∘ f_c ∘ T_c⁻¹` constant on polydiscs, `f_c = τ(-, c) ∘ R⁻¹`, uniformly in `c` by
    compactness. `λ` collects the foci of the components of all `T_c`, pulled back by
    `T̂_{c,k-1}⁻¹`. Corollary 3.5 (ambient form) gives `T` with `T(ran λ)` and `T(A ∖ ran λ)` both
    `RV`-pullbacks; every polydisc of `T(ran λ)` is a point (the points of `ran λ` lie in
    `D_s = dcl_T(K ∪ Δ ∪ s)` for a finite `s`, and a polydisc that is not a point would give an open
    disc in `D_s`, hence the maximal ideal in `D_s`, against statement (*) in the proof of
    Lemma 2.20); hence every point of `T(ran λ)` is by itself the trace of `T(A)` on its
    `rv`-fiber, and Lemma 3.6 applies to `T` and every `T_c`.
  - *Inductive step.* Reduce to `R = id` and `A = 𝔭`: given `T_0` on `𝔭` for the identity, Lemma 3.7
    applied to the coordinate functions of `T_0` gives `T` on `A` with `T_0 ∘ R⁻¹ ∘ T⁻¹`
    `rv`-contractible. For each `a ∈ 𝔭_1`, the inductive hypothesis over the base `𝕊⟨a⟩` (small,
    since `|𝕊⟨a⟩| ≤ |𝕊| + |L_TK| + ℵ₀` and the saturation exceeds `|L_TK|`) gives an
    `a`-definable `R_a` on `𝔭_{>1}`. By compactness: `ψ` defining the
    contractions `G_{a,c}`, `θ` recording the loci and targeted coordinates, and definable
    `E(a, d)` with values in `KΔ` and `L_TRV`-formulas `χ_k` defining the foci from
    `χ_k(a, E(a, d))`. The inductive hypothesis again, for the top terms of `ψ`, `θ` and the
    functions `E(-, d)`, gives `T_1` on `𝔭_1`; then `E(a, d)` is constant on `T_1⁻¹(𝔮)` since `rv`
    is injective on `KΔ`, the `R_a` glue, and the glued foci are `L_TRV`-definable over `KΔ` of the
    product polydisc by Remark 3.3. `T_1` and the `R_a` induce `T`.
- **Prerequisites:** Lemmas 3.6, 3.7, Corollary 3.5; changing the base to `𝕊⟨a⟩` (**infra**: all
  definitions are parametrized by the base `S`, and `S⟨a⟩` is the substructure generated, a model by
  D6); the compactness steps (**infra**); Remark 3.3.
- Saturation: used, over the bases `𝕊⟨a⟩` (still small).
- The definable `𝔭`, the dimension-`0` step through (*), the small base `𝕊⟨a⟩` and the reduction to
  `R = id` were corrected in the paper with the author's approval on 30 November 2026.

## Lemma 3.9 · simultaneous special bijections in one `VF`-coordinate

- **Statement.** Let `A ⊆ VF × KΔ^m`, `B ⊆ VF × KΔ^{m'}` be definable and `f : A → B` a definable
  bijection. Then there are special bijections `T_A : A → A^♯`, `T_B : B → B^♯` and a bijection
  `f^♯_↓ : lg(A^♯) → lg(B^♯)` such that `A^♯`, `B^♯` are `RV`-pullbacks and the diagram
  `lg ∘ T_B ∘ f = f^♯_↓ ∘ lg ∘ T_A` commutes (with `f^♯ = T_B ∘ f ∘ T_A⁻¹`).
- **Lean.** `lemma_3_9` (proved; see README.md): for `A : Set (Fin (m + 1) → M)` with coordinates
  `j ≠ 0` in `KΔ` (likewise `B`), `f` definable with `Set.BijOn f A B`, there are special bijections
  `TA` on `padTo ℓA A`, `TB` on `padTo ℓB B` (append form, valid over `S`) with `RV`-pullback images,
  a bijection `g` from `lgv '' A♯` onto `lgv '' B♯` with `lgv (TB (f a)) = g (lgv (TA a))` on `A`,
  the equivalence of `lg`-data behind it, and the addendum that degenerate polydiscs (points)
  correspond.
- **Proof plan (the corrected proof).**
  1. Corollary 3.5 and Lemma 3.7: `A`, `B` are `RV`-pullbacks and `f` is `rv`-contractible.
  2. A `K`-partition `p` of the graph of `f` (Lemma 2.18, Section 2, **import**); each fiber
     `f_d : A_d → B_d` is `L_TΓ`-definable over `d`, so [Yin I, Lemma 3.24] (in the `L_TRV`-reduct,
     over `d`) partitions `A_d` into pieces with the disc-to-disc property [Yin I, Definition 3.23].
  3. Lemma 3.7 for `a ↦ (d, i)`: the pieces are `RV`-pullbacks, so `f` has the disc-to-disc
     property; Lemma 3.7 again gives `T_B` with `(T_B ∘ f)⁻¹` `rv`-contractible.
  4. Follow the construction of `T_A` in the proof of [Yin I, Lemma 5.10], one component at a time:
     the focus on the `A`-side is `f_k⁻¹(λ(t), t)`, `L_T`-definable over `𝕊` and `KΔ` of its
     polydisc by Notation 2.16 (a), as Definition 3.2 requires (proved: `mirror`,
     `cFun1_const_of_mem_tkClosure`).
- **Prerequisites:**
  - [Yin I, Definition 3.23, Lemma 3.24], relative to parameters (**cited**: the named hypothesis
    `YinLemma324`, decision S1; see REUSE.md);
  - the argument of [Yin I, Lemma 5.10] (reproduced and proved here, `Mirror`, since its
    definability clause is new);
  - Notation 2.16 (a) (`relNotation_2_16_a`, `mem_KΔof_of_tkDef`).
  - The formal proof does not use a `K`-partition: after Lemma 3.4, `f` is locally
    `L_TRV`-definable, the cited lemma is applied on each polydisc, and the partitions are made
    uniform by compactness (README). So Lemma 2.18 with a visible parameter base (decision S4) is
    not needed.
- Saturation: used (through Corollary 3.5 and Lemma 3.7).

## Infrastructure used tacitly in the proofs (**infra**)

- **Compactness cover.** In a `κ`-saturated `𝕌`, if fewer than `κ` sets, each definable over `S`,
  cover an `S`-definable set, finitely many do. (The type over `S` saying "in the set, in none of the
  pieces" is not realized.) Generic; Section 2's `exists_finite_unrealizableV` and generalized
  Euler's `SaturatedExtension` are the starting point.
- **Schemes.** A special bijection of bounded length on the polydiscs of an `RV`-pullback, given
  uniformly by `L_TRV`-formulas with parameters from `KΔ` of the polydisc and from `S` (the
  functions `E(a, d)` and formulas `χ_k` in the proof of Theorem 3.8). "Scheme `σ` works at the polydisc with data `d`"
  is an `L_TK`-formula in `d`.
- **Gluing.** If every polydisc of an `S`-definable `RV`-pullback carries a `KΔ(𝔭)`-definable special
  bijection with a property expressible by a formula in the data, then there is one special
  bijection on the whole set, of length bounded by `N`, with the property on every polydisc
  (compactness cover, then definition by cases, then padding by identities).
- **Restriction and composition.** Restricting a special bijection to a definable subset, composing
  two special bijections, and `rv`-contractibility being preserved by further special bijections.
- **Lean.** Compactness cover: `exists_finite_subcover` (`Compactness`). Schemes: `Sch`,
  `exists_finite_schs`, `exists_sch_global` (`Thm38Comp`, `Thm38Blocks`). Gluing: `glue_valid`,
  `glue_sch_valid` (`Thm38GlueV`, `Thm38GlueC`). Restriction: `restrictChain`, `modChain`
  (`Cor35Restrict`, `Cor35Mod`). Composition: list append (`chainFun_append`). Proved.

## Summary of cited inputs (named hypotheses)

| Source | Use | Lean |
| --- | --- | --- |
| Yin I, Corollary 5.6, applied in the `T_convex`-reduct over parameters (a `TCVF`-model with `Γ` of the base nontrivial) | Lemma 3.4, hence everything after it | `YinCor56` (stated in `Cited`; decision S1) |
| Yin I, Definition 3.23 and Lemma 3.24 (finite partition into pieces with the disc-to-disc property), in the `T_convex`-reduct over parameters | Lemma 3.9 | `YinLemma324` (stated in `Dtdp`; decision S1) |
| The cited hypotheses of Theorem 2.13 (`TConvexQE`, `ResidualStep`, `ValuationalStep`) | quantifier elimination, Corollary 2.15 and Notation 2.16 (a), in Lemma 3.4 and everything after it; no proof of Section 3 applies Lemma 2.18, which enters only inside Section 2's Remark 2.21 (c), used for the second clause of the paragraph after Corollary 3.5 | Section 2 |
| `TermContinuity`, a cited hypothesis of Remark 2.21 (a) | Theorem 3.8 (statement (*) of Section 2) and the paragraph after Corollary 3.5 | Section 2 |
| `VFDimRankBound`, a cited hypothesis of Remark 2.21 (a) | only the paragraph after Corollary 3.5 | Section 2 |

Yin I, Theorem 5.5 is not used: the corrected manuscript replaced it by Corollary 5.6. Yin I, Lemma 5.10 is not
cited as a result: its argument is reproduced in Lemma 3.9, because Definition 3.2 adds a
definability requirement on the foci.
