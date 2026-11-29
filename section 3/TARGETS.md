# Section 3 · Special bijections: targets

This file lists every numbered item of Section 3 of the paper, and the unnumbered definitions and
claims that later items use. For each one it gives the intended Lean statement and the
prerequisites, and it says where each prerequisite comes from. The Lean statements are sketches.
They will be fixed once the definitions below exist, and they will not be weakened without the
author's approval. [REUSE.md](REUSE.md) is the reuse survey; the open decisions are listed there.

The statements follow the corrected manuscript that the author approved. Notation is the author's.

Progress is recorded in [README.md](README.md) (status table, cited hypotheses, notes on the
statements). The Lean sketches below predate the representation that was built; the README gives
the names actually used.

## How prerequisites are marked

| Mark | Meaning |
| --- | --- |
| **import** | Already proved, without `sorry`, in Section 2 of this project or in a sibling package. It may carry that package's own cited hypotheses. |
| **bridge** | To be proved here. It links our structures to another package's structures, or it is a small lemma with a complete argument in the paper. |
| **cited** | A published result that is not formalized here. It is taken as an explicit, named hypothesis and listed in the README. |
| **plan** | To be proved here, following the paper's proof. **plan (hand)** means the argument was added during the revision and has been checked by hand only. It is treated as a proof plan, and if it fails in Lean, that is reported to the author. |
| **infra** | General infrastructure that the paper uses tacitly ("by compactness", "glued in the obvious way"). To be proved here. |

## Standing setting

- Everything happens in a model `𝕌` of `TKVF`, presented as in Section 2: `D : TKVFModel hT hexp M`,
  with `M : Type u` and `L : Language.{u, u}`, and `D.toLTKStructure` for its `L_TK`-structure.
  The cited hypotheses of Theorem 2.13 (`TConvexQE`, `ResidualStep`, `ValuationalStep`) are
  carried wherever quantifier elimination or Corollary 2.15 is used.
- **The base `𝕊`.** "From here on let `𝕊` be a fixed small substructure of `𝕌`, which is a
  `TKVF`-model and is regarded as a part of the language." Lean: `S : (LTK L).Substructure M`. It is
  a model of `TKVF` by Section 2 (`TKVF.substructure_models`, decision D6). "Definable" means
  `(S : Set M).Definable (LTK L)`; the base stays visible in every statement.
- **Saturation.** "Small" and "by compactness" refer to the saturation of `𝕌`. Lean:
  `SaturatedExtension.IsSat (L := LTK L) M κ` with `κ` regular and `κ > max ℵ₀ (|S| + |L|)`, as in
  Section 2. Each item records whether saturation is used.
- **`L_TRV`-definable over `B`.** `RV` is not a sort of `L_TK`; it is the definable sort
  `VF^× / (1 + 𝔪)`, represented inside `VF` by `sn` (Notation 2.16 (d), `existsUnique_sn`). An
  `L_TRV`-definable set in `VF^n` with parameters `B ⊆ VF` is a set definable in the
  `T_convex`-reduct `(VF, 𝒪)` over `S ∪ B`, since `L_TRV` is a definitional expansion of the
  `T_convex`-reduct. Lean: `D.CDefOver B X := (↑S ∪ B : Set M).Definable (convexLanguage L) X`
  (in `convexStructure D.valuationSubring L`), the based version of Section 2's `CDef`.
- **`KΔ(𝔭)`.** For an `RV`-polydisc `𝔭` with `lg`-data `w`, `KΔ(𝔭)` is `KΔ(S ∪ {w})` in the sense
  of Notation 2.16: Section 2's `KΔrel (S ∪ range w)`, built from `dclK`.

## Unnumbered paragraph before Convention 3.1: `RV`-polydiscs, `RV`-pullbacks, `RV`-hulls

- **Statement.** The translation `sn(A) = {(a, sn(t)) : (a, t) ∈ A} ⊆ VF^n × KΔ^m`. A set in `VF^n`
  is an `RV`-polydisc if it is `sn(𝔭)` for an `RV`-polydisc `𝔭 ⊆ VF^m × RV^{n-m}` in the sense of
  [Yin I, Definition 2.32]; it is an `RV`-pullback if `rv⁻¹(t) ∩ A` is an `RV`-polydisc for every
  `t ∈ rv(A)`. The `RV`-hull `RVH(A)` is the intersection of all `RV`-pullbacks containing `A`, and it
  is an `RV`-pullback. The `RV`-hull of an `RV`-pullback is itself; the `RV`-hull of a set in `KΔ`
  is itself. A set `rv⁻¹(t)` contains more than one `RV`-polydisc.
- **Lean.** The representation below uses `lg` in place of `rv`: `rv x = rv y ↔ lg x = lg y`
  (Section 2, `abs_vv_lg_div_sub_one_lt`, `lg_eq_iff`), so the `rv`-fibers are the `lg`-fibers.
  - `rvPolydisc (w : Fin n → M) (F : Set (Fin n)) : Set (Fin n → M) :=
    {x | ∀ i, D.lg (x i) = w i ∧ (i ∈ F → x i = w i)}`, for `w` in `KΔ^n` and `F` containing every
    `i` with `w i = 0`. The coordinates in `F` are frozen at `w i = sn(t_i)`; they are the
    `KΔ`-coordinates of the polydisc.
  - `IsRVPolydisc P`, `IsRVPullback A : ∀ x ∈ A, ∃ F, A ∩ lgFiber x = rvPolydisc (lg ∘ x) F`.
  - `rvHull A := ⋂₀ {B | A ⊆ B ∧ IsRVPullback B}`; `rvHull_eq` describes it fiber by fiber (the
    frozen coordinates of the fiber over `w` are those on which `A ∩ lg⁻¹(w)` is constant at `w`).
  - Claims: `isRVPullback_rvHull`, `rvHull_eq_self_iff`, `rvHull_of_subset_KΔ`, and an example
    showing that `lg⁻¹(w)` contains two `RV`-polydiscs when `w ≠ 0`.
- **Prerequisites:** `lg`, `KΔ`, `sn` (Section 2, **import**); the rest **bridge**.
- Saturation: not used.

## Convention 3.1 · regularization

- **Statement.** `can : A → can(A) = {(a, lg(a)) | a ∈ A} ⊆ VF^n × KΔ^n`, tacitly substituted for
  `A`.
- **Lean.** Sets carry their `KΔ`-coordinates as ordinary coordinates (frozen in every polydisc).
  Regularization appends `lg` of the coordinate that a centripetal transformation moves
  (`can1 i : (Fin n → M) → (Fin (n + 1) → M)`). Appending `lg` of the coordinates that do not move
  adds coordinates determined by the others; it changes no fiber over `lg`-data and no statement
  below. This is a choice of representation, recorded for the author.
- **Prerequisites:** **bridge**.

## Unnumbered sentence: `L_TRV`-definable special bijections

- **Statement.** A special bijection in the sense of [Yin I, Definition 5.2] is an
  `L_TRV`-definable special bijection.
- **Lean.** Only those of length at most `1` on a single `RV`-polydisc are needed, in Definition
  3.2. On `𝔭 = 𝔭' × a`, `𝔭' = rv⁻¹(t)`, such a map is the identity or the centripetal
  transformation `x ↦ (x_i - λ(x_{≠i}), x_{≠i}, lg x_i)` with focus `λ : pr_{≠i}(𝔭) → VF` whose
  graph lies in `𝔭`; its locus is all of `𝔭`, since `RVH(𝔭' × a) = 𝔭' × a` is a single polydisc of
  [Yin I]. `IsLocalCentripetal B 𝔭 i λ` adds the definability: the graph of `λ` is `CDefOver B`.

## Definition 3.2 · special bijections

- **Statement.** A definable bijection `T : A → A^♯` is a special bijection on `A` of length `1` if,
  for each `RV`-polydisc `𝔭 = 𝔭' × a ⊆ RVH(A)` with `𝔭' = rv⁻¹(t)`, `t ∈ RV_0^k`, `a ∈ KΔ^m`
  (tuples; frozen coordinates count among the `KΔ`-coordinates `a`), there is a
  `KΔ(𝔭)`-`L_TRV`-definable special bijection `T_𝔭 : 𝔭' × a → 𝔭'^♯ × a` of length at most `1` with
  `T ↾ (𝔭 ∩ A) = T_𝔭 ↾ (𝔭 ∩ A)`; all `T_𝔭` of length `1` target the same coordinate, which is not
  frozen in `𝔭`. The locus `C ⊆ RVH(A)` is the union of the `𝔭` with `T_𝔭` of length `1`; the focus
  map is `λ = ⋃_𝔭 λ_𝔭 ↾ (𝔭 ∩ A)_{>1}`. A special bijection of length `n` is a composition of `n`
  special bijections of length `1`, its components.
- **Lean.**
  - `structure Component (A : Set (Fin n → M))`: the targeted coordinate `i`, the locus `C` (a union
    of polydiscs of `rvHull A` in which `i` is not frozen), the focus `λ : (Fin n → M) → M`
    (depending only on `x_{≠i}`, with `lg (λ x) = lg (x i)` on `C`), and the two definability
    conditions: the map is definable over `S` (in `L_TK`), and on each polydisc `𝔭 ⊆ rvHull A` the
    focus is `CDefOver (KΔ(𝔭))`. `Component.toFun : (Fin n → M) → (Fin (n + 1) → M)`, the
    centripetal transformation on `C ∩ A`, the identity elsewhere, followed by regularization.
  - `inductive SpecialChain : (n : ℕ) → Set (Fin n → M) → Type`, a list of components, each on the
    image of the previous ones; `SpecialChain.toFun`, `SpecialChain.length`, `SpecialChain.target`
    (`A^♯`), and the components, loci and focus maps by index (used in Lemma 3.6 and Theorem 3.8).
  - Basic facts: `Component.injOn`, `SpecialChain.injOn`, the image of a polydisc of the locus
    (`(𝔭' - λ) × a`, an open polydisc around `0` in coordinate `i`, regularized).
- **Prerequisites:** the definitions above (**bridge**); `KΔrel`, `dclK` (Section 2, **import**).
- Saturation: not used.

### Unnumbered paragraph after Definition 3.2

Motivation (why `K`-partitions are not allowed in special bijections). No target.

## Remark 3.3 · special bijections and `RV`-hulls

- **Statement.** Let `T : A → A^♯` be a special bijection with components `T_i`.
  1. If `A` is an `RV`-pullback then so is `A^♯`.
  2. Each `T_i` is the restriction of a special bijection `R_i` on `RVH(dom T_i)`, extended by the
     identity outside `RVH(dom T_i)`, and the composition `R` is a special bijection
     `RVH(A) → R(RVH(A)) ⊇ RVH(A^♯)`.
  3. `KΔ(𝔮) ⊆ KΔ(𝔭)` whenever `𝔭 ⊆ R_i(𝔮)` (regularization keeps the earlier `lg`-data).
  4. For every `RV`-polydisc `𝔭 ⊆ RVH(A^♯)` and every `KΔ(𝔭)`-`L_TRV`-definable `B ⊆ 𝔭`, the set
     `R⁻¹(B) ⊆ RVH(A)` lies in one `RV`-polydisc and is `KΔ(𝔭)`-`L_TRV`-definable, and
     `R ↾ R⁻¹(B)` is a `KΔ(𝔭)`-`L_TRV`-definable special bijection.
- **Lean.** `remark_3_3_pullback`, `SpecialChain.extendHull` (with `extendHull_target_supset`),
  `KΔ_mono_of_subset_image`, `remark_3_3_preimage`.
- **Prerequisites:** Definition 3.2; the description of `rvHull` (above); Notation 2.16 (a),
  `notation_2_16_a` (Section 2, **import**, assumes `ValuationalStep`) for item 3. **plan**; items
  2 and 3 were added in the revision, **plan (hand)**.
- Saturation: not used.

## The complexity `μ` and top `ζ`-terms (paragraph before Lemma 3.4)

- **Statement.** `μ` is the nesting depth of `vv, ac, π, exp, log` (as in the proof of Lemma 2.18);
  `ζ` ranges over these five symbols; `ζ`-terms and top `ζ`-terms of a quantifier-free formula or
  term.
- **Lean.** On `(LTK L).Term α`: `zetaDepth` (`μ`), `IsZetaSubterm`, `topZetaTerms`. Section 2 inducts
  on terms instead of on `μ` (Lemma 2.18, Lemma 2.8); its term-level tools (`Part`,
  `Part.exists_ext_repT`, `zeta_eq_of_lg_eq`) are reused where they fit (**import**), and `μ` is
  defined here only if the inductions below need it (**bridge**).

## Lemma 3.4 · special bijections for a term

- **Statement.** Let `τ(X) : VF^n → VF` be a term, `𝔭 ⊆ VF^n` an `RV`-polydisc and `R : 𝔭 → A` a
  special bijection. Then there is a special bijection `T` on `A` such that `τ ∘ R⁻¹ ∘ T⁻¹` is
  `rv`-contractible.
- **Lean.** `lemma_3_4 (τ : (LTK L).Term (Fin n ⊕ Fin q)) (c : Fin q → S) (𝔭 polydisc, definable)
  (R : SpecialChain n 𝔭) : ∃ T : SpecialChain _ R.target, RvContractible (τ ∘ R⁻¹ ∘ T⁻¹) T.target`,
  where `RvContractible f X : ∀ x y ∈ X, lg ∘ x = lg ∘ y → lg (f x) = lg (f y)`. Parameters of `τ`
  come from `S`.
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
  - [Yin I, Corollary 5.6] relative to parameters (**cited**, a new named hypothesis
    `YinCor56`, or **import** through a bridge to generalized Euler; see REUSE.md, decision S1);
  - Remark 3.3 (**plan**); Remark 2.17, top terms (Section 2, **import**);
  - the gluing lemma (**infra**, below);
  - `vv`, `ac` constant on `rv`-fibers, and `π`, `exp`, `log` vanishing off `K` (Section 2,
    **import**: `zeta_eq_of_lg_eq` and the axioms).
- Saturation: used (compactness in steps 2–5).

## Corollary 3.5 · every definable set is a deformed `RV`-pullback

- **Statement.** For any definable `A ⊆ VF^n` there is a special bijection `T : A → A^♯` such that
  `A^♯` is an `RV`-pullback.
- **Lean.** `corollary_3_5 (hA : (S : Set M).Definable (LTK L) A) : ∃ T : SpecialChain n A,
  IsRVPullback T.target`. The proof constructs `T` on all of `VF^n` (or on an ambient polydisc)
  and restricts it; the stronger form `corollary_3_5_ambient` (the restriction to `A` and to its
  complement both have `RV`-pullback images) is stated separately, since Theorem 3.8 uses it
 .
- **Proof plan (the paper's).** A quantifier-free defining formula (Theorem 2.13, Section 2,
  **import**); Lemma 3.4 for its top `ζ`-terms; on each polydisc the formula becomes an `L_T`-formula
  with parameters in `KΔ(𝔭)` (Remark 2.17: `K` eliminated); convert to an `L_TRV`-formula with all
  `L_T`-terms under `rv` [Yin I, Convention 3.1] (**bridge**: for an ordered field, `f ≤ g` iff
  `rv(f - g) ≤ 0`); Lemma 3.4 for its top `L_T`-terms; then each `T⁻¹(𝔭)` lies in `A` or outside it.
- **Paragraph after the corollary.** "If `dim(A) = 0` then `A^♯` is a set in `KΔ`." Lean:
  `corollary_3_5_dim_zero`, with `dim` the dimension of Remark 2.21 (a). Needs that special
  bijections preserve `dim` and that an `RV`-pullback with a non-frozen coordinate has `dim ≥ 1`
  (**plan**; uses Section 2's `remark_2_21_a_saturated` and its cited hypotheses). The converse
  remark ("`A` is definably bijective to a set in `K` iff `dim A = 0`") is Remark 2.21 (c), left
  open by decision D7 of Section 2; it is not a target here.
- Saturation: used.

## Lemma 3.6 · comparison of two special bijections on an `RV`-disc

- **Statement.** Let `T`, `R` be special bijections on an `RV`-disc `𝔭 ⊆ VF`. Let `R_i` enumerate
  the components of `R`, `R̂_i = R_i ∘ ⋯ ∘ R_1`, `R̂_0 = id`, `λ_i` the focus map of `R_i`, and
  `A_i ⊆ 𝔭` the image of the graph of `λ_i` under `R̂_{i-1}⁻¹`. If `T(𝔭) ∖ T(A_i)` is an
  `RV`-pullback for every `i`, then `R ∘ T⁻¹` is `rv`-contractible.
- **Lean.** `lemma_3_6 (T R : SpecialChain 1 𝔭) (h : ∀ i, IsRVPullback (T.target ∖ T '' R.focusPre i)) :
  RvContractibleMap (R.toFun ∘ T⁻¹) T.target`.
- **Proof plan.** By contradiction, take the least `i` and an `RV`-polydisc `𝔮 ⊆ T(𝔭)` with
  `(rv ∘ R̂_i ∘ T⁻¹)(𝔮)` a singleton and `(rv ∘ R̂_{i+1} ∘ T⁻¹)(𝔮)` not. Then
  `(R̂_i ∘ T⁻¹)(𝔮) = 𝔞 × a` is an open polydisc; since `rv` is constant on `𝔞 - c` for `c ∉ 𝔞`,
  `λ_{i+1}` meets it, so `T(A_{i+1}) ∩ 𝔮 ≠ ∅`. The paper concludes from "`T(A_{i+1})` has dimension
  `0`" that `𝔮 ∖ T(A_{i+1})` is neither `𝔮`, nor a point, nor empty. In Lean the same follows
  without dimension theory: `λ_{i+1}` is a function of the `KΔ`-coordinates, which are constant on
  `𝔞 × a`, so `T(A_{i+1}) ∩ 𝔮` is a single point, and an `RV`-disc minus one point is neither
  empty, nor a point, nor the disc. This is a detail of the proof, not a change of the statement.
- **Prerequisites:** Definition 3.2; the image of a polydisc under a component (**bridge**); the
  disc facts (**bridge**, elementary valuation theory on `SignedValuedData`).
- Saturation: not used.

### Paragraph after Lemma 3.6

- **Statement.** The hypothesis means that every point of `T(A_i)` is by itself the trace of `T(𝔭)`
  on its `rv`-fiber; then `T(A_i)` is an `RV`-pullback (in `KΔ`); requiring only that `T(A_i)` be a
  set in `KΔ` is not enough.
- **Lean.** `isRVPullback_diff_iff` (the reformulation), and an example for the last sentence.
  **bridge**.

## Lemma 3.7 · special bijections for a definable function

- **Statement.** Lemma 3.4 holds for a definable function `τ : VF^n → VF` in place of a term.
- **Lean.** `lemma_3_7 (hτ : definable over S) (R : SpecialChain n 𝔭) : ∃ T, RvContractible (τ ∘ R⁻¹ ∘ T⁻¹) T.target`.
- **Proof plan (the paper's).** Corollary 2.15 (Section 2, **import**:
  `terms_cover_params_TKVF`) gives a partition `B_i` of `𝔭` with `τ = τ_i` on `B_i`; Remark 3.3 and
  Corollary 3.5 make each `(T ∘ R)(B_i)` an `RV`-pullback; Lemma 3.4 for the `τ_i`.
- Note: `terms_cover_params_TKVF` gives the terms; the pieces `B_i` are then defined by
  `τ = τ_i` (first index that works), definable over `S`. **plan**.
- Saturation: used (through Lemma 3.4 and Corollary 3.5).

## Theorem 3.8 · special bijections uniform in `KΔ`-parameters

- **Statement.** Let `τ : VF^n × KΔ^m → VF` be definable, `𝔭 ⊆ VF^n` an `RV`-polydisc and
  `R : 𝔭 → A` a special bijection. Then there is a special bijection `T` on `A` such that, for every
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
    `RV`-pullbacks; hence every point of `T(ran λ)` is by itself the trace of `T(A)` on its
    `rv`-fiber, and Lemma 3.6 applies to `T` and every `T_c`.
  - *Inductive step.* On one polydisc `rv⁻¹(t)`; for each `a ∈ 𝔭_1`, the inductive hypothesis over
    the base `𝕊⟨a⟩` gives an `a`-definable `R_a` on `𝔭_{>1}`. By compactness: `ψ` defining the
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
     polydisc by Notation 2.16 (a), as Definition 3.2 requires (**plan (hand)**).
- **Prerequisites:**
  - [Yin I, Definition 3.23, Lemma 3.24], relative to parameters (**cited**, `YinLemma324`, or
    **import** through a bridge; see REUSE.md, decision S1);
  - the argument of [Yin I, Lemma 5.10] (**plan**: it is reproduced here, since its definability
    clause is new);
  - Lemma 2.18 with its parameter base visible (Section 2's `lemma_2_18` states the definability of
    `p` over all of `VF`; Section 3 needs it over the parameters `c` of the formula. See REUSE.md,
    decision S4);
  - Notation 2.16 (a) (`notation_2_16_a`, **import**).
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

## Summary of cited inputs (named hypotheses, proposed)

| Source | Use | Lean (proposed) |
| --- | --- | --- |
| Yin I, Corollary 5.6, applied in the `T_convex`-reduct over parameters (a `TCVF`-model with `Γ` of the base nontrivial) | Lemma 3.4, hence everything after it | `YinCor56` (stated in `Cited`; decision S1) |
| Yin I, Definition 3.23 and Lemma 3.24 (finite partition into pieces with the disc-to-disc property), in the `T_convex`-reduct over parameters | Lemma 3.9 | `YinLemma324` (stated in `Dtdp`; decision S1) |
| The cited hypotheses of Theorem 2.13 (`TConvexQE`, `ResidualStep`, `ValuationalStep`) | quantifier elimination, Corollary 2.15, Lemma 2.18 | Section 2 |
| `TermContinuity`, a cited hypothesis of Remark 2.21 (a) | Theorem 3.8 (statement (*) of Section 2) and the paragraph after Corollary 3.5 | Section 2 |
| `VFDimRankBound`, a cited hypothesis of Remark 2.21 (a) | only the paragraph after Corollary 3.5 | Section 2 |

Yin I, Theorem 5.5 is not used: the corrected manuscript replaced it by Corollary 5.6. Yin I, Lemma 5.10 is not
cited as a result: its argument is reproduced in Lemma 3.9, because Definition 3.2 adds a
definability requirement on the foci.
