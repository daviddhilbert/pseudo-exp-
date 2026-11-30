module

public import PseudoExpSection2.QEFinalStage
public import PseudoExpSection2.PowerRemarks
public import Section2.PaperTCVFBridge
public import Section2.PaperTCVFConverse

/-!
# The `L_TΓ`-theory `TCVF` and its unique expansion to `L_{T RV}`

The setting paragraph of Section 2: there is an `L_TΓ`-theory such that every model of it expands
in a unique way, up to isomorphism, to a model of `TCVF` in `L_{T RV}` [Yin I, Definition 2.7]; the
paper calls this theory `TCVF` as well.

* **The `L_TΓ`-models** (`TCVFΓModel`). A model of `T`, with the ordered field given by the terms
  of `L_T`, and a `T`-convex valuation ring `O` with a nontrivial valuation. The signed valuation
  `vv : VF → Γ₀` of the paper is determined by `O`, up to isomorphism of `Γ`, so the model is
  presented by `O`. These are the proper `T`-convex pairs, the models of `T_convex`
  [van den Dries–Lewenberg 1995], which is first-order in the language of `O`. The reading is
  semantic: `TCVFΓModel` has no sort `Γ` and is not given by sentences of a two-sorted `L_TΓ`, and
  its link with the `L_TΓ`-part of `TCVF^♭` (`TCVFflat`) is not formalized.
* **The models of `TCVF`** are generalized Euler's `TCVFAxioms` (Yin I, Definition 2.7, axioms
  (Ax. 1)–(Ax. 10)). An expansion of `(K, O)` is such a model on the sorts `K` and `R`, for some
  ordered group with zero `R`, with valuation ring `O` (`PresentedSort K R`).
* **The order on `E`** (`PowersMatchOrder`). The axioms of `TCVF` use the order of the field of
  exponents `E` only through `0 < e`: for `e > 0`, `P_e` preserves strict order on `RV⁺`. That
  order must agree with the powers: `e > 0` exactly when `x ^ e > 1` for `x > 1`. Then the powers
  with positive exponent are strictly increasing (`strictMono_pow_of_powersMatchOrder`), by the
  o-minimality of `T` (`pw_strictMonoOn_or_strictAntiOn`), with no cited input.
* **Existence** (`exists_canonical_TCVF`): when the order on `E` agrees with the powers, the
  canonical expansion of `(K, O)` on `(K, RV₀ O)`, built from van den Dries–Lewenberg's residue
  structure and the named powers, is a model of `TCVFAxioms` with valuation ring `O`.
* **Uniqueness** (`tcvf_expansion_unique`, `tcvf_expansions_iso`): every expansion is isomorphic to
  the canonical one by a map that is the identity on `VF`; so any two are. Uniqueness holds for
  any order on `E`. A canonical model that satisfies `TCVF` is determined by its field, order,
  `L_T`-structure and valuation ring (`canonicalQEModel_eq`): the residue structure by generalized
  Euler's
  `residueStructure_eq_of_continuousPresentation`, the named powers by their defining formulas,
  and the powers on `RV₀` by their agreement with them.

The proofs apply generalized Euler's `TCVFAxioms.exists_canonicalQEModel` (`PaperTCVFBridge`) and
`CanonicalQEModel.tcvfAxioms_of_satisfiesTCVF` (`PaperTCVFConverse`). Their inputs that are not
already part of the setting are taken as the cited hypothesis `TCVFExpansionInputs`, approved by
the author on 30 November 2026. That every proper `T`-convex pair is a model of `T_convex` is part
of `TConvexQE`, and that order is the only relation symbol of `L_T` is `Hypogenous.functional`.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u c

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E]

/-- The models of the `L_TΓ`-theory `TCVF`: a model `K` of `T`, with the ordered field given by the
terms of `L_T`, and a `T`-convex valuation ring `O` with a nontrivial valuation (a proper
`T`-convex pair). -/
structure TCVFΓModel (hT : Hypogenous T E) (K : Type u) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [L.Structure K] (O : ValuationSubring K) : Prop where
  models : K ⊨ T
  orderedTerms : InterpretsOrderedFieldTerms (A := K) hT.terms
  tConvex : letI := Preorder.topology K; IsTConvex L O
  proper : O.valuation.IsNontrivial

/-- Cited inputs of the expansion to `TCVF` (approved by the author, 30 November 2026), as
generalized Euler states them:
* `presentation`: the function symbols of `L_T` have definitions, uniform in the models of `T`,
  from function symbols that are continuous in every model (Yin I, Remark 2.3);
* `residueModel`: the residue field of a proper `T`-convex pair is a model of `T`, with the
  continuous functions matching and residue sections (van den Dries–Lewenberg 1995, Theorem 2.12
  and Remark 2.16);
* `powers`: the named power functions of a model of `T` are continuous (van den Dries 1998, the
  monotonicity theorem).

Generalized Euler also takes, as an input, that the powers with positive exponent are strictly
increasing. Here that is proved from the agreement of the order on `E` with the powers
(`strictMono_pow_of_powersMatchOrder`). -/
structure TCVFExpansionInputs (hT : Hypogenous T E) (G : ℕ → Type c) : Prop where
  presentation : Nonempty (ContinuousFieldPresentation.{u, u, c, u} T hT.terms G)
  residueModel : ∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [L.Structure K] (O : ValuationSubring K),
    letI := Preorder.topology K
    ∀ ho : IsTConvex L O, InterpretsOrderedFieldTerms (A := K) hT.terms → K ⊨ T →
      O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T hT.terms O ho.isOrderConvex)
  powers : ∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K],
    letI := Preorder.topology K
    InterpretsOrderedFieldTerms (A := K) hT.terms → K ⊨ T → ∃ pow : NamedFieldPowers K hT.graph,
      ∀ e, Continuous (fun x : PositiveField K => (pow.pow e x : K))

/-- A valuation ring with a nontrivial valuation is proper. -/
theorem ne_top_of_valuation_isNontrivial {K : Type*} [Field K] {O : ValuationSubring K}
    (h : O.valuation.IsNontrivial) : O ≠ ⊤ := by
  rintro rfl
  obtain ⟨x, hx0, hx1⟩ := h
  have h1 : (⊤ : ValuationSubring K).valuation x ≤ 1 :=
    ((⊤ : ValuationSubring K).valuation_le_one_iff x).mpr trivial
  have h2 : (⊤ : ValuationSubring K).valuation x⁻¹ ≤ 1 :=
    ((⊤ : ValuationSubring K).valuation_le_one_iff x⁻¹).mpr trivial
  rw [map_inv₀] at h2
  have h3 := (inv_le_one₀ (zero_lt_iff.mpr hx0)).mp h2
  exact hx1 (le_antisymm h1 h3)

set_option linter.style.haveILetI false in
/-- A canonical model that satisfies `TCVF` is determined by its field, order, `L_T`-structure and
valuation ring: the residue structure is determined by the continuous presentation (generalized
Euler's `residueStructure_eq_of_continuousPresentation`), the named powers by their defining
formulas, and the powers on `RV₀` by their agreement with them. -/
theorem canonicalQEModel_eq {Tconvex : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
    {graph : E → L.Formula (Fin 2)} {G : ℕ → Type c}
    (presentation : ContinuousFieldPresentation.{u, u, c, u} T F G)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = F.le) {K : Type u}
    {d d' : CanonicalQEModel T Tconvex F graph K} (hd : d.satisfiesTCVF) (hd' : d'.satisfiesTCVF)
    (hf : d.field = d'.field) (ho : d.order = d'.order)
    (hl : d.languageStructure = d'.languageStructure)
    (hr : ∀ x : K, (letI := d.field; x ∈ d.ring) ↔ (letI := d'.field; x ∈ d'.ring)) :
    d = d' := by
  obtain ⟨f, o, or, ls, mo, ot, ring, cv, mv, rs, pw, rp⟩ := d
  obtain ⟨f', o', or', ls', mo', ot', ring', cv', mv', rs', pw', rp'⟩ := d'
  dsimp only at hf ho hl hr
  subst hf ho hl
  letI := f
  letI := o
  haveI := or
  letI := ls
  have hring : ring = ring' := ValuationSubring.ext _ _ hr
  subst hring
  obtain ⟨⟨-, hS, -, -, hm, -⟩, hSo, -⟩ := hd
  obtain ⟨⟨-, hS', -, -, hm', -⟩, hS'o, -⟩ := hd'
  have hrs : rs = rs' := residueStructure_eq_of_continuousPresentation presentation only ot mo ring
    cv rs rs' hS hS' hSo hS'o hm hm'
  subst hrs
  have hpw : pw = pw' := by
    obtain ⟨p, pd, -, -, -, -⟩ := pw
    obtain ⟨p', pd', -, -, -, -⟩ := pw'
    have hp : p = p' := by
      funext e
      ext x
      have h1 : (graph e).Realize ![(x : K), (p e x : K)] :=
        (pd e _).mpr (totalFieldPower_positive (p e) x)
      exact ((pd' e _).mp h1).symm.trans (totalFieldPower_positive (p' e) x)
    subst hp
    rfl
  subst hpw
  have hrp : rp = rp' := by
    obtain ⟨q, qa, qo, -⟩ := rp
    obtain ⟨q', qa', qo', -⟩ := rp'
    have hq : q = q' := by
      funext e t
      by_cases ht : IsPositiveRV ring t
      · obtain ⟨x, rfl⟩ := ht
        rw [qa e x, qa' e x]
      · rw [qo e t ht, qo' e t ht]
    subst hq
    rfl
  subst hrp
  rfl

variable [LinearOrder E]

/-- **The order on `E` agrees with the powers**: in every model of `T`, an exponent `e` is positive
exactly when `x ^ e > 1` for all `x > 1`. The axioms of `TCVF` use the order of `E` only through
`0 < e`, so this fixes everything they use. In the intended setting `E` is a subfield of the field
of exponents of `T`, which is a subfield of the models, with the order it inherits; there the
condition holds, since `x ^ e` has derivative `e` at `1`. -/
def PowersMatchOrder (hT : Hypogenous T E) : Prop :=
  ∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K],
    InterpretsOrderedFieldTerms (A := K) hT.terms → K ⊨ T →
    ∀ (g : NamedFieldPowers K hT.graph) (e : E), 0 < e ↔ ∀ x : K, 1 < x → 1 < pw g e x

/-- When the order on `E` agrees with the powers, the powers with positive exponent are strictly
increasing. By o-minimality each power with nonzero exponent is strictly monotone or strictly
antitone on `VF⁺` (`pw_strictMonoOn_or_strictAntiOn`), and `2 ^ e > 1 = 1 ^ e` rules out the
second. -/
theorem strictMono_pow_of_powersMatchOrder (hT : Hypogenous T E) (hE : PowersMatchOrder hT)
    (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K]
    (hF : InterpretsOrderedFieldTerms (A := K) hT.terms) (hK : K ⊨ T)
    (g : NamedFieldPowers K hT.graph) (e : E) (he : 0 < e) : StrictMono (g.pow e) := by
  have : K ⊨ T := hK
  have h2 : 1 < pw g e (2 : K) := (hE K hF hK g e).mp he 2 one_lt_two
  rcases pw_strictMonoOn_or_strictAntiOn hT hF g he.ne' with hm | ha
  · intro x y hxy
    show (g.pow e x : K) < g.pow e y
    rw [← pw_mk g e x.2, ← pw_mk g e y.2]
    exact hm x.2 y.2 hxy
  · exfalso
    have h21 := ha (show (1 : K) ∈ Set.Ioi 0 from one_pos)
      (show (2 : K) ∈ Set.Ioi 0 from two_pos) one_lt_two
    rw [pw_at_one] at h21
    exact lt_asymm h2 h21

set_option linter.style.haveILetI false in
/-- **The setting paragraph of Section 2, existence**: a model `(K, O)` of the `L_TΓ`-theory has an
expansion to a model of `TCVF`, its canonical expansion on `(K, RV₀ O)`: a canonical model with
the field, order and `L_T`-structure of `K` and valuation ring `O`, which satisfies `TCVF` and the
axioms of Yin I, Definition 2.7. Assumes `TConvexQE`, the cited `TCVFExpansionInputs`, and that the
order on `E` agrees with the powers. -/
theorem exists_canonical_TCVF (hT : Hypogenous T E) {Tconvex : (convexLanguage L).Theory}
    (hTc : TConvexQE hT Tconvex) {G : ℕ → Type c} (hin : TCVFExpansionInputs hT G)
    (hE : PowersMatchOrder hT) {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K]
    {O : ValuationSubring K} (hK : TCVFΓModel hT K O) :
    ∃ d : CanonicalQEModel T Tconvex hT.terms hT.graph K,
      d.field = ‹Field K› ∧ d.order = ‹LinearOrder K› ∧
      d.languageStructure = ‹L.Structure K› ∧ (∀ x : K, (letI := d.field; x ∈ d.ring) ↔ x ∈ O) ∧
      d.satisfiesTCVF ∧
      (letI := d.field
       letI := d.order
       letI := d.orderedRing
       letI := d.languageStructure
       letI := d.residueStructure
       letI : Field (CanonicalSort d.ring .vf) := d.field
       letI : LinearOrder (CanonicalSort d.ring .vf) := d.order
       letI : IsStrictOrderedRing (CanonicalSort d.ring .vf) := d.orderedRing
       letI : L.Structure (CanonicalSort d.ring .vf) := d.languageStructure
       letI : CommGroupWithZero (CanonicalSort d.ring .rv) :=
         (inferInstance : CommGroupWithZero (RV0 d.ring))
       letI : LinearOrder (CanonicalSort d.ring .rv) := rvLinearOrder d.ring d.convex
       TCVFAxioms T hT.terms hT.graph d.structureOn d.ring) := by
  letI := Preorder.topology K
  haveI : OrderTopology K := ⟨rfl⟩
  have hO : IsOrderConvex O := hK.tConvex.isOrderConvex
  obtain ⟨residue⟩ := hin.residueModel K O hK.tConvex hK.orderedTerms hK.models hK.proper
  obtain ⟨powers, hcont⟩ := hin.powers K hK.orderedTerms hK.models
  letI := residue.structureOn
  letI := residueLinearOrder O hO
  letI := Preorder.topology (Residue O)
  obtain ⟨rvPowers⟩ := exists_namedRVPowers_of_matching O hO hT.terms hK.orderedTerms powers hcont
    residue.matching
  have : K ⊨ T := hK.models
  have hv : @Theory.Model (convexLanguage L) K (convexStructure O L) Tconvex :=
    hTc.models K hK.orderedTerms O hK.tConvex (ne_top_of_valuation_isNontrivial hK.proper)
  let d : CanonicalQEModel T Tconvex hT.terms hT.graph K :=
    ⟨_, _, inferInstance, _, hK.models, hK.orderedTerms, O, hO, hv, residue.structureOn, powers,
      rvPowers⟩
  have hd : d.satisfiesTCVF := ⟨⟨hK.models, residue.models, hK.proper, hK.tConvex,
    residue.matching, fun e => ⟨rvPowers.agrees e, rvPowers.offPositive e⟩⟩, residue.order,
    residue.sections⟩
  exact ⟨d, rfl, rfl, rfl, fun _ => Iff.rfl, hd, d.tcvfAxioms_of_satisfiesTCVF hin.powers
    (strictMono_pow_of_powersMatchOrder hT hE) hd⟩

set_option linter.style.haveILetI false in
/-- **The setting paragraph of Section 2, uniqueness**: every expansion of a model `(K, O)` of the
`L_TΓ`-theory to a model of `TCVF` (on the sorts `K` and `R`, with valuation ring `O`) is isomorphic
to the canonical expansion, by a map that is the identity on `VF`. Assumes `TConvexQE` and the
cited `TCVFExpansionInputs`. -/
theorem tcvf_expansion_unique (hT : Hypogenous T E) {Tconvex : (convexLanguage L).Theory}
    (hTc : TConvexQE hT Tconvex) {G : ℕ → Type c} (hin : TCVFExpansionInputs hT G)
    {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K]
    {O : ValuationSubring K} (d : CanonicalQEModel T Tconvex hT.terms hT.graph K)
    (hdf : d.field = ‹Field K›) (hdo : d.order = ‹LinearOrder K›)
    (hdl : d.languageStructure = ‹L.Structure K›)
    (hdr : ∀ x : K, (letI := d.field; x ∈ d.ring) ↔ x ∈ O) (hd : d.satisfiesTCVF)
    {R : Type u} [CommGroupWithZero R] [LinearOrder R] (M : SortedStructure L E (PresentedSort K R))
    (hM : letI : Field (PresentedSort K R .vf) := ‹Field K›
      letI : LinearOrder (PresentedSort K R .vf) := ‹LinearOrder K›
      letI : IsStrictOrderedRing (PresentedSort K R .vf) := ‹IsStrictOrderedRing K›
      letI : L.Structure (PresentedSort K R .vf) := ‹L.Structure K›
      letI : CommGroupWithZero (PresentedSort K R .rv) := ‹CommGroupWithZero R›
      letI : LinearOrder (PresentedSort K R .rv) := ‹LinearOrder R›
      TCVFAxioms T hT.terms hT.graph M O) :
    ∃ e : SortedIsomorphism M d.structureOn, ∀ x : K, e.toEmbedding .vf x = x := by
  obtain ⟨presentation⟩ := hin.presentation
  letI : Field (PresentedSort K R .vf) := ‹Field K›
  letI : LinearOrder (PresentedSort K R .vf) := ‹LinearOrder K›
  letI : IsStrictOrderedRing (PresentedSort K R .vf) := ‹IsStrictOrderedRing K›
  letI : L.Structure (PresentedSort K R .vf) := ‹L.Structure K›
  letI : CommGroupWithZero (PresentedSort K R .rv) := ‹CommGroupWithZero R›
  letI : LinearOrder (PresentedSort K R .rv) := ‹LinearOrder R›
  have pairModels : ∀ (K' : Type u) [Field K'] [LinearOrder K'] [IsStrictOrderedRing K']
      [L.Structure K'] (O' : ValuationSubring K'),
      InterpretsOrderedFieldTerms (A := K') hT.terms → K' ⊨ T →
      (letI := Preorder.topology K'; IsTConvex L O') → O'.valuation.IsNontrivial →
      (letI := convexStructure O' L; K' ⊨ Tconvex) := by
    intro K' _ _ _ _ O' hF hTK hconv hnt
    letI := Preorder.topology K'
    haveI : OrderTopology K' := ⟨rfl⟩
    exact hTc.models K' hF O' hconv (ne_top_of_valuation_isNontrivial hnt)
  obtain ⟨d', hd', hf', ho', hl', hr', e, he, -⟩ := hM.exists_canonicalQEModel presentation
    (fun r => hT.functional _ r) hin.residueModel hin.powers pairModels
  have hdd : d' = d := canonicalQEModel_eq presentation (fun r => hT.functional _ r) hd' hd
    (hf'.trans hdf.symm) (ho'.trans hdo.symm) (hl'.trans hdl.symm)
    (fun x => (hr' x).trans (hdr x).symm)
  subst hdd
  exact ⟨e, he⟩

/-- Composition of sorted isomorphisms. -/
@[expose] def sortedIsoTrans {X Y Z : TCsort → Type*} {M : SortedStructure L E X}
    {N : SortedStructure L E Y} {P : SortedStructure L E Z} (f : SortedIsomorphism M N)
    (g : SortedIsomorphism N P) : SortedIsomorphism M P :=
  { toSortedEmbedding := g.toSortedEmbedding.comp f.toSortedEmbedding
    surjective := fun s => (g.surjective s).comp (f.surjective s) }

set_option linter.style.haveILetI false in
/-- **The setting paragraph of Section 2, uniqueness up to isomorphism**: two expansions of a model
`(K, O)` of the `L_TΓ`-theory to models of `TCVF` are isomorphic, by a map that is the identity on
`VF`. Assumes `TConvexQE` and the cited `TCVFExpansionInputs`; the canonical model compared with
both is the one generalized Euler builds from the first. -/
theorem tcvf_expansions_iso (hT : Hypogenous T E) {Tconvex : (convexLanguage L).Theory}
    (hTc : TConvexQE hT Tconvex) {G : ℕ → Type c} (hin : TCVFExpansionInputs hT G)
    {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K]
    {O : ValuationSubring K}
    {R₁ R₂ : Type u} [CommGroupWithZero R₁] [LinearOrder R₁] [CommGroupWithZero R₂]
    [LinearOrder R₂] (M₁ : SortedStructure L E (PresentedSort K R₁))
    (M₂ : SortedStructure L E (PresentedSort K R₂))
    (hM₁ : letI : Field (PresentedSort K R₁ .vf) := ‹Field K›
      letI : LinearOrder (PresentedSort K R₁ .vf) := ‹LinearOrder K›
      letI : IsStrictOrderedRing (PresentedSort K R₁ .vf) := ‹IsStrictOrderedRing K›
      letI : L.Structure (PresentedSort K R₁ .vf) := ‹L.Structure K›
      letI : CommGroupWithZero (PresentedSort K R₁ .rv) := ‹CommGroupWithZero R₁›
      letI : LinearOrder (PresentedSort K R₁ .rv) := ‹LinearOrder R₁›
      TCVFAxioms T hT.terms hT.graph M₁ O)
    (hM₂ : letI : Field (PresentedSort K R₂ .vf) := ‹Field K›
      letI : LinearOrder (PresentedSort K R₂ .vf) := ‹LinearOrder K›
      letI : IsStrictOrderedRing (PresentedSort K R₂ .vf) := ‹IsStrictOrderedRing K›
      letI : L.Structure (PresentedSort K R₂ .vf) := ‹L.Structure K›
      letI : CommGroupWithZero (PresentedSort K R₂ .rv) := ‹CommGroupWithZero R₂›
      letI : LinearOrder (PresentedSort K R₂ .rv) := ‹LinearOrder R₂›
      TCVFAxioms T hT.terms hT.graph M₂ O) :
    ∃ e : SortedIsomorphism M₁ M₂, ∀ x : K, e.toEmbedding .vf x = x := by
  obtain ⟨presentation⟩ := hin.presentation
  letI : Field (PresentedSort K R₁ .vf) := ‹Field K›
  letI : LinearOrder (PresentedSort K R₁ .vf) := ‹LinearOrder K›
  letI : IsStrictOrderedRing (PresentedSort K R₁ .vf) := ‹IsStrictOrderedRing K›
  letI : L.Structure (PresentedSort K R₁ .vf) := ‹L.Structure K›
  letI : CommGroupWithZero (PresentedSort K R₁ .rv) := ‹CommGroupWithZero R₁›
  letI : LinearOrder (PresentedSort K R₁ .rv) := ‹LinearOrder R₁›
  obtain ⟨d, hd, hdf, hdo, hdl, hdr, -⟩ := hM₁.exists_canonicalQEModel (Tconvex := Tconvex)
    presentation (fun r => hT.functional _ r) hin.residueModel hin.powers
    (fun K' _ _ _ _ O' hF hTK hconv hnt => by
      letI := Preorder.topology K'
      haveI : OrderTopology K' := ⟨rfl⟩
      exact hTc.models K' hF O' hconv (ne_top_of_valuation_isNontrivial hnt))
  obtain ⟨e₁, he₁⟩ := tcvf_expansion_unique hT hTc hin d hdf hdo hdl hdr hd M₁ hM₁
  obtain ⟨e₂, he₂⟩ := tcvf_expansion_unique hT hTc hin d hdf hdo hdl hdr hd M₂ hM₂
  have hsymm : ∀ y : K, e₂.symm.toEmbedding .vf y = y := by
    intro y
    have h1 : e₂.toEmbedding .vf (e₂.symm.toEmbedding .vf y) = y :=
      (Equiv.ofBijective (e₂.toEmbedding .vf) ⟨(e₂.toEmbedding .vf).injective,
        e₂.surjective .vf⟩).apply_symm_apply y
    rw [he₂] at h1
    exact h1
  refine ⟨sortedIsoTrans e₁ e₂.symm, fun x => ?_⟩
  show e₂.symm.toEmbedding .vf (e₁.toEmbedding .vf x) = x
  rw [he₁, hsymm]

end PseudoExp.Section2
