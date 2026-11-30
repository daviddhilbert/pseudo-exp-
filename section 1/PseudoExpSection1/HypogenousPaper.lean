module

public import PseudoExpSection1.Hypogenous

/-!
# S7: the paper's definition of a hypogenous theory

The paper calls an `L_T`-theory `T` hypogenous when it is complete, polynomially bounded and
o-minimal, extends `T_an`, has `ℝ` as a model, is universally axiomatized and has QE. Here `T_an`
is read in `L_an^D = L_an((-)^{-1}, (ⁿ√-)_n)`, and `L_T` contains it through a language map
`incl : L_an^D →ᴸ L_T`; the order and the field operations of `L_T` are those of `L_an^D`
(`inclTerms`).

* `HypogenousPaper T`: the paper's definition.
* `HypogenousPaper.orderedField`: every model of such a `T` is an ordered field through `inclTerms`
  (from `T ⊇ T_an` and M1, with no citation).
* `HypogenousPaper.toHypogenous`: with the data that Section 2 adds (the language is functional,
  and the field of exponents `ℚ` with its power formulas), it gives Section 2's `Hypogenous T ℚ`.
  The field of exponents is `ℚ` (decision S3 of the author).
* `hypogenousPaper_TanD`: the intended `T` satisfies the paper's definition (from `DMMFacts`).
-/

@[expose] public section

noncomputable section

namespace PseudoExp.Section1

open FirstOrder FirstOrder.Language GeneralizedEuler.Section2 PseudoExp.Section2

universe u v w

variable {L : Language.{u, v}}

/-- The ordered-field terms of `L` given by a language map `L_an^D →ᴸ L`. -/
def inclTerms (ι : LanD →ᴸ L) : OrderedFieldTerms L where
  zero := ι.onTerm termsD.zero
  sub := ι.onTerm termsD.sub
  mul := ι.onTerm termsD.mul
  inv := ι.onTerm termsD.inv
  one := ι.onTerm termsD.one
  le := ι.onRelation termsD.le

theorem inclTerms_id : inclTerms (LHom.id LanD) = termsD := by
  simp only [inclTerms, LHom.id_onTerm, id]
  rfl

/-- **S7. The paper's definition of a hypogenous theory.** `T` is complete, universally
axiomatized, has QE, extends `T_an` (in `L_an^D`, through `incl`), has `ℝ` (as an expansion of
`ℝ_an^D`) as a model, and its models are o-minimal and polynomially bounded for the order and
field operations of `L_an^D`. -/
structure HypogenousPaper (T : L.Theory) where
  incl : LanD →ᴸ L
  extends_Tan : ∀ φ ∈ LanD.completeTheory ℝ, T ⊨ᵇ incl.onSentence φ
  real_model : ∃ S : L.Structure ℝ, @LHom.IsExpansionOn _ _ incl ℝ realLanD S ∧
    @Theory.Model L ℝ S T
  complete : T.IsComplete
  universal : T.IsUniversal
  qe : EliminatesQuantifiers T
  ominimal : IsOMinimalOrderedFieldTheory.{u, v, w} T (inclTerms incl)
  polynomiallyBounded : IsPolynomiallyBoundedTheory.{u, v, w} T (inclTerms incl)

variable {T : L.Theory}

/-- Every model of a hypogenous `T` (in the paper's sense) is an ordered field through the terms of
`L_an^D`. -/
theorem HypogenousPaper.orderedField (P : HypogenousPaper.{u, v, w} T) (M : Type w)
    [L.Structure M] [M ⊨ T] : HasOrderedFieldStructure (inclTerms P.incl) M := by
  let _ : LanD.Structure M := P.incl.reduct M
  have : P.incl.IsExpansionOn M := LHom.isExpansionOn_reduct _ _
  have : Nonempty M := ⟨(P.incl.onTerm termsD.zero).realize (Empty.elim : Empty → M)⟩
  have : M ⊨ TanD := ⟨fun φ hφ =>
    (P.incl.realize_onSentence (M := M) φ).mp
      ((P.extends_Tan φ (Language.mem_completeTheory.mpr hφ.1)).realize_sentence M)⟩
  obtain ⟨fi, oi, hsor, hint⟩ := hasOrderedFieldStructure_TanD M
  refine ⟨fi, oi, hsor, ?_⟩
  exact
    { zero := by
        change (P.incl.onTerm termsD.zero).realize _ = _
        rw [LHom.realize_onTerm]; exact hint.zero
      sub := fun x => by
        change (P.incl.onTerm termsD.sub).realize _ = _
        rw [LHom.realize_onTerm]; exact hint.sub x
      mul := fun x => by
        change (P.incl.onTerm termsD.mul).realize _ = _
        rw [LHom.realize_onTerm]; exact hint.mul x
      inv := fun x => by
        change (P.incl.onTerm termsD.inv).realize _ = _
        rw [LHom.realize_onTerm]; exact hint.inv x
      one := by
        change (P.incl.onTerm termsD.one).realize _ = _
        rw [LHom.realize_onTerm]; exact hint.one
      le := fun x => by
        change Structure.RelMap (P.incl.onRelation termsD.le) x ↔ _
        rw [LHom.map_onRelation]; exact hint.le x }

/-- **S7.** The paper's definition, with the data that Section 2 adds, gives Section 2's
`Hypogenous T ℚ`: the language is functional, and `ℚ` is the field of exponents, with formulas
defining the power functions. The field of exponents is `ℚ` (decision S3 of the author). -/
def HypogenousPaper.toHypogenous (P : HypogenousPaper.{u, v, 0} T)
    (functional : ∀ n (r : L.Relations n), ∃ h : n = 2, h ▸ r = (inclTerms P.incl).le)
    (graph : ℚ → L.Formula (Fin 2))
    (powers : ∀ (M : Type) [Field M] [LinearOrder M] [IsStrictOrderedRing M] [L.Structure M]
      [M ⊨ T], InterpretsOrderedFieldTerms (A := M) (inclTerms P.incl) →
        Nonempty (NamedFieldPowers M graph))
    (exponents_full : ∀ (M : Type) [Field M] [LinearOrder M] [IsStrictOrderedRing M]
      [L.Structure M] [M ⊨ T], InterpretsOrderedFieldTerms (A := M) (inclTerms P.incl) →
      ∀ g : PositiveField M →* PositiveField M, (∅ : Set M).Definable₂ L (powerGraph g) →
        ∃ e : ℚ, ∀ x : PositiveField M, (graph e).Realize ![(x : M), (g x : M)]) :
    Hypogenous T ℚ where
  terms := inclTerms P.incl
  functional := functional
  orderedField := P.orderedField
  complete := P.complete
  universal := P.universal
  qe := P.qe
  ominimal := P.ominimal
  polynomiallyBounded := P.polynomiallyBounded
  graph := graph
  powers := powers
  exponents_full := exponents_full

/-- **S7.** The intended `T`, the universal part of `Th(ℝ_an^D)`, is hypogenous in the paper's
sense, with `incl` the identity. -/
def hypogenousPaper_TanD (h : DMMFacts) : HypogenousPaper.{0, 0, 0} TanD where
  incl := LHom.id LanD
  extends_Tan φ hφ := by
    rw [LHom.onSentence, LHom.onFormula, LHom.id_onBoundedFormula]
    exact h.universal_Tan φ hφ
  real_model := ⟨realLanD, inferInstance, model_univTheory LanD ℝ⟩
  complete := (hypogenous_TanD h).complete
  universal := (hypogenous_TanD h).universal
  qe := (hypogenous_TanD h).qe
  ominimal := by rw [inclTerms_id]; exact (hypogenous_TanD h).ominimal
  polynomiallyBounded := by rw [inclTerms_id]; exact (hypogenous_TanD h).polynomiallyBounded

end PseudoExp.Section1
