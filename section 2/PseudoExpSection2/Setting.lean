module

public import Section2.AdjunctionPowers
public import Section2.FieldCellTransfer
public import Section2.ValuedFieldFormulas

/-!
# The setting of Section 2: a hypogenous `T` and an epigenous `T_exp`

Section 2 of the paper fixes a hypogenous `L_T`-theory `T`, as described in Section 1, and the
epigenous theory `T_exp` of `(ℝ, exp, log)`, where `ℝ` is viewed as a `T`-model. It also assumes
that `L_T` is a functional language.

Following decisions D1 and D2 (see `REUSE.md`), this file records exactly the properties of `T`
and `T_exp` that Section 2 uses:

* `Hypogenous T E` gives the ordered-field terms, the functional language, completeness,
  universality, quantifier elimination, o-minimality, polynomial boundedness, and the field of
  exponents `E` with parameter-free formulas for the power functions.
* `Epigenous T Texp` says that `Texp` is a complete, universal, o-minimal theory with QE in
  `L_exp = L_T + {exp, log}` that extends `T`, and whose models interpret `exp` as an
  ordered-group isomorphism `(M, +) → (M⁺, ·)` with inverse `log` on `M⁺` and `log x = 0` for
  `x ≤ 0`. The paper leaves the value of `log` off `M⁺` open; the choice affects no result.

Universality is Mathlib's `Theory.IsUniversal`, which is syntactic: every sentence of `T`, and of
`T_exp`, is universal. So `T` and `T_exp` are read as universal axiomatizations that decide every
sentence, not as the sets of all sentences true in a model, which contain `∃ x, x = x`. In the
paper's example they are the universal parts of `Th(ℝ_an^D)` and `Th(ℝ_an^D, exp, log)` (the
author's approval of 30 November 2026, Section 1's decision S1).

The clauses of the definition of a hypogenous theory that Section 2 never uses are that `T`
extends `T_an` and that `ℝ` is a model of `T`. Section 1 states the paper's definition
(`HypogenousPaper`) and shows that, with the data Section 2 adds (the language is functional, and
the field of exponents `ℚ` with its power formulas), it gives `Hypogenous T ℚ`
(`HypogenousPaper.toHypogenous`). So every theorem stated for `Hypogenous` holds for a hypogenous
theory in the sense of the paper, read as a universal axiomatization, with field of exponents
`ℚ`.

The interface reuses generalized Euler's `OrderedFieldTerms`, `EliminatesQuantifiers`,
`IsOMinimal` and `NamedFieldPowers`.

O-minimality and polynomial boundedness are asked of the models of `T` whose field and order are
the ones that the terms of `L_T` define (`InterpretsOrderedFieldTerms`), as in the other
quantifications over models below. Generalized Euler's `IsOMinimalFieldTheory`, as corrected in its
release v1.0.2 (and so in v1.0.4, the pinned revision), also ties the order to the language, but
it asks for o-minimality under every family of ordered-field terms of `L`. It implies
`IsOMinimalOrderedFieldTheory T F` for each `F`
(`isOMinimalOrderedFieldTheory_of_isOMinimalFieldTheory`, in `KModel`). Before that release it put
any field and order on the carrier of a model, unrelated to `L`, and no theory with a model that is
an ordered field through terms of `L` satisfied it: move the `L`-structure along a permutation of
the carrier that is not monotone, and keep the field and the order.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language GeneralizedEuler.Section2

universe u v w

variable {L : Language.{u, v}}

/-- Polynomial boundedness: every definable unary function of a model, with the ordered field
given by the terms `F`, is eventually bounded by a power `x ^ n` with `n ∈ ℕ`. -/
@[expose] def IsPolynomiallyBoundedTheory (T : L.Theory) (F : OrderedFieldTerms L) : Prop :=
  ∀ (M : Type w) [Field M] [LinearOrder M] [IsStrictOrderedRing M] [L.Structure M] [M ⊨ T],
    InterpretsOrderedFieldTerms (A := M) F →
    ∀ f : M → M, (Set.univ : Set M).Definable₂ L (fieldGraph Set.univ f) →
      ∃ n : ℕ, ∃ b : M, ∀ x : M, b < x → |f x| ≤ x ^ n

/-- O-minimality of the models of `T`, each with the ordered field given by the terms `F`. -/
@[expose] def IsOMinimalOrderedFieldTheory (T : L.Theory) (F : OrderedFieldTerms L) : Prop :=
  ∀ (A : Type w) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A] [A ⊨ T],
    InterpretsOrderedFieldTerms (A := A) F → IsOMinimal (K := A) L

/-- The ordered field structure that the terms of `F` induce on a model. This is part of
the data of a model of an ordered-field theory. -/
@[expose] def HasOrderedFieldStructure (F : OrderedFieldTerms L) (M : Type w) [L.Structure M] : Prop :=
  ∃ (instField : Field M) (instOrder : LinearOrder M),
    @IsStrictOrderedRing M _ _ ∧ @InterpretsOrderedFieldTerms L M instField instOrder _ F

/-- Decision D1: the properties of a hypogenous `L`-theory `T` that Section 2 uses.

`E` is the field of exponents of `T`, and `graph e` defines the power function `x ↦ x ^ e` on
positive elements. The field `exponents_full` says that `E` contains every exponent: each
power function definable without parameters in a model of `T` is one of the `graph e`. -/
structure Hypogenous (T : L.Theory) (E : Type w) [Field E] where
  /-- The ordered-field operations of `L` as terms, with `≤` the one relation. -/
  terms : OrderedFieldTerms L
  /-- The language is functional: its only relation symbol is the order. -/
  functional : ∀ n (r : L.Relations n), ∃ h : n = 2, h ▸ r = terms.le
  /-- Every model of `T` is an ordered field through `terms`. -/
  orderedField : ∀ (M : Type w) [L.Structure M] [M ⊨ T], HasOrderedFieldStructure terms M
  complete : T.IsComplete
  universal : T.IsUniversal
  qe : EliminatesQuantifiers T
  /-- Every model of `T` is o-minimal, with the ordered field given by `terms`. -/
  ominimal : IsOMinimalOrderedFieldTheory.{u, v, w} T terms
  /-- Every model of `T` is polynomially bounded, with the ordered field given by `terms`. -/
  polynomiallyBounded : IsPolynomiallyBoundedTheory.{u, v, w} T terms
  /-- The parameter-free formulas of the power functions. -/
  graph : E → L.Formula (Fin 2)
  /-- In every model of `T` the formulas `graph e` define power functions with the scalar
  laws. -/
  powers : ∀ (M : Type w) [Field M] [LinearOrder M] [IsStrictOrderedRing M] [L.Structure M]
    [M ⊨ T], InterpretsOrderedFieldTerms (A := M) terms → Nonempty (NamedFieldPowers M graph)
  /-- `E` is the whole field of exponents. -/
  exponents_full : ∀ (M : Type w) [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    [L.Structure M] [M ⊨ T], InterpretsOrderedFieldTerms (A := M) terms →
    ∀ g : PositiveField M →* PositiveField M, (∅ : Set M).Definable₂ L (powerGraph g) →
      ∃ e : E, ∀ x : PositiveField M, (graph e).Realize ![(x : M), (g x : M)]

/-- The two function symbols `exp`, `log`. -/
inductive ExpLogFunctions : ℕ → Type
  | exp : ExpLogFunctions 1
  | log : ExpLogFunctions 1

/-- The language with the two unary function symbols `exp`, `log` and no relations. -/
@[expose] def expLogLanguage : Language.{0, 0} := ⟨ExpLogFunctions, fun _ => Empty⟩

/-- `L_exp = L_T + {exp, log}`. -/
abbrev Lexp (L : Language.{u, v}) : Language := L.sum expLogLanguage

/-- The interpretation of `exp` in an `L_exp`-structure. -/
noncomputable def expMap {M : Type w} [(Lexp L).Structure M] (x : M) : M :=
  Structure.funMap (L := Lexp L) (Sum.inr ExpLogFunctions.exp) ![x]

/-- The interpretation of `log` in an `L_exp`-structure. -/
noncomputable def logMap {M : Type w} [(Lexp L).Structure M] (x : M) : M :=
  Structure.funMap (L := Lexp L) (Sum.inr ExpLogFunctions.log) ![x]

/-- The laws of `exp` and `log` in a model of `T_exp`. -/
structure ExpLogLaws (M : Type w) [Field M] [LinearOrder M] [(Lexp L).Structure M] : Prop where
  exp_pos : ∀ x : M, 0 < expMap (L := L) x
  exp_add : ∀ x y : M, expMap (L := L) (x + y) = expMap (L := L) x * expMap (L := L) y
  exp_strictMono : StrictMono (expMap (L := L) (M := M))
  exp_surj : ∀ y : M, 0 < y → ∃ x, expMap (L := L) x = y
  log_exp : ∀ x : M, logMap (L := L) (expMap (L := L) x) = x
  log_of_nonpos : ∀ x : M, x ≤ 0 → logMap (L := L) x = 0

/-- Decision D2: the properties of the epigenous theory `T_exp` that Section 2 uses. -/
structure Epigenous (T : L.Theory) (Texp : (Lexp L).Theory) (F : OrderedFieldTerms L) where
  extends_T : (LHom.sumInl : L →ᴸ Lexp L).onTheory T ⊆ Texp
  complete : Texp.IsComplete
  universal : Texp.IsUniversal
  qe : EliminatesQuantifiers Texp
  /-- Every model of `Texp` is o-minimal, with the ordered field given by `F`. -/
  ominimal : ∀ (A : Type w) [Field A] [LinearOrder A] [IsStrictOrderedRing A]
    [(Lexp L).Structure A] [A ⊨ Texp],
    (letI : L.Structure A := (LHom.sumInl : L →ᴸ Lexp L).reduct A
     InterpretsOrderedFieldTerms (A := A) F) → IsOMinimal (K := A) (Lexp L)
  laws : ∀ (M : Type w) [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    [(Lexp L).Structure M] [M ⊨ Texp],
    (letI : L.Structure M := (LHom.sumInl : L →ᴸ Lexp L).reduct M
     InterpretsOrderedFieldTerms (A := M) F) → ExpLogLaws (L := L) M

end PseudoExp.Section2
