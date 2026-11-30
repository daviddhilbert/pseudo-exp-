module

public import PseudoExpSection1.ExpLaws

/-!
# Cited results on `ℝ_an` and `ℝ_an,exp`

The published results on `T_an` and `T_an,exp` that Section 1 uses enter as explicit, named
hypotheses; each is listed with its source in the README. They are stated literally for the
complete theories `Th(ℝ_an^D)` and `Th(ℝ_an^D, exp, log)` of the structures built in
`LanguageAn`, with the models in `Type` (the universe of the exponent field `ℚ`).

* `DMM94UniversalTan`: `T_an` is universally axiomatizable in `L_an^D` (van den Dries–Macintyre–
  Marker 1994, Thm. 2.14 and the paragraph after it): the universal part `TanD` entails every
  sentence true in `ℝ_an^D`.
* `DMM94QETan`: `Th(ℝ_an^D)` eliminates quantifiers (DMM94, §2, the paragraph after Thm. 2.14,
  from Denef–van den Dries 1988, §4).
* `OMinimalTan`: every model of `Th(ℝ_an^D)` is o-minimal (van den Dries–Lewenberg 1995,
  Introduction, Example 2; Knight–Pillay–Steinhorn 1986 for all models).
* `PolyBoundedTan`: every model of `Th(ℝ_an^D)` is polynomially bounded (van den Dries–Lewenberg
  1995, Remark 4.3(2) with Prop. 4.2).

  These two sources are the author's decision (30 November 2026): DMM94 is not cited for either
  property, and Miller 1996 is not needed.
* `RationalExponentsRan`: every multiplicative map `ℝ⁺ → ℝ⁺` definable in `ℝ_an` without
  parameters is `x ↦ x ^ q` with `q ∈ ℚ` (Miller 1994, *Expansions of the real field with power
  functions*: the field of exponents of `ℝ_an` is `ℚ`).
* `DMM94UniversalTexp`, `DMM94QETexp`: `T_an,exp` is universally axiomatizable and eliminates
  quantifiers in `L_an^D ∪ {exp, log}` (DMM94, Cors. 4.6 and 4.5, stated in `L_an(exp, log)`).
* `OMinimalTexp`: every model of `Th(ℝ_an^D, exp, log)` is o-minimal (DMM94, Cor. 5.13;
  Knight–Pillay–Steinhorn 1986 for all models).

The symbols `⁻¹` and `ⁿ√` have quantifier-free definitions in `L_an` with `exp`, `log`, and
the two conventions for `ⁿ√` of a negative argument are interdefinable by terms, so adding these
symbols changes neither universal axiomatizability nor quantifier elimination.
-/

@[expose] public section

namespace PseudoExp.Section1

open FirstOrder FirstOrder.Language GeneralizedEuler.Section2 PseudoExp.Section2

/-- **DMM94, Thm. 2.14 and the paragraph after it**: `T_an` is universally axiomatizable in
`L_an^D`; the universal part `T` of `Th(ℝ_an^D)` entails every sentence true in `ℝ_an^D`. -/
def DMM94UniversalTan : Prop := ∀ φ ∈ LanD.completeTheory ℝ, TanD ⊨ᵇ φ

/-- **DMM94, §2, after Thm. 2.14** (from Denef–van den Dries 1988, §4): `Th(ℝ_an^D)` eliminates
quantifiers. -/
def DMM94QETan : Prop := EliminatesQuantifiers (LanD.completeTheory ℝ)

/-- **van den Dries–Lewenberg 1995, Introduction, Example 2; Knight–Pillay–Steinhorn 1986**: every
model of `Th(ℝ_an^D)`, an ordered field through `termsD`, is o-minimal. -/
def OMinimalTan : Prop := IsOMinimalOrderedFieldTheory.{0, 0, 0} (LanD.completeTheory ℝ) termsD

/-- **van den Dries–Lewenberg 1995, Remark 4.3(2) and Prop. 4.2**: every model of `Th(ℝ_an^D)`, an
ordered field through `termsD`, is polynomially bounded. -/
def PolyBoundedTan : Prop := IsPolynomiallyBoundedTheory.{0, 0, 0} (LanD.completeTheory ℝ) termsD

/-- **Miller 1994**: the field of exponents of `ℝ_an` is `ℚ`: a multiplicative map of the positive
reals that is definable in `ℝ_an^D` without parameters is a rational power. -/
def RationalExponentsRan : Prop :=
  ∀ g : PositiveField ℝ →* PositiveField ℝ, (∅ : Set ℝ).Definable₂ LanD (powerGraph g) →
    ∃ q : ℚ, ∀ x : PositiveField ℝ, (g x : ℝ) = (x : ℝ) ^ (q : ℝ)

/-- **DMM94, Cor. 4.6**: `T_an,exp` is universally axiomatizable in `L_an^D ∪ {exp, log}`; the
universal part `T_exp` entails every sentence true in `(ℝ_an^D, exp, log)`. -/
def DMM94UniversalTexp : Prop := ∀ φ ∈ (Lexp LanD).completeTheory ℝ, TexpD ⊨ᵇ φ

/-- **DMM94, Cor. 4.5**: `Th(ℝ_an^D, exp, log)` eliminates quantifiers. -/
def DMM94QETexp : Prop := EliminatesQuantifiers ((Lexp LanD).completeTheory ℝ)

/-- **DMM94, Cor. 5.13; Knight–Pillay–Steinhorn 1986**: every model of `Th(ℝ_an^D, exp, log)` whose
`L_an^D`-reduct is an ordered field through `termsD` is o-minimal. -/
def OMinimalTexp : Prop :=
  ∀ (A : Type) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [(Lexp LanD).Structure A]
    [A ⊨ (Lexp LanD).completeTheory ℝ],
    (letI : LanD.Structure A := (LHom.sumInl : LanD →ᴸ Lexp LanD).reduct A
     InterpretsOrderedFieldTerms (A := A) termsD) → IsOMinimal (K := A) (Lexp LanD)

/-- The cited results on `T_an` and `T_an,exp` used for the intended theories. -/
structure DMMFacts : Prop where
  universal_Tan : DMM94UniversalTan
  qe_Tan : DMM94QETan
  ominimal_Tan : OMinimalTan
  polyBounded_Tan : PolyBoundedTan
  rationalExponents : RationalExponentsRan
  universal_Texp : DMM94UniversalTexp
  qe_Texp : DMM94QETexp
  ominimal_Texp : OMinimalTexp

end PseudoExp.Section1
