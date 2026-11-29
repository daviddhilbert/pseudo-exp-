module

public import PseudoExpSection4.Theorem42

/-!
# Dimension and Euler characteristic in definable families (cited)

`VdDFamily V` (**cited**): van den Dries, *Tame topology and o-minimal structures*, Chapter 4,
(1.5) and (2.10), for the o-minimal `T_exp`-model `K`, with the invariant `cls` of `VdDEuler`.
For a definable family `A ⊆ K^(m + m')` with base `projK A` and fibers `fiberK A a`:

* `dim_def` (Chapter 4, (1.5)): for each `d`, the set of `a` whose fiber has dimension `d` is
  definable;
* `euler_def` (Chapter 4, (2.10)): for each `e`, the set of `a` whose fiber has Euler
  characteristic `e` is definable;
* `euler_finite` (Chapter 4, (2.10)): the fibers have only finitely many Euler characteristics.

The other parts of these results (the dimension and the Euler characteristic of the family over a
level set) follow from `VdDEuler.fiber` applied to the level sets.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 PseudoExp.Section4

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

variable {D : TKVFModel hT hexp M}

/-- **Cited: van den Dries, *Tame topology*, Chapter 4, (1.5) and (2.10).** The dimension and the
Euler characteristic of the fibers of a definable family in `K` are definable functions of the
parameter, and the Euler characteristic takes finitely many values. -/
structure VdDFamily (V : VdDEuler D) : Prop where
  dim_def : ∀ {m m' : ℕ} {A : Set (Fin (m + m') → D.kSubstructure)}, D.EDef A →
    ∀ d : WithBot ℕ, D.EDef {a | a ∈ D.projK A ∧ (V.cls (D.fiberK A a)).dim = d}
  euler_def : ∀ {m m' : ℕ} {A : Set (Fin (m + m') → D.kSubstructure)}, D.EDef A →
    ∀ e : ℤ, D.EDef {a | a ∈ D.projK A ∧ DimEuler.euler (V.cls (D.fiberK A a)) = e}
  euler_finite : ∀ {m m' : ℕ} {A : Set (Fin (m + m') → D.kSubstructure)}, D.EDef A →
    {e : ℤ | ∃ a ∈ D.projK A, DimEuler.euler (V.cls (D.fiberK A a)) = e}.Finite

end TKVFModel

end PseudoExp.Section2
