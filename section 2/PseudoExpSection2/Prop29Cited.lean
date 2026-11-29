module

public import PseudoExpSection2.ResidueDefinable

/-!
# The cited inputs of Proposition 2.9

The proof of Proposition 2.9 cites van den Dries 1997 (Theorem A and Proposition 5.8), Yin I
(Lemma 3.28) and o-minimal cell decomposition (van den Dries 1998). By decision D8 the results of
van den Dries may be taken as given. Yin I, Lemma 3.28, is formalized in generalized Euler in its
sorted `(VF, RV)` setting, with hypotheses of its own; a bridge from a model of `TKVF` to that
setting is not built here, so the lemma is taken in the form below, restricted to what the proof
uses. The formulations are ours and are listed in the README for the author to check.

In a model of `TKVF`, residues are points of `K` and values are positive points of `K`
(`ResidueDefinable`). "Definable in `(VF, 𝒪)`" for sets of residues and values is `SDef`, and
`KDef` for sets of residues alone.

* `TheoremA` (van den Dries 1997, Theorem A, read through the `L_T`-isomorphism `res : K ≅ 𝕜` of
  Remark 2.3): a set of residues definable in `(VF, 𝒪)` is `L_T(K)`-definable in `K`.
* `Prop58b` (van den Dries 1997, Proposition 5.8, second half): a map from values to residues
  definable in `(VF, 𝒪)` has finite image. (The first half, for maps from residues to values,
  is not needed: the finiteness claim at the end of the proof of Proposition 2.9 follows from the
  second half, see `FinitenessClaim`.)
* `Lemma328` (Yin I, Lemma 3.28, for the functions given by `L_T`-terms, on the polydiscs over
  tuples of nonzero residues): there is a set `V` of such residue tuples, definable in `(VF, 𝒪)`
  and with empty interior (`dim_RV V < m`), such that off `V` the function is `rv`-contractible:
  `vv` and `ac` of its value depend only on the residues of the arguments.
* `CellCover` (van den Dries 1998, Chapter 3, cell decomposition, and Chapter 4): in a model of
  the o-minimal theory `T`, a definable set with empty interior is covered by finitely many graphs
  of definable functions, each in one coordinate.

Empty interior in `K^m` is stated as `NoBox`: the set contains no nonempty open box.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] (hT : Hypogenous T E)
  {Texp : (Lexp L).Theory} (hexp : Epigenous T Texp hT.terms)

/-- A set of tuples contains no nonempty open box (it has empty interior). -/
@[expose] def NoBox {A : Type*} [LinearOrder A] {m : ℕ} (V : Set (Fin m → A)) : Prop :=
  ∀ lo hi : Fin m → A, (∀ i, lo i < hi i) → ∃ X, (∀ i, lo i < X i ∧ X i < hi i) ∧ X ∉ V

/-- The coordinate labels with coordinate `0` a value and the others residues. -/
@[expose] def σv (n : ℕ) : Fin n → Bool := fun i => decide ((i : ℕ) = 0)

/-- Cited (van den Dries 1997, Theorem A, through `res : K ≅ 𝕜`): a set of residues definable in
`(VF, 𝒪)` is `L_T(K)`-definable in `K`. -/
@[expose] def TheoremA : Prop :=
  ∀ (M : Type u) [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
    [OrderTopology M] [L.Structure M] (D : TKVFModel hT hexp M) {m : ℕ}
    (S : Set (Fin m → D.kSubstructure)), D.KDef S → (Set.univ : Set D.kSubstructure).Definable L S

/-- Cited (van den Dries 1997, Proposition 5.8, second half): a map from values to residues
definable in `(VF, 𝒪)` has finite image. -/
@[expose] def Prop58b : Prop :=
  ∀ (M : Type u) [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
    [OrderTopology M] [L.Structure M] (D : TKVFModel hT hexp M) (B : Set D.kSubstructure)
    (h : D.kSubstructure → D.kSubstructure), (∀ γ ∈ B, 0 < γ) →
    D.SDef (σv 2) {Y | Y 0 ∈ B ∧ Y 1 = h (Y 0)} → (h '' B).Finite

/-- Cited (Yin I, Lemma 3.28, for `L_T`-terms, on polydiscs over nonzero residues): off a set `V`
of residue tuples, definable in `(VF, 𝒪)` and with empty interior, `vv` and `ac` of `t(x, a)`
depend only on the residues of `x`. -/
@[expose] def Lemma328 : Prop :=
  ∀ (M : Type u) [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
    [OrderTopology M] [L.Structure M] (D : TKVFModel hT hexp M) {m p : ℕ}
    (t : L.Term (Fin m ⊕ Fin p)) (a : Fin p → M),
    ∃ V : Set (Fin m → D.kSubstructure), D.KDef V ∧ NoBox V ∧
      ∀ X : Fin m → D.kSubstructure, X ∉ V → (∀ i, (X i : M) ≠ 0) →
        ∀ x x' : Fin m → M, (∀ i, |D.vv (x i - X i)| < 1) → (∀ i, |D.vv (x' i - X i)| < 1) →
          D.vv (t.realize (Sum.elim x a)) = D.vv (t.realize (Sum.elim x' a)) ∧
            D.ac (t.realize (Sum.elim x a)) = D.ac (t.realize (Sum.elim x' a))

variable (T) in
/-- Cited (van den Dries 1998, cell decomposition): in a model of `T`, a definable set with empty
interior is covered by finitely many graphs of definable functions, each in one coordinate. -/
@[expose] def CellCover (F : OrderedFieldTerms L) : Prop :=
  ∀ (A : Type u) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A] [A ⊨ T],
    InterpretsOrderedFieldTerms (A := A) F →
    ∀ {m : ℕ} (V : Set (Fin (m + 1) → A)), (Set.univ : Set A).Definable L V → NoBox V →
      ∃ (r : ℕ) (idx : Fin r → Fin (m + 1)) (h : Fin r → (Fin m → A) → A),
        (∀ j, (Set.univ : Set A).Definable L
          {z : Fin (m + 1) → A | z (Fin.last m) = h j (Fin.init z)}) ∧
        ∀ X ∈ V, ∃ j, X (idx j) = h j (fun k => X ((idx j).succAbove k))

end PseudoExp.Section2
