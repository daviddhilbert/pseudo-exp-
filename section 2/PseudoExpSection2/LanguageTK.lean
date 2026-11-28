module

public import PseudoExpSection2.Setting
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Tactic.FinCases

/-!
# The language `L_TK` (Definition 2.10)

`L_TK` expands `L_T` by one unary predicate `K` and five unary function symbols `vv`, `ac`, `π`,
`exp`, `log`, all in the single sort `VF`. Here it is `L.sum tkExtra`.

The file also provides:

* `expToTK : L_exp →ᴸ L_TK`, the identity on `L_T` that sends `exp`, `log` to themselves;
* `tkExtraStructure`, the interpretation of the new symbols by given data;
* `tkFun`, `tkK`, the interpretation of the new symbols in any `L_TK`-structure;
* builders for the terms and formulas used in the axioms of `TKVF`, with their realizations
  (`realize_mulT`, `realize_leF`, …). The field operations come from the terms of an
  `OrderedFieldTerms` presentation of `L_T`.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u v w

/-- The five unary function symbols of `L_TK` beyond `L_T`. -/
inductive TKFunctions : ℕ → Type
  | vv : TKFunctions 1
  | ac : TKFunctions 1
  | π : TKFunctions 1
  | exp : TKFunctions 1
  | log : TKFunctions 1

/-- The unary predicate `K`. -/
inductive TKRelations : ℕ → Type
  | K : TKRelations 1

/-- The symbols of `L_TK` beyond `L_T`. -/
@[expose] def tkExtra : Language.{0, 0} := ⟨TKFunctions, TKRelations⟩

/-- Definition 2.10: the one-sorted language `L_TK`. -/
abbrev LTK (L : Language.{u, v}) : Language := L.sum tkExtra

variable {L : Language.{u, v}}

/-- `exp ↦ exp`, `log ↦ log`. -/
@[expose] def expLogToTK : expLogLanguage →ᴸ tkExtra where
  onFunction
    | _, ExpLogFunctions.exp => TKFunctions.exp
    | _, ExpLogFunctions.log => TKFunctions.log
  onRelation _ r := r.elim

/-- The language map `L_exp → L_TK`. -/
abbrev expToTK (L : Language.{u, v}) : Lexp L →ᴸ LTK L := LHom.sumMap (LHom.id L) expLogToTK

variable (L) in
/-- The function symbols `vv`, `ac`, `π`, `exp`, `log` of `L_TK`. -/
@[expose] def tkSym (s : TKFunctions 1) : (LTK L).Functions 1 := Sum.inr s

variable (L) in
/-- The predicate symbol `K` of `L_TK`. -/
@[expose] def kSym : (LTK L).Relations 1 := Sum.inr TKRelations.K

/-- The order symbol of `L_T` inside `L_TK`. -/
@[expose] def leSym (F : OrderedFieldTerms L) : (LTK L).Relations 2 := Sum.inl F.le

/-- The interpretation of the symbols beyond `L_T` by given data. -/
@[instance_reducible, expose]
def tkExtraStructure {M : Type w} (K : Set M) (vv ac π exp log : M → M) : tkExtra.Structure M where
  funMap {n} f x := match n, f, x with
    | _, TKFunctions.vv, x => vv (x 0)
    | _, TKFunctions.ac, x => ac (x 0)
    | _, TKFunctions.π, x => π (x 0)
    | _, TKFunctions.exp, x => exp (x 0)
    | _, TKFunctions.log, x => log (x 0)
  RelMap {n} r x := match n, r, x with
    | _, TKRelations.K, x => x 0 ∈ K

section Interpretation

variable {M : Type w} [(LTK L).Structure M]

variable (L) in
/-- The interpretation of one of `vv`, `ac`, `π`, `exp`, `log` in an `L_TK`-structure. -/
@[expose] noncomputable def tkFun (s : TKFunctions 1) (x : M) : M :=
  funMap (tkSym L s) ![x]

variable (L) in
/-- The interpretation of `K` in an `L_TK`-structure. -/
@[expose] def tkK (x : M) : Prop :=
  RelMap (kSym L) ![x]

end Interpretation

/-- The universal closure of a formula in the variables `Fin k`. -/
@[expose] noncomputable def closeAll {L' : Language} {k : ℕ} (φ : L'.Formula (Fin k)) : L'.Sentence :=
  (φ.relabel (Sum.inr : Fin k → Empty ⊕ Fin k)).iAlls (Fin k)

theorem model_closeAll_iff {L' : Language} {M : Type*} [L'.Structure M] {k : ℕ}
    (φ : L'.Formula (Fin k)) : M ⊨ closeAll φ ↔ ∀ xs : Fin k → M, φ.Realize xs := by
  simp only [closeAll, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel]
  rfl

/-! ### Terms and formulas of `L_TK` -/

section Builders

variable (F : OrderedFieldTerms L) {V : Type*}

/-- An `L_T`-term with its variables replaced by `L_TK`-terms. -/
@[expose] def liftT {k : ℕ} (t : L.Term (Fin k)) (ts : Fin k → (LTK L).Term V) : (LTK L).Term V :=
  ((LHom.sumInl : L →ᴸ LTK L).onTerm t).subst ts

/-- A closed `L_T`-term as an `L_TK`-term. -/
@[expose] def liftC (t : L.Term Empty) : (LTK L).Term V :=
  ((LHom.sumInl : L →ᴸ LTK L).onTerm t).relabel Empty.elim

@[expose] def zeroT : (LTK L).Term V := liftC F.zero
@[expose] def oneT : (LTK L).Term V := liftC F.one
@[expose] def subT (a b : (LTK L).Term V) : (LTK L).Term V := liftT F.sub ![a, b]
@[expose] def mulT (a b : (LTK L).Term V) : (LTK L).Term V := liftT F.mul ![a, b]
@[expose] def invT (a : (LTK L).Term V) : (LTK L).Term V := liftT F.inv ![a]
@[expose] def negT (a : (LTK L).Term V) : (LTK L).Term V := subT F (zeroT F) a

/-- One of `vv`, `ac`, `π`, `exp`, `log` applied to a term. -/
@[expose] def appT (s : TKFunctions 1) (a : (LTK L).Term V) : (LTK L).Term V :=
  Functions.apply₁ (tkSym L s) a

@[expose] def leF (a b : (LTK L).Term V) : (LTK L).Formula V :=
  Relations.formula₂ (leSym F) a b

@[expose] def ltF (a b : (LTK L).Term V) : (LTK L).Formula V := leF F a b ⊓ (Term.equal a b).not

@[expose] def KF (a : (LTK L).Term V) : (LTK L).Formula V :=
  Relations.formula₁ (kSym L) a

/-- `|a| ≤ 1`. -/
@[expose] def absLeOneF (a : (LTK L).Term V) : (LTK L).Formula V :=
  leF F (negT F (oneT F)) a ⊓ leF F a (oneT F)

/-- `|a| < 1`. -/
@[expose] def absLtOneF (a : (LTK L).Term V) : (LTK L).Formula V :=
  ltF F (negT F (oneT F)) a ⊓ ltF F a (oneT F)

/-- `|a| = 1`. -/
@[expose] def absEqOneF (a : (LTK L).Term V) : (LTK L).Formula V :=
  Term.equal a (oneT F) ⊔ Term.equal a (negT F (oneT F))

/-- `|a - b| < c`. -/
@[expose] def absSubLtF (a b c : (LTK L).Term V) : (LTK L).Formula V :=
  ltF F (negT F c) (subT F a b) ⊓ ltF F (subT F a b) c

/-- An `L_T`-formula with its free variables renamed. -/
@[expose] def liftF {α : Type*} (φ : L.Formula α) (g : α → V) : (LTK L).Formula V :=
  ((LHom.sumInl : L →ᴸ LTK L).onFormula φ).relabel g


end Builders

section RealizeSyntax

variable {M : Type w} [L.Structure M] [(LTK L).Structure M]
  [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn M] {V : Type*} (w : V → M)

@[simp] theorem realize_liftT {k : ℕ} (t : L.Term (Fin k)) (ts : Fin k → (LTK L).Term V) :
    (liftT t ts).realize w = t.realize (fun i => (ts i).realize w) := by
  simp [liftT, Term.realize_subst, LHom.realize_onTerm]

@[simp] theorem realize_liftC (t : L.Term Empty) :
    (liftC (V := V) t).realize w = t.realize (Empty.elim : Empty → M) := by
  simp only [liftC, Term.realize_relabel, LHom.realize_onTerm]
  congr 1
  funext e
  exact e.elim

omit [L.Structure M] [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn M] in
@[simp] theorem realize_appT (s : TKFunctions 1) (a : (LTK L).Term V) :
    (appT s a).realize w = tkFun L s (a.realize w) := by
  simp only [appT, tkFun, Term.realize_functions_apply₁]

omit [L.Structure M] [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn M] in
@[simp] theorem realize_KF (a : (LTK L).Term V) :
    (KF a).Realize w ↔ tkK L (a.realize w) := by
  simp only [KF, tkK, Formula.realize_rel₁]

@[simp] theorem realize_liftF {α : Type*} (φ : L.Formula α) (g : α → V) :
    (liftF φ g).Realize w ↔ φ.Realize (w ∘ g) := by
  simp only [liftF, Formula.realize_relabel, LHom.realize_onFormula]

end RealizeSyntax

section Realize

variable {F : OrderedFieldTerms L} {M : Type w} [Field M] [LinearOrder M]
  [L.Structure M] [(LTK L).Structure M] [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn M]
  {V : Type*} (hF : InterpretsOrderedFieldTerms (A := M) F) (w : V → M)
include hF

@[simp] theorem realize_zeroT : (zeroT F (V := V)).realize w = 0 := by
  rw [zeroT, realize_liftC]; exact hF.zero

@[simp] theorem realize_oneT : (oneT F (V := V)).realize w = 1 := by
  rw [oneT, realize_liftC]; exact hF.one

@[simp] theorem realize_subT (a b : (LTK L).Term V) :
    (subT F a b).realize w = a.realize w - b.realize w := by
  rw [subT, realize_liftT, hF.sub]; rfl

@[simp] theorem realize_mulT (a b : (LTK L).Term V) :
    (mulT F a b).realize w = a.realize w * b.realize w := by
  rw [mulT, realize_liftT, hF.mul]; rfl

@[simp] theorem realize_invT (a : (LTK L).Term V) :
    (invT F a).realize w = (a.realize w)⁻¹ := by
  rw [invT, realize_liftT, hF.inv]; rfl

@[simp] theorem realize_negT (a : (LTK L).Term V) :
    (negT F a).realize w = -a.realize w := by
  rw [negT, realize_subT hF, realize_zeroT hF, zero_sub]

@[simp] theorem realize_leF (a b : (LTK L).Term V) :
    (leF F a b).Realize w ↔ a.realize w ≤ b.realize w := by
  simp only [leF, Formula.realize_rel₂]
  have := (LHom.sumInl : L →ᴸ LTK L).map_onRelation F.le ![a.realize w, b.realize w]
  rw [show (LHom.sumInl : L →ᴸ LTK L).onRelation F.le = leSym F from rfl] at this
  rw [this, hF.le]
  simp

@[simp] theorem realize_ltF (a b : (LTK L).Term V) :
    (ltF F a b).Realize w ↔ a.realize w < b.realize w := by
  simp only [ltF, Formula.realize_inf, realize_leF hF, Formula.realize_not,
    Formula.realize_equal]
  exact lt_iff_le_and_ne.symm

variable [IsStrictOrderedRing M]

@[simp] theorem realize_absLeOneF (a : (LTK L).Term V) :
    (absLeOneF F a).Realize w ↔ |a.realize w| ≤ 1 := by
  simp only [absLeOneF, Formula.realize_inf, realize_leF hF, realize_negT hF, realize_oneT hF]
  exact abs_le.symm

@[simp] theorem realize_absLtOneF (a : (LTK L).Term V) :
    (absLtOneF F a).Realize w ↔ |a.realize w| < 1 := by
  simp only [absLtOneF, Formula.realize_inf, realize_ltF hF, realize_negT hF, realize_oneT hF]
  exact abs_lt.symm

@[simp] theorem realize_absEqOneF (a : (LTK L).Term V) :
    (absEqOneF F a).Realize w ↔ |a.realize w| = 1 := by
  simp only [absEqOneF, Formula.realize_sup, Formula.realize_equal, realize_negT hF,
    realize_oneT hF]
  rw [abs_eq zero_le_one]

@[simp] theorem realize_absSubLtF (a b c : (LTK L).Term V) :
    (absSubLtF F a b c).Realize w ↔ |a.realize w - b.realize w| < c.realize w := by
  simp only [absSubLtF, Formula.realize_inf, realize_ltF hF, realize_negT hF, realize_subT hF]
  exact abs_lt.symm

end Realize


end PseudoExp.Section2
