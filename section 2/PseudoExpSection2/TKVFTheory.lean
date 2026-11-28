module

public import PseudoExpSection2.LanguageTK
public import PseudoExpSection2.Relativize
public import PseudoExpSection2.TKVFModel

/-!
# The theory `TKVF` (Definition 2.11) as first-order sentences

`TKVF hT Texp` is the set of `L_TK`-sentences that axiomatizes Definition 2.11:

* the sentences of `T`, read in `L_TK`;
* (Ax. 1): for each function symbol `f` of `L_T`, `K` is closed under `f` (`closedAx`); `exp`,
  `log` vanish outside `K` and map `K` into `K`; and each sentence of `T_exp`, relativized to `K`
  (`relTexpAx`);
* (Ax. 2)–(Ax. 4): the axioms of `SignedValuedData` (`singleAx`), the T-convexity scheme over the
  parameter-free `L_T`-formulas (`tconvexAx`), and the power scheme over `E` (`powerAx`).

The closure of `K` under `exp`, `log` already follows from the relativized sentences of `T_exp`.
It is listed separately for convenience; this changes no model.

The main results are `models_TKVF_iff`, which says that the models of `TKVF` are exactly the
`TKVFModel`s (with their data read from the structure), and `TKVFModel.models_TKVF`.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u v w

variable {L : Language.{u, v}}

/-- Evaluation of nested `Fin.cons` at `2`. -/
@[simp] theorem fin_cons_cons_cons_two {α : Type*} {n : ℕ} (a b c : α) (f : Fin n → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c f)) : Fin (n + 3) → α) 2 = c := rfl

/-- Evaluation of nested `Fin.cons` at `3`. -/
@[simp] theorem fin_cons_cons_cons_cons_three {α : Type*} {n : ℕ} (a b c d : α) (f : Fin n → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d f))) : Fin (n + 4) → α) 3 = d := rfl

/-! ### The axioms with no parameters -/

/-- The single axioms among (Ax. 1)–(Ax. 4). -/
inductive TKAxiom
  | expOff | logOff | expMem | logMem
  | vvZero | vvMem | vvMul | vvMono | vvK
  | acZero | acMem | acMul | acRes | acOfMem | acCongr
  | πOff | πZero | πMul | vvπ | acπ

section SingleAxioms

variable (F : OrderedFieldTerms L)


/-- `a ≠ 0` as a formula. -/
@[expose] def neZeroF {V : Type*} (a : (LTK L).Term V) : (LTK L).Formula V := (Term.equal a (zeroT F)).not

/-- The sentence of a single axiom. -/
@[expose] noncomputable def singleAx : TKAxiom → (LTK L).Sentence
  | .expOff => closeAll (k := 1) ((KF (.var 0)).not.imp (Term.equal (appT .exp (.var 0)) (zeroT F)))
  | .logOff => closeAll (k := 1) ((KF (.var 0)).not.imp (Term.equal (appT .log (.var 0)) (zeroT F)))
  | .expMem => closeAll (k := 1) ((KF (.var 0)).imp (KF (appT .exp (.var 0))))
  | .logMem => closeAll (k := 1) ((KF (.var 0)).imp (KF (appT .log (.var 0))))
  | .vvZero => closeAll (k := 0) (Term.equal (appT .vv (zeroT F)) (zeroT F))
  | .vvMem => closeAll (k := 1) ((neZeroF F (.var 0)).imp (KF (appT .vv (.var 0)) ⊓ neZeroF F (appT .vv (.var 0))))
  | .vvMul => closeAll (k := 2)
      (Term.equal (appT .vv (mulT F (.var 0) (.var 1))) (mulT F (appT .vv (.var 0)) (appT .vv (.var 1))))
  | .vvMono => closeAll (k := 2) ((leF F (.var 0) (.var 1)).imp (leF F (appT .vv (.var 0)) (appT .vv (.var 1))))
  | .vvK => closeAll (k := 1) ((KF (.var 0)).imp (absLeOneF F (appT .vv (.var 0))))
  | .acZero => closeAll (k := 0) (Term.equal (appT .ac (zeroT F)) (zeroT F))
  | .acMem => closeAll (k := 1) ((neZeroF F (.var 0)).imp (KF (appT .ac (.var 0)) ⊓ neZeroF F (appT .ac (.var 0))))
  | .acMul => closeAll (k := 2)
      (Term.equal (appT .ac (mulT F (.var 0) (.var 1))) (mulT F (appT .ac (.var 0)) (appT .ac (.var 1))))
  | .acRes => closeAll (k := 1)
      ((absEqOneF F (appT .vv (.var 0))).imp (absLtOneF F (appT .vv (subT F (appT .ac (.var 0)) (.var 0)))))
  | .acOfMem => closeAll (k := 1) ((KF (.var 0) ⊓ neZeroF F (.var 0)).imp (Term.equal (appT .ac (.var 0)) (.var 0)))
  | .acCongr => closeAll (k := 2)
      ((absEqOneF F (appT .vv (.var 0)) ⊓ absEqOneF F (appT .vv (.var 1)) ⊓
        absLtOneF F (appT .vv (subT F (.var 0) (.var 1)))).imp (Term.equal (appT .ac (.var 0)) (appT .ac (.var 1))))
  | .πOff => closeAll (k := 1) ((KF (.var 0)).not.imp (Term.equal (appT .π (.var 0)) (zeroT F)))
  | .πZero => closeAll (k := 0) (Term.equal (appT .π (zeroT F)) (zeroT F))
  | .πMul => closeAll (k := 2)
      ((KF (.var 0) ⊓ KF (.var 1) ⊓ neZeroF F (.var 0) ⊓ neZeroF F (.var 1)).imp
        (Term.equal (appT .π (mulT F (.var 0) (.var 1))) (mulT F (appT .π (.var 0)) (appT .π (.var 1)))))
  | .vvπ => closeAll (k := 1) ((KF (.var 0) ⊓ neZeroF F (.var 0)).imp (Term.equal (appT .vv (appT .π (.var 0))) (.var 0)))
  | .acπ => closeAll (k := 1) ((KF (.var 0) ⊓ neZeroF F (.var 0)).imp (Term.equal (appT .ac (appT .π (.var 0))) (.var 0)))

variable (L) in
/-- The meaning of a single axiom in an `L_TK`-structure whose `L_T`-reduct is an ordered
field. -/
@[expose] def singleProp (M : Type w) [Field M] [LinearOrder M] [(LTK L).Structure M] : TKAxiom → Prop
  | .expOff => ∀ x : M, ¬tkK L x → tkFun L .exp x = 0
  | .logOff => ∀ x : M, ¬tkK L x → tkFun L .log x = 0
  | .expMem => ∀ x : M, tkK L x → tkK L (tkFun L .exp x)
  | .logMem => ∀ x : M, tkK L x → tkK L (tkFun L .log x)
  | .vvZero => tkFun L .vv (0 : M) = 0
  | .vvMem => ∀ x : M, x ≠ 0 → tkK L (tkFun L .vv x) ∧ tkFun L .vv x ≠ 0
  | .vvMul => ∀ x y : M, tkFun L .vv (x * y) = tkFun L .vv x * tkFun L .vv y
  | .vvMono => ∀ x y : M, x ≤ y → tkFun L .vv x ≤ tkFun L .vv y
  | .vvK => ∀ x : M, tkK L x → |tkFun L .vv x| ≤ 1
  | .acZero => tkFun L .ac (0 : M) = 0
  | .acMem => ∀ x : M, x ≠ 0 → tkK L (tkFun L .ac x) ∧ tkFun L .ac x ≠ 0
  | .acMul => ∀ x y : M, tkFun L .ac (x * y) = tkFun L .ac x * tkFun L .ac y
  | .acRes => ∀ x : M, |tkFun L .vv x| = 1 → |tkFun L .vv (tkFun L .ac x - x)| < 1
  | .acOfMem => ∀ x : M, tkK L x → x ≠ 0 → tkFun L .ac x = x
  | .acCongr => ∀ x y : M, |tkFun L .vv x| = 1 → |tkFun L .vv y| = 1 →
      |tkFun L .vv (x - y)| < 1 → tkFun L .ac x = tkFun L .ac y
  | .πOff => ∀ x : M, ¬tkK L x → tkFun L .π x = 0
  | .πZero => tkFun L .π (0 : M) = 0
  | .πMul => ∀ x y : M, tkK L x → tkK L y → x ≠ 0 → y ≠ 0 →
      tkFun L .π (x * y) = tkFun L .π x * tkFun L .π y
  | .vvπ => ∀ x : M, tkK L x → x ≠ 0 → tkFun L .vv (tkFun L .π x) = x
  | .acπ => ∀ x : M, tkK L x → x ≠ 0 → tkFun L .ac (tkFun L .π x) = x

end SingleAxioms

section RealizeSingle

variable {F : OrderedFieldTerms L} {M : Type w} [Field M] [LinearOrder M] [IsStrictOrderedRing M]
  [L.Structure M] [(LTK L).Structure M] [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn M]
  (hF : InterpretsOrderedFieldTerms (A := M) F)
include hF

omit [IsStrictOrderedRing M] in
@[simp] theorem realize_neZeroF {V : Type*} (w : V → M) (a : (LTK L).Term V) :
    (neZeroF F a).Realize w ↔ a.realize w ≠ 0 := by
  simp [neZeroF, realize_zeroT hF]

theorem model_singleAx_iff (a : TKAxiom) : M ⊨ singleAx F a ↔ singleProp L M a := by
  cases a <;>
  simp only [singleAx, singleProp, model_closeAll_iff, Formula.realize_imp, Formula.realize_not,
    Formula.realize_inf, Formula.realize_equal, realize_KF, realize_appT, realize_zeroT hF,
    realize_mulT hF, realize_subT hF, realize_leF hF, realize_absLeOneF hF,
    realize_absLtOneF hF, realize_absEqOneF hF, realize_neZeroF hF, Term.realize_var,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero, Fin.cons_one, and_imp]

end RealizeSingle

/-! ### The schemes -/

section Schemes

variable (F : OrderedFieldTerms L)

/-- (Ax. 1) `K` is closed under the function symbol `f` of `L_T`. -/
@[expose] noncomputable def closedAx : (Σ n, L.Functions n) → (LTK L).Sentence
  | ⟨n, f⟩ => closeAll (k := n) ((Formula.iInf fun i : Fin n => KF (.var i)).imp
      (KF (Term.func ((LHom.sumInl : L →ᴸ LTK L).onFunction f) fun i => .var i)))

variable (L) in
/-- (Ax. 1) A sentence of `T_exp`, relativized to `K`. -/
@[expose] def relTexpAx (φ : (Lexp L).Sentence) : (LTK L).Sentence :=
  relativizeMap (expToTK L) (kSym L) φ

/-- The graph of a parameter-free `L_T`-formula `φ(x, y)`: the variable `some 0` is the input
and `none` the output, as in generalized Euler's `DefinesTotalFunction`. -/
@[expose] def GraphRel {M : Type w} [L.Structure M] (φ : L.Formula (Option (Fin 1))) (x y : M) : Prop :=
  φ.Realize (fun o => o.elim y (fun _ => x))

/-- `φ` defines a total function. -/
@[expose] def TotalGraph {M : Type w} [L.Structure M] (φ : L.Formula (Option (Fin 1))) : Prop :=
  (∀ x : M, ∃ y, GraphRel φ x y) ∧ ∀ x y y' : M, GraphRel φ x y → GraphRel φ x y' → y = y'

/-- The function defined by `φ` is continuous, in the form of the order topology: preimages of
open intervals contain open intervals. In an ordered field this is the usual continuity
(`continuous_iff_order` in `TKVFModels`). -/
@[expose] def ContinuousGraph {M : Type w} [LinearOrder M] [L.Structure M]
    (φ : L.Formula (Option (Fin 1))) : Prop :=
  ∀ x y a b : M, GraphRel φ x y → a < y → y < b → ∃ c d : M, (c < x ∧ x < d) ∧
    ∀ x' y' : M, c < x' → x' < d → GraphRel φ x' y' → a < y' ∧ y' < b

/-- The formula `φ(a, b)` in `L_TK`. -/
@[expose] def graphF {V : Type*} (φ : L.Formula (Option (Fin 1))) (a b : V) : (LTK L).Formula V :=
  liftF φ (fun o => o.elim b (fun _ => a))

/-- The formula `φ(a, b)` in `L_T`. -/
@[expose] def graphL {V : Type*} (φ : L.Formula (Option (Fin 1))) (a b : V) : L.Formula V :=
  φ.relabel (fun o => o.elim b (fun _ => a))

/-- `a ≤ b` in `L_T`. -/
@[expose] def leL {V : Type*} (a b : L.Term V) : L.Formula V := Relations.formula₂ F.le a b

/-- `a < b` in `L_T`. -/
@[expose] def ltL {V : Type*} (a b : L.Term V) : L.Formula V := leL F a b ⊓ (Term.equal a b).not

/-- `φ` defines a total function, as an `L_T`-sentence. -/
@[expose] noncomputable def totL (φ : L.Formula (Option (Fin 1))) : L.Sentence :=
  closeAll (k := 1) ((graphL φ (Sum.inl 0) (Sum.inr 0)).iExs (Fin 1)) ⊓
    closeAll (k := 3) ((graphL φ 0 1 ⊓ graphL φ 0 2).imp (Term.equal (.var 1) (.var 2)))

/-- The function defined by `φ` is continuous, as an `L_T`-sentence. -/
@[expose] noncomputable def contL (φ : L.Formula (Option (Fin 1))) : L.Sentence :=
  closeAll (k := 4) (((graphL φ 0 1 ⊓ ltL F (.var 2) (.var 1)) ⊓ ltL F (.var 1) (.var 3)).imp
    (Formula.iExs (Fin 2)
      ((ltL F (.var (Sum.inr 0)) (.var (Sum.inl 0)) ⊓ ltL F (.var (Sum.inl 0)) (.var (Sum.inr 1))) ⊓
        Formula.iAlls (Fin 2)
          (((ltL F (.var (Sum.inl (Sum.inr 0))) (.var (Sum.inr 0)) ⊓
              ltL F (.var (Sum.inr 0)) (.var (Sum.inl (Sum.inr 1)))) ⊓
              graphL φ (Sum.inr 0) (Sum.inr 1)).imp
            (ltL F (.var (Sum.inl (Sum.inl 2))) (.var (Sum.inr 1)) ⊓
              ltL F (.var (Sum.inr 1)) (.var (Sum.inl (Sum.inl 3))))))))

/-- `φ` defines a total function, read in `L_TK`. -/
@[expose] noncomputable def totS (φ : L.Formula (Option (Fin 1))) : (LTK L).Sentence :=
  (LHom.sumInl : L →ᴸ LTK L).onSentence (totL φ)

/-- The function defined by `φ` is continuous, read in `L_TK`. -/
@[expose] noncomputable def contS (φ : L.Formula (Option (Fin 1))) : (LTK L).Sentence :=
  (LHom.sumInl : L →ᴸ LTK L).onSentence (contL F φ)

/-- The function defined by `φ` maps `𝒪` into `𝒪`. -/
@[expose] noncomputable def conclS (φ : L.Formula (Option (Fin 1))) : (LTK L).Sentence :=
  closeAll (k := 2) ((absLeOneF F (appT .vv (.var 0)) ⊓ graphF φ 0 1).imp
    (absLeOneF F (appT .vv (.var 1))))

/-- (Ax. 2) The T-convexity scheme: every parameter-free `L_T`-definable continuous function maps
the valuation ring into itself. -/
@[expose] noncomputable def tconvexAx (φ : L.Formula (Option (Fin 1))) : (LTK L).Sentence :=
  (totS φ ⊓ contS F φ).imp (conclS F φ)

variable {T : L.Theory} {E : Type w} [Field E]

/-- (Ax. 4) The power scheme for the exponent `e`: `π(c ^ e) = π(c) ^ e` for `c ∈ K⁺`. -/
@[expose] noncomputable def powerAx (hT : Hypogenous T E) (e : E) : (LTK L).Sentence :=
  closeAll (k := 4) ((KF (.var 0) ⊓ ltF hT.terms (zeroT hT.terms) (.var 0) ⊓
    Term.equal (.var 1) (appT .π (.var 0)) ⊓ liftF (hT.graph e) ![0, 2] ⊓
    liftF (hT.graph e) ![1, 3]).imp (Term.equal (appT .π (.var 2)) (.var 3)))

end Schemes

section Theory

variable {T : L.Theory} {E : Type w} [Field E]

/-- Definition 2.11: the theory `TKVF` in `L_TK`. -/
@[expose] noncomputable def TKVF (hT : Hypogenous T E) (Texp : (Lexp L).Theory) : (LTK L).Theory :=
  (LHom.sumInl : L →ᴸ LTK L).onTheory T ∪ Set.range (closedAx (L := L)) ∪
    Set.range (singleAx hT.terms) ∪ Set.range (fun φ : Texp => relTexpAx L φ.1) ∪
    Set.range (tconvexAx hT.terms) ∪ Set.range (powerAx hT)

/-- The meaning of the axioms of `TKVF` in an `L_TK`-structure whose `L_T`-reduct is an ordered
field. -/
structure TKProps (hT : Hypogenous T E) (Texp : (Lexp L).Theory) (M : Type w) [Field M]
    [LinearOrder M] [L.Structure M] [(LTK L).Structure M] : Prop where
  models_T : M ⊨ T
  closed : ∀ {n} (f : L.Functions n) (x : Fin n → M), (∀ i, tkK L (x i)) →
    tkK L (funMap f x)
  single : ∀ a, singleProp L M a
  relTexp : ∀ φ ∈ Texp, M ⊨ relTexpAx L φ
  tconvex : ∀ φ : L.Formula (Option (Fin 1)), TotalGraph (M := M) φ → ContinuousGraph (M := M) φ →
    ∀ x y : M, |tkFun L .vv x| ≤ 1 → GraphRel φ x y → |tkFun L .vv y| ≤ 1
  power : ∀ (e : E) (c y z : M), tkK L c → 0 < c → (hT.graph e).Realize ![c, y] →
    (hT.graph e).Realize ![tkFun L .π c, z] → tkFun L .π y = z

variable {M : Type w} [Field M] [LinearOrder M] [IsStrictOrderedRing M]
  [L.Structure M] [(LTK L).Structure M] [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn M]

omit [Field M] [LinearOrder M] [IsStrictOrderedRing M] in
theorem realize_graphF {V : Type*} (w : V → M) (φ : L.Formula (Option (Fin 1))) (a b : V) :
    (graphF φ a b).Realize w ↔ GraphRel φ (w a) (w b) := by
  rw [graphF, realize_liftF, GraphRel]
  apply iff_of_eq
  congr 1
  funext o
  cases o <;> rfl

omit [Field M] [LinearOrder M] [IsStrictOrderedRing M] in
theorem model_closedAx_iff {n : ℕ} (f : L.Functions n) :
    M ⊨ closedAx ⟨n, f⟩ ↔ ∀ x : Fin n → M, (∀ i, tkK L (x i)) → tkK L (funMap f x) := by
  simp only [closedAx, model_closeAll_iff, Formula.realize_imp, Formula.realize_iInf, realize_KF,
    Term.realize_var, Term.realize_func, LHom.map_onFunction]

omit [Field M] [LinearOrder M] [IsStrictOrderedRing M] [(LTK L).Structure M]
  [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn M] in
theorem realize_graphL {V : Type*} (w : V → M) (φ : L.Formula (Option (Fin 1))) (a b : V) :
    (graphL φ a b).Realize w ↔ GraphRel φ (w a) (w b) := by
  rw [graphL, Formula.realize_relabel, GraphRel]
  apply iff_of_eq
  congr 1
  funext o
  cases o <;> rfl

omit [IsStrictOrderedRing M] [(LTK L).Structure M] [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn M] in
theorem realize_leL (hF : InterpretsOrderedFieldTerms (A := M) F) {V : Type*} (w : V → M)
    (a b : L.Term V) : (leL F a b).Realize w ↔ a.realize w ≤ b.realize w := by
  simp only [leL, Formula.realize_rel₂, hF.le]
  simp

omit [IsStrictOrderedRing M] [(LTK L).Structure M] [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn M] in
theorem realize_ltL (hF : InterpretsOrderedFieldTerms (A := M) F) {V : Type*} (w : V → M)
    (a b : L.Term V) : (ltL F a b).Realize w ↔ a.realize w < b.realize w := by
  simp only [ltL, Formula.realize_inf, realize_leL hF, Formula.realize_not, Formula.realize_equal]
  exact lt_iff_le_and_ne.symm

omit [Field M] [LinearOrder M] [IsStrictOrderedRing M] [(LTK L).Structure M]
  [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn M] in
theorem model_totL_iff (φ : L.Formula (Option (Fin 1))) :
    M ⊨ totL φ ↔ TotalGraph (M := M) φ := by
  simp only [totL, Sentence.realize_inf, model_closeAll_iff, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_inf, Formula.realize_equal, realize_graphL,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one,
    fin_cons_cons_cons_two, and_imp, TotalGraph]

omit [IsStrictOrderedRing M] [(LTK L).Structure M] [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn M] in
theorem model_contL_iff (hF : InterpretsOrderedFieldTerms (A := M) F)
    (φ : L.Formula (Option (Fin 1))) : M ⊨ contL F φ ↔ ContinuousGraph (M := M) φ := by
  simp only [contL, model_closeAll_iff, Formula.realize_iExs, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_inf, realize_graphL, realize_ltL hF,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one,
    fin_cons_cons_cons_two, fin_cons_cons_cons_cons_three, and_imp, ContinuousGraph]

theorem model_tconvexAx_iff (hF : InterpretsOrderedFieldTerms (A := M) F)
    (φ : L.Formula (Option (Fin 1))) :
    M ⊨ tconvexAx F φ ↔ (TotalGraph (M := M) φ → ContinuousGraph (M := M) φ →
      ∀ x y : M, |tkFun L .vv x| ≤ 1 → GraphRel φ x y → |tkFun L .vv y| ≤ 1) := by
  simp only [tconvexAx, totS, contS, conclS, Sentence.realize_imp, Sentence.realize_inf,
    LHom.realize_onSentence, model_totL_iff, model_contL_iff hF, model_closeAll_iff,
    Formula.realize_imp, Formula.realize_inf, realize_graphF, realize_absLeOneF hF, realize_appT,
    Term.realize_var, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero,
    Fin.cons_one, and_imp]

omit [Field M] [LinearOrder M] [IsStrictOrderedRing M] [L.Structure M]
  [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn M] in
theorem comp_vec_two {V : Type*} (w : V → M) (a b : V) : w ∘ ![a, b] = ![w a, w b] := by
  funext i
  fin_cases i <;> rfl

omit [IsStrictOrderedRing M] in
theorem model_powerAx_iff (hT : Hypogenous T E) (hF : InterpretsOrderedFieldTerms (A := M) hT.terms)
    (e : E) :
    M ⊨ powerAx hT e ↔ ∀ c y z : M, tkK L c → 0 < c → (hT.graph e).Realize ![c, y] →
      (hT.graph e).Realize ![tkFun L .π c, z] → tkFun L .π y = z := by
  simp only [powerAx, model_closeAll_iff, Formula.realize_imp, Formula.realize_inf,
    Formula.realize_equal, realize_KF, realize_ltF hF, realize_zeroT hF, realize_appT,
    realize_liftF, comp_vec_two, Term.realize_var, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.cons_zero, Fin.cons_one, fin_cons_cons_cons_two, fin_cons_cons_cons_cons_three, and_imp]
  constructor
  · intro h c y z hc hc0 hy hz
    exact h c _ y z hc hc0 rfl hy hz
  · rintro h c w y z hc hc0 rfl hy hz
    exact h c y z hc hc0 hy hz

omit [Field M] [LinearOrder M] [IsStrictOrderedRing M] [L.Structure M]
  [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn M] in
theorem model_range_iff {ι : Type*} (f : ι → (LTK L).Sentence) :
    M ⊨ Set.range f ↔ ∀ i, M ⊨ f i := by
  simp [Theory.model_iff]

/-- The models of `TKVF` are the structures satisfying `TKProps`. -/
theorem models_TKVF_iff_props (hT : Hypogenous T E) (Texp : (Lexp L).Theory)
    (hF : InterpretsOrderedFieldTerms (A := M) hT.terms) :
    M ⊨ TKVF hT Texp ↔ TKProps hT Texp M := by
  rw [TKVF]
  simp only [Theory.model_union_iff, LHom.onTheory_model, model_range_iff, Sigma.forall,
    model_closedAx_iff, model_singleAx_iff hF, model_tconvexAx_iff hF, model_powerAx_iff hT hF,
    Subtype.forall]
  constructor
  · rintro ⟨⟨⟨⟨⟨hT', hcl⟩, hs⟩, hrel⟩, htc⟩, hpow⟩
    exact ⟨hT', fun f x hx => hcl _ f x hx, hs, hrel, htc, hpow⟩
  · rintro ⟨hT', hcl, hs, hrel, htc, hpow⟩
    exact ⟨⟨⟨⟨⟨hT', fun _ f x hx => hcl f x hx⟩, hs⟩, hrel⟩, htc⟩, hpow⟩

end Theory

end PseudoExp.Section2
