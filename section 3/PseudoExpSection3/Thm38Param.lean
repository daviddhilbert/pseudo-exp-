module

public import PseudoExpSection3.Thm38Fam

/-!
# Theorem 3.8: parameters, and local definability options

* `tkDef_of_tkClosure`: a set definable over `tkClosure P` is definable over `P`.
* `exists_fam_of_tkDef`, `exists_famFun_of_tkFun1`: a set (function) definable over `S ∪ {a}` is
  the fiber at `a` of a family definable over `S`.
* `tkFun1_termS`: an `L_TK`-term with constants from `S` is a definable function.
* `Opt`, `OptWorks`: a *local option* for a component: an `L_TRV`-formula `χ` whose parameters are
  `L_TK`-terms in `S`, the point `a` and the `lg`-data `d` of the polydisc. It *works* at `z` if it
  defines, on the polydisc of the hull through `z`, a function as in the local condition of
  Definition 3.2. This is the third item in the compactness step of the proof of Theorem 3.8
  ("`χ_k(a, E(a, d))`").
* `tkDef_optWorks`: for a definable family, "the option works" is a definable condition.
-/

public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 Calc

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M}

open Classical

variable {S : Set M}

/-! ### Changing the parameters -/

/-- **A set definable over `tkClosure P` is definable over `P`**: each parameter is the value of a
term over `P`, which is substituted. -/
theorem tkDef_of_tkClosure {P : Set M} {β : Type*} {X : Set (β → M)}
    (hX : D.TKDef (tkClosure D P) X) : D.TKDef P X := by
  let _ := D.toLTKStructure
  obtain ⟨A0, hA0, hd⟩ := (Set.definable_iff_finitely_definable).mp hX
  rw [Set.definable_iff_exists_formula_sum] at hd
  obtain ⟨φ, rfl⟩ := hd
  have ht : ∀ p : (A0 : Set M), ∃ t : (LTK L).Term P, t.realize Subtype.val = p.1 := fun p =>
    Substructure.mem_closure_iff_exists_term.mp (tkClosure_subset_closure (D := D) P (hA0 p.2))
  choose t ht using ht
  show P.Definable (LTK L) _
  rw [Set.definable_iff_exists_formula_sum]
  refine ⟨φ.subst (Sum.elim (fun p => (t p).relabel Sum.inl) (fun b => Term.var (Sum.inr b))), ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Formula.Realize, BoundedFormula.realize_subst]
  apply iff_of_eq
  congr 1
  funext q
  rcases q with p | b
  · simp only [Sum.elim_inl, Term.realize_relabel]
    rw [← ht p]
    congr 1
  · rfl

/-- **A set definable over `S ∪ {a}` is the fiber at `a` of a family definable over `S`.** -/
theorem exists_fam_of_tkDef {a : M} {β : Type*} {X : Set (β → M)}
    (hX : D.TKDef (S ∪ {a}) X) :
    ∃ Fam : Set (Fin 1 ⊕ β → M), D.TKDef S Fam ∧ fib Fam (fun _ => a) = X := by
  let _ := D.toLTKStructure
  have hX' : (S ∪ {a}).Definable (LTK L) X := hX
  rw [Set.definable_iff_exists_formula_sum] at hX'
  obtain ⟨φ, rfl⟩ := hX'
  let g : (S ∪ {a} : Set M) → S ⊕ (Fin 1 ⊕ β) := fun p =>
    if h : p.1 ∈ S then Sum.inl ⟨p.1, h⟩ else Sum.inr (Sum.inl 0)
  let ψ : (LTK L).Formula (S ⊕ (Fin 1 ⊕ β)) := φ.relabel (Sum.elim g (fun b => Sum.inr (Sum.inr b)))
  refine ⟨{v | ψ.Realize (Sum.elim (↑) v)}, ?_, ?_⟩
  · show S.Definable (LTK L) _
    exact Set.definable_iff_exists_formula_sum.mpr ⟨ψ, rfl⟩
  · ext x
    simp only [fib, Set.mem_ofPred_eq, ψ, Formula.realize_relabel]
    apply iff_of_eq
    congr 1
    funext q
    rcases q with p | b
    · simp only [Function.comp, Sum.elim_inl, g]
      split_ifs with h
      · rfl
      · rcases p.2 with hp | hp
        · exact absurd hp h
        · exact hp.symm
    · rfl

/-- **A function definable over `S ∪ {a}` is the restriction at `a` of a family of functions
definable over `S`.** -/
theorem exists_famFun_of_tkFun1 {a : M} {K : ℕ} {f : (Fin K → M) → M}
    (hf : D.TKFun1 (S ∪ {a}) f) :
    ∃ g : (Fin 1 ⊕ Fin K → M) → M, D.TKFun1 S g ∧ ∀ z, g (Sum.elim (fun _ => a) z) = f z := by
  let _ := D.toLTKStructure
  have hG : D.TKDef (S ∪ {a}) {v : Fin K ⊕ Unit → M | v (Sum.inr ()) = f (v ∘ Sum.inl)} := hf
  obtain ⟨Fam, hFam, hfib⟩ := exists_fam_of_tkDef hG
  -- the family of graphs, with the parameter in front
  let R : Set ((Fin 1 ⊕ Fin K) ⊕ Unit → M) :=
    {w | Sum.elim (w ∘ Sum.inl ∘ Sum.inl) (Sum.elim (w ∘ Sum.inl ∘ Sum.inr) (w ∘ Sum.inr)) ∈ Fam}
  have hR : D.TKDef S R := by
    have hmap : D.TKFunV S fun w : (Fin 1 ⊕ Fin K) ⊕ Unit → M =>
        (Sum.elim (w ∘ Sum.inl ∘ Sum.inl) (Sum.elim (w ∘ Sum.inl ∘ Sum.inr) (w ∘ Sum.inr)) :
          Fin 1 ⊕ (Fin K ⊕ Unit) → M) := by
      refine tkFunV_of_coords fun q => ?_
      rcases q with i | j | j
      · exact tkFun1_var _
      · exact tkFun1_var _
      · exact tkFun1_var _
    exact hmap.preimage hFam
  refine ⟨fun x => if h : ∃! r, Sum.elim x (fun _ => r) ∈ R then h.exists.choose else 0,
    defFun1_uniqueOrZero hR (tkFun1_zero' (D := D)), fun z => ?_⟩
  have hmem : ∀ r, Sum.elim (Sum.elim (fun _ => a) z) (fun _ : Unit => r) ∈ R ↔ r = f z := by
    intro r
    have := Set.ext_iff.mp hfib (Sum.elim z (fun _ => r))
    simp only [fib, Set.mem_ofPred_eq] at this
    exact this
  have hex : ∃! r, Sum.elim (Sum.elim (fun _ => a) z) (fun _ : Unit => r) ∈ R :=
    ⟨f z, (hmem _).mpr rfl, fun r hr => (hmem r).mp hr⟩
  simp only [hex, ↓reduceDIte]
  exact (hmem _).mp hex.exists.choose_spec

/-- An `L_TK`-term with constants from `S` gives a function definable over `S`. -/
theorem tkFun1_termS {γ : Type*} [Finite γ] (e : (LTK L).Term (S ⊕ γ)) :
    D.TKFun1 S fun v : γ → M => (letI := D.toLTKStructure; e.realize (Sum.elim Subtype.val v)) := by
  let _ := D.toLTKStructure
  -- the finitely many variables of the term
  let V := e.varFinset
  let e' : (LTK L).Term V := e.restrictVar fun x => ⟨x.1, x.2⟩
  have hval : ∀ v : γ → M, e.realize (Sum.elim Subtype.val v) =
      e'.realize (fun x : V => Sum.elim Subtype.val v x.1) :=
    fun v => (Term.realize_restrictVar (t := e) (f := fun x => (⟨x.1, x.2⟩ : V))
      (v := fun x : V => Sum.elim Subtype.val v x.1) (Sum.elim Subtype.val v) fun _ => rfl).symm
  have hmap : D.TKFunV S fun v : γ → M => fun x : V => Sum.elim Subtype.val v x.1 := by
    refine tkFunV_of_coords fun x => ?_
    rcases hx : x.1 with s | g
    · exact (tkFun1_const s.2).congr fun v => rfl
    · exact (tkFun1_var g).congr fun v => rfl
  exact ((tkFun1_term e').comp_fun hmap).congr fun v => (hval v).symm

/-! ### Local options -/

/-- A local option on `VF^K`: an `L_TRV`-formula with `r` parameters, given by `L_TK`-terms in the
constants of `S`, the point `a` and the `lg`-data. -/
structure Opt (S : Set M) (K : ℕ) : Type u where
  r : ℕ
  χ : (convexLanguage L).Formula (Fin r ⊕ Fin (K + 1))
  e : Fin r → (LTK L).Term (S ⊕ (Fin 1 ⊕ Fin K))

variable (D) in
/-- The parameters of an option at the point `a` and the `lg`-data `d`. -/
@[expose] noncomputable def Opt.par {K : ℕ} (o : Opt (L := L) S K) (a : M) (d : Fin K → M) :
    Fin o.r → M :=
  fun j => (letI := D.toLTKStructure; (o.e j).realize (Sum.elim Subtype.val (Sum.elim (fun _ => a) d)))

variable (D) in
/-- The set defined by an option at `a` and `d`. -/
@[expose] def Opt.set {K : ℕ} (o : Opt (L := L) S K) (a : M) (d : Fin K → M) :
    Set (Fin (K + 1) → M) :=
  {w | (letI := convexStructure D.valuationSubring L; o.χ.Realize (Sum.elim (o.par D a d) w))}

variable (D) in
/-- **An option works at `z`** for the component `c` on `X`: on the polydisc of the hull of `X`
through `z`, the set of the option is the graph of a function that agrees with the focus on `X`,
lies in the `rv`-fiber of the targeted coordinate, and depends only on the other coordinates. -/
@[expose] def OptWorks {K : ℕ} (o : Opt (L := L) S K) (a : M) (X : Set (Fin K → M))
    (c : SComp M K) (z : Fin K → M) : Prop :=
  (∀ y ∈ D.hullPolydisc X z, ∃ v, Fin.snoc y v ∈ o.set D a (D.lgv z)) ∧
  (∀ y ∈ D.hullPolydisc X z, ∀ v v', Fin.snoc y v ∈ o.set D a (D.lgv z) →
    Fin.snoc y v' ∈ o.set D a (D.lgv z) → v = v') ∧
  (∀ y ∈ D.hullPolydisc X z, y ∈ X → ∀ v, Fin.snoc y v ∈ o.set D a (D.lgv z) → v = c.focus y) ∧
  (∀ y ∈ D.hullPolydisc X z, ∀ v, Fin.snoc y v ∈ o.set D a (D.lgv z) →
    D.lg v = D.lg (y c.coord)) ∧
  (∀ y ∈ D.hullPolydisc X z, ∀ y' ∈ D.hullPolydisc X z, (∀ j, j ≠ c.coord → y j = y' j) →
    ∀ v v', Fin.snoc y v ∈ o.set D a (D.lgv z) → Fin.snoc y' v' ∈ o.set D a (D.lgv z) → v = v')

end TKVFModel

end PseudoExp.Section2
