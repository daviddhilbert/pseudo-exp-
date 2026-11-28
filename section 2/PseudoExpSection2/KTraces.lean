module

public import PseudoExpSection2.KResidue

/-!
# Lemma 2.7: traces on `K` of quantifier-free formulas without `vv, ac, π, exp, log`

Lemma 2.7 of the paper: let `φ(X, a)` be a quantifier-free formula, with `VF`-variables `X` and
parameters `a`, in which none of `vv, ac, π, exp, log` occurs. Then the set
`A = {x ∈ K^m | φ(x, a)}` is `L_T(K)`-definable in `K`.

Here `φ` is a quantifier-free formula of `L_T + K` (`LK L`), with parameters `a : Fin p → VF`.

The proof uses the theorem of Marker and Steinhorn (1994), taken as the cited hypothesis
`MarkerSteinhornTame`: over an elementary substructure that is tame (every bounded element has a
standard part), the trace of a definable set is definable with parameters from the substructure.
The tameness of `K` in `VF` is proved here (`isTameIn_K`), from `𝒪 = K + 𝔪`; this is the
paper's remark that `𝒪` is the convex hull of the elementary submodel `K`.

The induction runs over the quantifier-free formula:

* `L_T`-atoms: Marker–Steinhorn;
* `K(t(X))`: the projection of the trace of the graph `t(X) = Y`;
* falsum and implication: Boolean operations.

Saturation is not used.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u v w

/-! ### Tameness and the cited theorem -/

/-- `S` is tame in `M`: every element of `M` bounded by `S` has a standard part in `S`. -/
@[expose] def IsTameIn {M : Type*} [Field M] [LinearOrder M] (S : Set M) : Prop :=
  ∀ x : M, (∃ a ∈ S, ∃ b ∈ S, a ≤ x ∧ x ≤ b) → ∃ s ∈ S, ∀ ε ∈ S, 0 < ε → |x - s| < ε

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] (D : SignedValuedData M)

/-- Elements of `𝔪` are smaller than every positive element of `K`. -/
theorem abs_lt_of_abs_vv_lt_one {m ε : M} (hm : |D.vv m| < 1) (hε : ε ∈ D.K) (hε0 : 0 < ε) :
    |m| < ε := by
  by_contra h
  have h1 : |ε| ≤ |m| := by rw [abs_of_pos hε0]; exact not_lt.mp h
  have := D.vv_mono h1
  rw [D.vv_abs, D.vv_abs, D.abs_vv_of_mem hε hε0.ne'] at this
  linarith

/-- `K` is tame in `VF`. -/
theorem isTameIn_K : IsTameIn (D.K : Set M) := by
  intro x hx
  have hO : x ∈ (D.valuationSubring : Set M) := by
    rw [D.valuationSubring_eq_convexHull]; exact hx
  obtain ⟨k, hk, hm⟩ := D.exists_mem_K_abs_vv_sub_lt ((D.mem_valuationSubring_iff x).mp hO)
  exact ⟨k, hk, fun ε hε hε0 => D.abs_lt_of_abs_vv_lt_one hm hε hε0⟩

end SignedValuedData

variable {L : Language.{u, v}}

/-- The theorem of Marker and Steinhorn (1994), as a cited hypothesis: if `S` is a tame elementary
substructure of a model `M` of `T`, then the trace on `S` of a set definable in `M` (with
parameters from `M`) is definable in `S` with parameters from `S`. -/
def MarkerSteinhornTame (T : L.Theory) (F : OrderedFieldTerms L) : Prop :=
  ∀ (M : Type w) [Field M] [LinearOrder M] [IsStrictOrderedRing M] [L.Structure M] [M ⊨ T],
    InterpretsOrderedFieldTerms (A := M) F →
    ∀ (S : L.Substructure M), S.IsElementary → IsTameIn (S : Set M) →
    ∀ {m : ℕ} (B : Set (Fin m → M)), (Set.univ : Set M).Definable L B →
      (Set.univ : Set S).Definable L {x : Fin m → S | (fun i => (x i : M)) ∈ B}

/-! ### The language `L_T + K` -/

/-- The predicate `K`, alone. -/
inductive KOnlyRel : ℕ → Type
  | K : KOnlyRel 1

/-- The language with the single unary predicate `K`. -/
@[expose] def kOnly : Language.{0, 0} := ⟨fun _ => Empty, KOnlyRel⟩

/-- `L_T + K`: the symbols of `L_TK` other than `vv, ac, π, exp, log`. -/
abbrev LK (L : Language.{u, v}) : Language := L.sum kOnly

/-- The structure of `L_T + K` given by a set `K`. -/
@[instance_reducible, expose]
def kOnlyStructure {M : Type*} (K : Set M) : kOnly.Structure M where
  funMap {_n} f := Empty.elim f
  RelMap {n} r x := match n, r, x with
    | _, KOnlyRel.K, x => x 0 ∈ K

/-- An `L_T + K`-term is an `L_T`-term, since `K` is a relation. -/
@[expose] def LK.toL {β : Type*} : (LK L).Term β → L.Term β
  | .var b => .var b
  | .func (Sum.inl f) ts => .func f (fun i => LK.toL (ts i))
  | .func (Sum.inr f) _ => Empty.elim f

theorem LK.realize_toL {M : Type*} [L.Structure M] [kOnly.Structure M] {β : Type*}
    (t : (LK L).Term β) (v : β → M) : (LK.toL t).realize v = t.realize v := by
  induction t with
  | var b => rfl
  | func f ts ih =>
    rcases f with f | f
    · simp only [LK.toL, Term.realize_func, ih]
      rfl
    · exact Empty.elim f

/-! ### The lemma -/

variable {T : L.Theory} {E : Type w} [Field E] {hT : Hypogenous T E} {Texp : (Lexp L).Theory}
  {hexp : Epigenous T Texp hT.terms}

namespace TKVFModel

variable {M : Type w} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M] (D : TKVFModel hT hexp M)

/-- The trace on `K^m` of a set of `m`-tuples of `VF`. -/
@[expose] def kTrace {m : ℕ} (B : Set (Fin m → M)) : Set (Fin m → D.kSubstructure) :=
  {x | (fun i => (x i : M)) ∈ B}

theorem definable_kTrace (hMS : MarkerSteinhornTame.{u, v, w} T hT.terms) {m : ℕ}
    {B : Set (Fin m → M)} (hB : (Set.univ : Set M).Definable L B) :
    (Set.univ : Set D.kSubstructure).Definable L (D.kTrace B) := by
  have : M ⊨ T := D.models_T
  exact hMS M D.interprets_terms D.kSubstructure D.kSubstructure_isElementary D.isTameIn_K B hB

omit [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M] [OrderTopology M] in
/-- A set defined by an `L_T`-formula with parameters from `VF` is definable over `VF`. -/
theorem definable_of_formula {m p : ℕ} (a : Fin p → M) (θ : L.Formula (Fin m ⊕ Fin p)) :
    (Set.univ : Set M).Definable L {x : Fin m → M | θ.Realize (Sum.elim x a)} := by
  rw [Set.definable_iff_exists_formula_sum]
  refine ⟨θ.relabel (Sum.elim Sum.inr (fun j => Sum.inl ⟨a j, Set.mem_univ _⟩)), ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext z
  rcases z with i | j <;> rfl

/-- Lemma 2.7: the trace on `K^m` of a quantifier-free `L_T + K`-formula with parameters from
`VF` is `L_T`-definable in `K`, with parameters from `K`. -/
theorem lemma_2_7 (hMS : MarkerSteinhornTame.{u, v, w} T hT.terms) {m p : ℕ} (a : Fin p → M)
    (φ : (LK L).Formula (Fin m ⊕ Fin p)) (hφ : φ.IsQF) :
    letI := kOnlyStructure (D.K : Set M)
    (Set.univ : Set D.kSubstructure).Definable L
      (D.kTrace {x | φ.Realize (Sum.elim x a)}) := by
  let _ := kOnlyStructure (D.K : Set M)
  have hr : ∀ (x : Fin m → M), Sum.elim (Sum.elim x a) (default : Fin 0 → M) =
      Sum.elim x a ∘ (Sum.elim id Fin.elim0 : (Fin m ⊕ Fin p) ⊕ Fin 0 → Fin m ⊕ Fin p) := by
    intro x
    funext z
    rcases z with z | i
    · rfl
    · exact i.elim0
  induction hφ with
  | falsum =>
    convert (Set.definable_empty : (Set.univ : Set D.kSubstructure).Definable L _) using 1
    ext x
    simp [kTrace, Formula.Realize, BoundedFormula.Realize]
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ =>
      let θ : L.Formula (Fin m ⊕ Fin p) :=
        Term.equal (LK.toL (t₁.relabel (Sum.elim id Fin.elim0)))
          (LK.toL (t₂.relabel (Sum.elim id Fin.elim0)))
      convert D.definable_kTrace hMS (definable_of_formula a θ) using 2
      ext x
      simp only [Set.mem_ofPred_eq]
      show BoundedFormula.Realize (Term.bdEqual t₁ t₂) (Sum.elim x a) default ↔
        θ.Realize (Sum.elim x a)
      rw [BoundedFormula.realize_bdEqual, Formula.realize_equal, LK.realize_toL, LK.realize_toL,
        Term.realize_relabel, Term.realize_relabel, hr]
    | rel R ts =>
      rcases R with R | R
      · let θ : L.Formula (Fin m ⊕ Fin p) :=
          Relations.formula R (fun i => LK.toL ((ts i).relabel (Sum.elim id Fin.elim0)))
        convert D.definable_kTrace hMS (definable_of_formula a θ) using 2
        ext x
        simp only [Set.mem_ofPred_eq]
        show RelMap ((LHom.sumInl : L →ᴸ LK L).onRelation R)
          (fun i => (ts i).realize (Sum.elim (Sum.elim x a) default)) ↔ θ.Realize (Sum.elim x a)
        rw [LHom.map_onRelation, Formula.realize_rel]
        simp only [LK.realize_toL, Term.realize_relabel, hr]
      · cases R
        -- the atom `K(t(x, a))`
        let t : L.Term (Fin m ⊕ Fin p) := LK.toL ((ts 0).relabel (Sum.elim id Fin.elim0))
        let θ : L.Formula (Fin (m + 1) ⊕ Fin p) :=
          Term.equal (Term.var (Sum.inl (Fin.last m)))
            (t.relabel (Sum.elim (fun i => Sum.inl (Fin.castSucc i)) Sum.inr))
        have hB := D.definable_kTrace hMS (definable_of_formula a θ)
        have himg := hB.image_comp (Fin.castSucc : Fin m → Fin (m + 1))
        have ht : ∀ x : Fin m → M, t.realize (Sum.elim x a) =
            (ts 0).realize (Sum.elim (Sum.elim x a) (default : Fin 0 → M)) := by
          intro x
          simp only [t, LK.realize_toL, Term.realize_relabel, hr]
        have hcomp : ∀ (x : Fin m → D.kSubstructure) (y : D.kSubstructure),
            (Sum.elim (fun i => ((Fin.snoc (α := fun _ => D.kSubstructure) x y i :
              D.kSubstructure) : M)) a ∘
              Sum.elim (fun i => Sum.inl (Fin.castSucc i)) Sum.inr) =
            Sum.elim (fun i => (x i : M)) a := by
          intro x y
          funext z
          rcases z with i | j
          · simp
          · rfl
        convert himg using 1
        ext x
        simp only [kTrace, Set.mem_ofPred_eq, Set.mem_image, θ, Formula.realize_equal,
          Term.realize_var, Term.realize_relabel, Sum.elim_inl]
        constructor
        · intro hx
          have hK : (ts 0).realize (Sum.elim (Sum.elim (fun i => (x i : M)) a)
              (default : Fin 0 → M)) ∈ (D.K : Set M) := hx
          refine ⟨Fin.snoc x ⟨_, hK⟩, ?_, ?_⟩
          · simp only [Fin.snoc_last]
            rw [hcomp, ht]
          · funext i
            simp
        · rintro ⟨z, hz, rfl⟩
          have hc2 : (Sum.elim (fun i => ((z i : D.kSubstructure) : M)) a ∘
              Sum.elim (fun i => Sum.inl (Fin.castSucc i)) Sum.inr) =
              Sum.elim (fun i => (((z ∘ Fin.castSucc) i : D.kSubstructure) : M)) a := by
            funext w
            rcases w with i | j <;> rfl
          rw [hc2] at hz
          show (ts 0).realize _ ∈ (D.K : Set M)
          rw [← ht, ← hz]
          exact (z (Fin.last m)).2
  | imp h₁ h₂ ih₁ ih₂ =>
    rename_i φ₁ φ₂
    convert ih₁.compl.union ih₂ using 1
    ext x
    simp only [kTrace, Set.mem_ofPred_eq, Formula.Realize, BoundedFormula.Realize,
      Set.mem_union, Set.mem_compl_iff]
    tauto

end TKVFModel

end PseudoExp.Section2
