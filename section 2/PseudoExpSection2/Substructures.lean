module

public import PseudoExpSection2.TKVFModels

/-!
# Substructures of models of `TKVF` (the claim after Definition 2.11)

After Definition 2.11 the paper notes that `TKVF` is a universal theory, since `K` and `Γ` are now
one and the same. So every substructure of a model of `TKVF` is a model, in particular every
definable closure. Following decision D6, the claim is formalized semantically:
`TKVF.substructure_models` says that every `L_TK`-substructure of a model of `TKVF` is a model.

The proof goes through the axioms of `TKVF` one by one.

* The axioms that are universal closures of quantifier-free formulas hold in substructures, by
  `IsQF.realize_embedding`.
* The sentences of `T` hold in the `L_T`-reduct of a substructure because `T` is universal. Since
  `T` also eliminates quantifiers, the reduct is an elementary `L_T`-substructure
  (generalized Euler's `elementaryEmbeddingOfQE`). This transfers the power scheme and the
  T-convexity scheme, which contain arbitrary `L_T`-formulas.
* The `K`-points of a substructure form an `L_exp`-substructure of the `K`-points of the model.
  Since `T_exp` is universal, they form a model of `T_exp`.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u v w

variable {L : Language.{u, v}}

/-- An embedding of `L'`-structures is an embedding of their reducts along `g : L →ᴸ L'`. -/
@[expose] def embeddingReduct {L' : Language} (g : L →ᴸ L') {M N : Type*} [L'.Structure M]
    [L'.Structure N] (f : M ↪[L'] N) :
    letI := g.reduct M
    letI := g.reduct N
    M ↪[L] N :=
  letI := g.reduct M
  letI := g.reduct N
  { toFun := f
    inj' := f.injective
    map_fun' := fun F x => f.map_fun (g.onFunction F) x
    map_rel' := fun r x => f.map_rel (g.onRelation r) x }

/-! ### Quantifier-free formulas -/

section QF

variable {L' : Language} {V : Type*}

theorem isQF_equal (a b : L'.Term V) : (Term.equal a b).IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF

theorem isQF_formula₁ (r : L'.Relations 1) (a : L'.Term V) : (Relations.formula₁ r a).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF

theorem isQF_formula₂ (r : L'.Relations 2) (a b : L'.Term V) :
    (Relations.formula₂ r a b).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF

theorem isQF_foldr_inf {α : Type*} {n : ℕ} (l : List (L'.BoundedFormula α n))
    (h : ∀ φ ∈ l, φ.IsQF) : (l.foldr (· ⊓ ·) ⊤).IsQF := by
  induction l with
  | nil => exact BoundedFormula.IsQF.top
  | cons φ l ih =>
    exact (h φ List.mem_cons_self).inf (ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))

theorem isQF_iInf {β : Type*} [Finite β] (f : β → L'.Formula V) (h : ∀ b, (f b).IsQF) :
    (Formula.iInf f).IsQF := by
  simp only [Formula.iInf, BoundedFormula.iInf]
  refine isQF_foldr_inf _ fun φ hφ => ?_
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hφ
  exact h b

variable (F : OrderedFieldTerms L)

theorem isQF_leF (a b : (LTK L).Term V) : (leF F a b).IsQF := isQF_formula₂ _ _ _
theorem isQF_ltF (a b : (LTK L).Term V) : (ltF F a b).IsQF :=
  (isQF_leF F a b).inf (isQF_equal a b).not
theorem isQF_KF (a : (LTK L).Term V) : (KF a).IsQF := isQF_formula₁ _ _
theorem isQF_absLeOneF (a : (LTK L).Term V) : (absLeOneF F a).IsQF :=
  (isQF_leF F _ _).inf (isQF_leF F _ _)
theorem isQF_absLtOneF (a : (LTK L).Term V) : (absLtOneF F a).IsQF :=
  (isQF_ltF F _ _).inf (isQF_ltF F _ _)
theorem isQF_absEqOneF (a : (LTK L).Term V) : (absEqOneF F a).IsQF :=
  (isQF_equal _ _).sup (isQF_equal _ _)
theorem isQF_neZeroF (a : (LTK L).Term V) : (neZeroF F a).IsQF := (isQF_equal _ _).not

end QF

/-- Proves `IsQF` for the formulas built from the builders of `L_TK`. -/
macro "qf_tac" : tactic => `(tactic| repeat' (first
  | apply BoundedFormula.IsQF.imp | apply BoundedFormula.IsQF.inf
  | apply BoundedFormula.IsQF.sup | apply BoundedFormula.IsQF.not
  | apply isQF_equal | apply isQF_leF | apply isQF_ltF | apply isQF_KF
  | apply isQF_absLeOneF | apply isQF_absLtOneF | apply isQF_absEqOneF | apply isQF_neZeroF
  | apply isQF_iInf | exact BoundedFormula.isQF_bot | exact BoundedFormula.IsQF.falsum | intro))

/-! ### Transfer of formulas between a substructure and the model -/

section Transfer

variable {M : Type w} [(LTK L).Structure M] (N : (LTK L).Substructure M)

/-- `φ` has the same truth value in `N` and in `M` at every tuple of `N`. -/
def Transfers {V : Type*} (φ : (LTK L).Formula V) : Prop :=
  ∀ xs : V → N, φ.Realize xs ↔ φ.Realize (fun i => (xs i : M))

variable {N}

theorem transfers_of_isQF {V : Type*} {φ : (LTK L).Formula V} (h : φ.IsQF) : Transfers N φ := by
  intro xs
  have h1 := h.realize_embedding N.subtype (v := xs) (xs := (default : Fin 0 → N))
  rw [Unique.eq_default (N.subtype ∘ (default : Fin 0 → N))] at h1
  exact h1.symm

theorem Transfers.imp {V : Type*} {φ ψ : (LTK L).Formula V} (h₁ : Transfers N φ)
    (h₂ : Transfers N ψ) : Transfers N (φ.imp ψ) := by
  intro xs
  simp only [Formula.realize_imp, h₁ xs, h₂ xs]

theorem Transfers.inf {V : Type*} {φ ψ : (LTK L).Formula V} (h₁ : Transfers N φ)
    (h₂ : Transfers N ψ) : Transfers N (φ ⊓ ψ) := by
  intro xs
  simp only [Formula.realize_inf, h₁ xs, h₂ xs]

theorem transfers_liftF [L.Structure M] [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn M]
    [L.Structure N] [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn N] (e : N ↪ₑ[L] M)
    (he : ∀ x, e x = (x : M)) {α V : Type*} (ψ : L.Formula α) (g : α → V) :
    Transfers N (liftF ψ g) := by
  intro xs
  rw [realize_liftF, realize_liftF, ← e.map_formula]
  apply iff_of_eq
  congr 1
  funext a
  exact he _

theorem transfers_graphF [L.Structure M] [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn M]
    [L.Structure N] [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn N] (e : N ↪ₑ[L] M)
    (he : ∀ x, e x = (x : M)) {V : Type*} (φ : L.Formula (Option (Fin 1))) (a b : V) :
    Transfers N (graphF φ a b) :=
  transfers_liftF e he φ _

theorem model_closeAll_of_transfers {k : ℕ} {φ : (LTK L).Formula (Fin k)} (h : Transfers N φ)
    (hM : M ⊨ closeAll φ) : N ⊨ closeAll φ := by
  rw [model_closeAll_iff] at hM ⊢
  intro xs
  exact (h xs).mpr (hM _)

/-! ### Interpretations in a substructure -/

theorem tkK_coe (y : N) : tkK L y ↔ tkK L (y : M) := by
  simp only [tkK]
  apply iff_of_eq
  show RelMap (kSym L) (fun i => ((![y] i : N) : M)) = RelMap (kSym L) ![(y : M)]
  congr 1
  funext i
  fin_cases i
  rfl

theorem tkFun_coe (s : TKFunctions 1) (y : N) : ((tkFun L s y : N) : M) = tkFun L s (y : M) := by
  show funMap (tkSym L s) (fun i => ((![y] i : N) : M)) = funMap (tkSym L s) ![(y : M)]
  congr 1
  funext i
  fin_cases i
  rfl

theorem realize_closedTerm_mem (t : (LTK L).Term Empty) : t.realize Empty.elim ∈ N :=
  t.realize_mem (S := N) _ (fun e => e.elim)

end Transfer

/-! ### The `K`-points of a substructure -/

/-- If `K` is a model of `T_exp` in `M`, it is one in every substructure `N`: the `K`-points of `N`
form an `L_exp`-substructure of the `K`-points of `M`, and `T_exp` is universal. -/
theorem relTexp_substructure {Texp : (Lexp L).Theory} [Texp.IsUniversal] {M : Type w}
    [(LTK L).Structure M] [L.Structure M] [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn M]
    (N : (LTK L).Substructure M) [L.Structure N] [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn N]
    (hι : ∀ {n} (f : L.Functions n) (x : Fin n → N),
      ((funMap f x : N) : M) = funMap f (fun i => (x i : M)))
    (hιr : ∀ {n} (r : L.Relations n) (x : Fin n → N),
      RelMap r (fun i => (x i : M)) ↔ RelMap r x)
    (SM : Set M) (SN : Set N) (hSMdef : ∀ x, x ∈ SM ↔ tkK L x) (hSNdef : ∀ x, x ∈ SN ↔ tkK L x)
    (hcl : ∀ {n} (f : L.Functions n) (x : Fin n → M), (∀ i, x i ∈ SM) → funMap f x ∈ SM)
    (hex : ∀ x ∈ SM, tkFun L .exp x ∈ SM) (hlo : ∀ x ∈ SM, tkFun L .log x ∈ SM)
    (hrel : ∀ φ ∈ Texp, M ⊨ relTexpAx L φ) : ∀ φ ∈ Texp, N ⊨ relTexpAx L φ := by
  intro φ hφ
  have hmem : ∀ y : N, y ∈ SN ↔ (y : M) ∈ SM := fun y => by
    rw [hSNdef, hSMdef, tkK_coe]
  have hSN : ∀ {n} (f : L.Functions n) (x : Fin n → N), (∀ i, x i ∈ SN) → funMap f x ∈ SN := by
    intro n f x hx
    rw [hmem, hι]
    exact hcl f _ (fun i => (hmem _).mp (hx i))
  have hexN : ∀ x ∈ SN, tkFun L .exp x ∈ SN := by
    intro x hx
    rw [hmem, tkFun_coe]
    exact hex _ ((hmem _).mp hx)
  have hloN : ∀ x ∈ SN, tkFun L .log x ∈ SN := by
    intro x hx
    rw [hmem, tkFun_coe]
    exact hlo _ ((hmem _).mp hx)
  have hKM := models_K_of_relTexp SM hcl hex hlo (fun x => (hSMdef x).symm) hrel
  let _ := expStructureOn SM hcl (tkFun L .exp) (tkFun L .log) hex hlo
  let _ := expStructureOn SN hSN (tkFun L .exp) (tkFun L .log) hexN hloN
  let emb : SN ↪[Lexp L] SM :=
    { toFun := fun y => ⟨((y : N) : M), (hmem _).mp y.2⟩
      inj' := by
        intro y z h
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun w : SM => (w : M)) h
      map_fun' := by
        intro n f x
        rcases f with f | f
        · exact Subtype.ext (hι f _)
        · cases f <;> exact Subtype.ext (tkFun_coe _ _)
      map_rel' := by
        intro n r x
        rcases r with r | r
        · exact hιr r _
        · exact r.elim }
  have hKN : SN ⊨ Texp := Theory.IsUniversal.models_of_embedding emb
  obtain ⟨hfun, hrel'⟩ := expStructureOn_compat SN hSN hexN hloN
  exact (model_relativizeMap_iff (expToTK L) (kSym L) (fun x => (hSNdef x).symm) hfun hrel'
    φ).mpr (Theory.realize_sentence_of_mem Texp hφ)

/-! ### The theorem -/

variable {T : L.Theory} {E : Type w} [Field E] (hT : Hypogenous T E) {Texp : (Lexp L).Theory}
  (hexp : Epigenous T Texp hT.terms)

include hexp in
/-- The claim after Definition 2.11: every substructure of a model of `TKVF` is a model of
`TKVF`. -/
theorem TKVF.substructure_models {M : Type w} [(LTK L).Structure M] (h : M ⊨ TKVF hT Texp)
    (N : (LTK L).Substructure M) : N ⊨ TKVF hT Texp := by
  let _ : L.Structure M := (LHom.sumInl : L →ᴸ LTK L).reduct M
  let _ : L.Structure N := (LHom.sumInl : L →ᴸ LTK L).reduct N
  obtain ⟨_, _, _, hF⟩ := hasOrderedFieldStructure_of_models_TKVF hT h
  have hM : TKProps hT Texp M := (models_TKVF_iff_props hT Texp hF).mp h
  have : M ⊨ T := hM.models_T
  have : T.IsUniversal := hT.universal
  let ι : N ↪[L] M := embeddingReduct _ N.subtype
  have : N ⊨ T := Theory.IsUniversal.models_of_embedding ι
  have : Nonempty N :=
    ⟨⟨_, realize_closedTerm_mem (N := N) ((LHom.sumInl : L →ᴸ LTK L).onTerm hT.terms.zero)⟩⟩
  have : Nonempty M := ⟨0⟩
  let e : N ↪ₑ[L] M := elementaryEmbeddingOfQE hT.qe ι
  have he : ∀ x, e x = (x : M) := fun _ => rfl
  refine ⟨fun σ hσ => ?_⟩
  have hσM : M ⊨ σ := Theory.realize_sentence_of_mem (TKVF hT Texp) hσ
  rcases hσ with ((((hσ | hσ) | hσ) | hσ) | hσ) | hσ
  · -- the sentences of `T`
    obtain ⟨τ, hτ, rfl⟩ := hσ
    exact (LHom.realize_onSentence N _ τ).mpr (Theory.realize_sentence_of_mem T hτ)
  · -- closure of `K` under the function symbols of `L_T`
    obtain ⟨⟨n, f⟩, rfl⟩ := hσ
    refine model_closeAll_of_transfers (transfers_of_isQF ?_) hσM
    qf_tac
  · -- the single axioms
    obtain ⟨a, rfl⟩ := hσ
    cases a <;>
    · refine model_closeAll_of_transfers (transfers_of_isQF ?_) hσM
      qf_tac
  · -- the relativized sentences of `T_exp`
    obtain ⟨⟨φ, hφ⟩, rfl⟩ := hσ
    have : Texp.IsUniversal := hexp.universal
    exact relTexp_substructure N (fun f x => ι.map_fun f x) (fun r x => ι.map_rel r x)
      {x | tkK L x} {x | tkK L x} (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      hM.closed (hM.single .expMem) (hM.single .logMem) hM.relTexp φ hφ
  · -- the T-convexity scheme
    obtain ⟨φ, rfl⟩ := hσ
    simp only [tconvexAx, Sentence.realize_imp, Sentence.realize_inf] at hσM ⊢
    rintro ⟨htot, hcont⟩
    have htot' : M ⊨ totS φ := by
      rw [totS, LHom.realize_onSentence] at htot ⊢
      exact (e.map_sentence _).mp htot
    have hcont' : M ⊨ contS hT.terms φ := by
      rw [contS, LHom.realize_onSentence] at hcont ⊢
      exact (e.map_sentence _).mp hcont
    refine model_closeAll_of_transfers ?_ (hσM ⟨htot', hcont'⟩)
    exact ((transfers_of_isQF (isQF_absLeOneF _ _)).inf (transfers_graphF e he φ _ _)).imp
      (transfers_of_isQF (isQF_absLeOneF _ _))
  · -- the power scheme
    obtain ⟨e', rfl⟩ := hσ
    refine model_closeAll_of_transfers ?_ hσM
    exact (((((transfers_of_isQF (isQF_KF _)).inf (transfers_of_isQF (isQF_ltF _ _ _))).inf
      (transfers_of_isQF (isQF_equal _ _))).inf (transfers_liftF e he _ _)).inf
      (transfers_liftF e he _ _)).imp (transfers_of_isQF (isQF_equal _ _))

end PseudoExp.Section2
