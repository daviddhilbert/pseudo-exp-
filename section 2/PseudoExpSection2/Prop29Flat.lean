module

public import PseudoExpSection2.Prop29
public import PseudoExpSection2.FlatQE

/-!
# Proposition 2.9 for `TCVF^♭`

**Proposition 2.9** (`TKVFModel.prop_2_9`): in a model `M^♭` of `TCVF^♭`, every subset of `K^m`
definable with parameters (from `VF` and from `Γ`) is `L_exp(K)`-definable in `K`, with
parameters from `K`.

The proof is the paper's: by quantifier elimination (Theorem 2.5, `theorem_2_5`) the set is
defined by a quantifier-free `L_TΓ^♭`-formula. Its translation into `L_TK` is a formula of the
fragment `FragQF`: a term of sort `Γ` becomes a value term (`IsGTerm`), so `π` is applied only to
value terms. The core of the proposition (`prop_2_9_qf`) then applies.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

/-! ### Quantifier-free formulas of `L_TΓ^♭` are in the fragment -/

/-- Value terms are terms of the fragment. -/
theorem IsGTerm.isFrag {m p : ℕ} : {t : (LTK L).Term (Fin m ⊕ Fin p)} → IsGTerm t → IsFrag t
  | _, .param j => IsFrag.var _
  | _, .vv ts h => IsFrag.vv ts h
  | _, .funL f ts h => IsFrag.funL f ts (fun i => (h i).isFrag)
  | _, .exp ts h => IsFrag.exp ts h.isFrag
  | _, .log ts h => IsFrag.log ts h.isFrag

/-- Terms of sort `VF` go to the fragment, terms of sort `Γ` to value terms. -/
@[expose] def SortOK {m p : ℕ} : FSort → (LTK L).Term (Fin m ⊕ Fin p) → Prop
  | .vf, t => IsFrag t
  | .g, t => IsGTerm t

theorem SortOK.isFrag {m p : ℕ} {s : FSort} {t : (LTK L).Term (Fin m ⊕ Fin p)} (h : SortOK s t) :
    IsFrag t := by
  cases s
  · exact h
  · exact IsGTerm.isFrag h

theorem sortOK_toTKr {m p nv ng : ℕ} (ev : Fin nv → Fin m ⊕ Fin p) (eg : Fin ng → Fin m ⊕ Fin p)
    (heg : ∀ j, ∃ k, eg j = Sum.inr k) {s : FSort} (t : FTerm L nv ng s) :
    SortOK s (t.toTKr ev eg) := by
  induction t with
  | varV i => exact IsFrag.var _
  | varG j =>
    obtain ⟨k, hk⟩ := heg j
    show IsGTerm (Term.var (eg j))
    rw [hk]
    exact IsGTerm.param k
  | funV f ts ih => exact IsFrag.funL f _ ih
  | funG f ts ih => exact IsGTerm.funL f _ ih
  | vv t ih => exact IsGTerm.vv (fun _ => t.toTKr ev eg) ih
  | ac t ih => exact IsFrag.ac (fun _ => t.toTKr ev eg) ih
  | pi t ih => exact IsFrag.pi (fun _ => t.toTKr ev eg) ih
  | expV t ih => exact IsFrag.exp (fun _ => t.toTKr ev eg) ih
  | logV t ih => exact IsFrag.log (fun _ => t.toTKr ev eg) ih
  | expG t ih => exact IsGTerm.exp (fun _ => t.toTKr ev eg) ih
  | logG t ih => exact IsGTerm.log (fun _ => t.toTKr ev eg) ih

/-- The translation of a quantifier-free `L_TΓ^♭`-formula, with its `Γ`-variables sent to
parameters, is a formula of the fragment. -/
theorem fragQF_toTKr {m p nv ng : ℕ} (ev : Fin nv → Fin m ⊕ Fin p) (eg : Fin ng → Fin m ⊕ Fin p)
    (heg : ∀ j, ∃ k, eg j = Sum.inr k) {φ : FForm L nv ng} (hφ : φ.IsQF) :
    FragQF (φ.toTKr ev eg) := by
  induction hφ with
  | falsum => exact FragQF.falsum
  | equal t t' =>
    exact FragQF.equal (sortOK_toTKr ev eg heg t).isFrag (sortOK_toTKr ev eg heg t').isFrag
  | relV R ts => exact FragQF.rel (Sum.inl R) (fun i => sortOK_toTKr ev eg heg (ts i))
  | relG R ts => exact FragQF.rel (Sum.inl R) (fun i => (sortOK_toTKr ev eg heg (ts i)).isFrag)
  | K t => exact FragQF.rel (kSym L) (fun _ => sortOK_toTKr ev eg heg t)
  | imp _ _ ih₁ ih₂ => exact FragQF.imp ih₁ ih₂

/-! ### Proposition 2.9 -/

/-- The `VF`-variables of `φ(X, a, c)`: first the coordinates `X`, then the `VF`-parameters. -/
@[expose] def evP (m pv pg : ℕ) : Fin (m + pv) → Fin m ⊕ Fin (pv + pg) :=
  Fin.addCases Sum.inl (fun j => Sum.inr (Fin.castAdd pg j))

/-- The `Γ`-variables of `φ(X, a, c)`: the `Γ`-parameters. -/
@[expose] def egP (m pv pg : ℕ) : Fin pg → Fin m ⊕ Fin (pv + pg) :=
  fun j => Sum.inr (Fin.natAdd pv j)

theorem comp_evP {α : Type*} {m pv pg : ℕ} (X : Fin m → α) (a : Fin pv → α) (c : Fin pg → α) :
    Sum.elim X (Fin.append a c) ∘ evP m pv pg = Fin.append X a := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp [evP]
  · simp [evP]

theorem comp_egP {α : Type*} {m pv pg : ℕ} (X : Fin m → α) (a : Fin pv → α) (c : Fin pg → α) :
    Sum.elim X (Fin.append a c) ∘ egP m pv pg = c := by
  funext j
  simp [egP]

namespace TKVFModel

/-- **Proposition 2.9**: in the model `M^♭` of `TCVF^♭`, a subset of `K^m` defined by a formula
`φ(X, a, c)` of `L_TΓ^♭`, with parameters `a` from `VF` and `c` from `Γ = K`, is
`L_exp(K)`-definable in `K` (with parameters from `K`). Assumes the cited inputs of the core
(`MarkerSteinhornTame`, `TheoremA`, `Prop58b`, `Lemma328`, `CellCover`) and of Theorem 2.5
(`TConvexQE`, `ResidualStep`, `ValuationalStep`). -/
theorem prop_2_9 (hMS : MarkerSteinhornTame.{u, u, u} T hT.terms) (hA : TheoremA hT hexp)
    (h58 : Prop58b hT hexp) (h328 : Lemma328 hT hexp) (hcell : CellCover T hT.terms)
    {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    (D : TKVFModel hT hexp M) {m pv pg : ℕ} (φ : FForm L (m + pv) pg) (a : Fin pv → M)
    (c : Fin pg → M) (hc : ∀ j, c j ∈ D.K) :
    D.EDef {X : Fin m → D.kSubstructure | letI := D.toLTKStructure
      φ.Realize (Fin.append (fun i => (X i : M)) a) c} := by
  letI := D.toLTKStructure
  obtain ⟨ψ, hψ, hequiv⟩ := theorem_2_5 hT hexp hTc hres hval φ
  have hset : {X : Fin m → D.kSubstructure |
      φ.Realize (Fin.append (fun i => (X i : M)) a) c} =
      D.tkSet (ψ.toTKr (evP m pv pg) (egP m pv pg)) (Fin.append a c) := by
    ext X
    show φ.Realize _ c ↔
      (ψ.toTKr (evP m pv pg) (egP m pv pg)).Realize (Sum.elim (fun i => (X i : M)) (Fin.append a c))
    rw [hequiv M D.models_TKVF _ c hc, FForm.realize_toTKr _ _ _ hψ, comp_evP, comp_egP]
  rw [hset]
  exact prop_2_9_qf hMS hA h58 h328 hcell D (Fin.append a c) _
    (fragQF_toTKr _ _ (fun j => ⟨_, rfl⟩) hψ)

end TKVFModel

end PseudoExp.Section2
