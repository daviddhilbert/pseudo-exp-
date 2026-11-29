module

public import PseudoExpSection2.LanguageTK

/-!
# The two-sorted language `L_TΓ^♭` (Definitions 2.1 and 2.2)

`L_TΓ^♭` has the sorts `VF` and `Γ` (`Γ` stands for `Γ_∞`, the value group with its middle
element). Its symbols are:

* `L_T` on `VF` (`funV`, `relV`) and a copy of `L_T` on `Γ` (`funG`, `relG`), which includes the
  ordered group structure of `Γ`;
* `vv : VF → Γ`, `ac : VF → VF`, `π : Γ → VF`;
* `exp`, `log` on `VF` (`expV`, `logV`) and on `Γ` (`expG`, `logG`);
* the predicate `K` on `VF`.

Terms and formulas are indexed by the numbers `nv`, `ng` of free variables of each sort
(`FTerm`, `FForm`); a quantifier adds a variable at the end.

**Models.** By (Ax^♭. 6), `acπ = ac ∘ π : Γ → K` is an `L_exp`-isomorphism. Identifying `Γ` with
`K` along `acπ` gives the interpretation of the proof of Theorem 2.13: a model `M` of `TKVF`
carries the `TCVF^♭`-model `M^♭` with sorts `VF = M` and `Γ = K`, with `vv`, `π` those of `M` and
`acπ = id`. The sorted formulas are interpreted in `M^♭` (`FForm.Realize`): the `Γ`-variables
range over `K`, and every symbol is read in the `L_TK`-structure of `M`. In a model of `TKVF`,
`K` is closed under the symbols of sort `Γ`, so this is a two-sorted structure.

`FForm.toTK` translates a sorted formula into an `L_TK`-formula in the variables
`Fin nv ⊕ Fin ng`, relativizing the `Γ`-quantifiers to `K` (`FForm.realize_toTK`).
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure

universe u

/-- The two sorts of `L_TΓ^♭`. -/
inductive FSort
  | vf
  | g
  deriving DecidableEq

variable (L : Language.{u, u})

/-- Terms of `L_TΓ^♭` of sort `s`, with `nv` free variables of sort `VF` and `ng` of sort `Γ`. -/
inductive FTerm (nv ng : ℕ) : FSort → Type u
  | varV (i : Fin nv) : FTerm nv ng .vf
  | varG (j : Fin ng) : FTerm nv ng .g
  | funV {n : ℕ} (f : L.Functions n) (ts : Fin n → FTerm nv ng .vf) : FTerm nv ng .vf
  | funG {n : ℕ} (f : L.Functions n) (ts : Fin n → FTerm nv ng .g) : FTerm nv ng .g
  | vv (t : FTerm nv ng .vf) : FTerm nv ng .g
  | ac (t : FTerm nv ng .vf) : FTerm nv ng .vf
  | pi (t : FTerm nv ng .g) : FTerm nv ng .vf
  | expV (t : FTerm nv ng .vf) : FTerm nv ng .vf
  | logV (t : FTerm nv ng .vf) : FTerm nv ng .vf
  | expG (t : FTerm nv ng .g) : FTerm nv ng .g
  | logG (t : FTerm nv ng .g) : FTerm nv ng .g

/-- Formulas of `L_TΓ^♭` with `nv` free variables of sort `VF` and `ng` of sort `Γ`. -/
inductive FForm : ℕ → ℕ → Type u
  | falsum {nv ng : ℕ} : FForm nv ng
  | equal {nv ng : ℕ} {s : FSort} (t t' : FTerm L nv ng s) : FForm nv ng
  | relV {nv ng n : ℕ} (R : L.Relations n) (ts : Fin n → FTerm L nv ng .vf) : FForm nv ng
  | relG {nv ng n : ℕ} (R : L.Relations n) (ts : Fin n → FTerm L nv ng .g) : FForm nv ng
  | K {nv ng : ℕ} (t : FTerm L nv ng .vf) : FForm nv ng
  | imp {nv ng : ℕ} (φ ψ : FForm nv ng) : FForm nv ng
  | allV {nv ng : ℕ} (φ : FForm (nv + 1) ng) : FForm nv ng
  | allG {nv ng : ℕ} (φ : FForm nv (ng + 1)) : FForm nv ng

variable {L}

/-- Quantifier-free formulas of `L_TΓ^♭`. -/
inductive FForm.IsQF : {nv ng : ℕ} → FForm L nv ng → Prop
  | falsum {nv ng : ℕ} : IsQF (FForm.falsum (nv := nv) (ng := ng))
  | equal {nv ng : ℕ} {s : FSort} (t t' : FTerm L nv ng s) : IsQF (.equal t t')
  | relV {nv ng n : ℕ} (R : L.Relations n) (ts : Fin n → FTerm L nv ng .vf) : IsQF (.relV R ts)
  | relG {nv ng n : ℕ} (R : L.Relations n) (ts : Fin n → FTerm L nv ng .g) : IsQF (.relG R ts)
  | K {nv ng : ℕ} (t : FTerm L nv ng .vf) : IsQF (.K t)
  | imp {nv ng : ℕ} {φ ψ : FForm L nv ng} : IsQF φ → IsQF ψ → IsQF (.imp φ ψ)

namespace FForm

variable {nv ng : ℕ}

/-- Negation. -/
@[expose] def neg (φ : FForm L nv ng) : FForm L nv ng := .imp φ .falsum

/-- Conjunction. -/
@[expose] def conj (φ ψ : FForm L nv ng) : FForm L nv ng := (FForm.imp φ ψ.neg).neg

/-- Disjunction. -/
@[expose] def disj (φ ψ : FForm L nv ng) : FForm L nv ng := .imp φ.neg ψ

/-- Truth. -/
@[expose] def verum : FForm L nv ng := (FForm.falsum).neg

/-- Finite conjunction. -/
@[expose] def allOf (l : List (FForm L nv ng)) : FForm L nv ng := l.foldr conj verum

/-- Finite disjunction. -/
@[expose] def anyOf (l : List (FForm L nv ng)) : FForm L nv ng := l.foldr disj .falsum

theorem IsQF.neg {φ : FForm L nv ng} (h : φ.IsQF) : φ.neg.IsQF := .imp h .falsum

theorem IsQF.conj {φ ψ : FForm L nv ng} (h : φ.IsQF) (h' : ψ.IsQF) : (φ.conj ψ).IsQF :=
  (IsQF.imp h h'.neg).neg

theorem IsQF.disj {φ ψ : FForm L nv ng} (h : φ.IsQF) (h' : ψ.IsQF) : (φ.disj ψ).IsQF :=
  .imp h.neg h'

theorem isQF_allOf (l : List (FForm L nv ng)) (h : ∀ φ ∈ l, φ.IsQF) : (allOf l).IsQF := by
  induction l with
  | nil => exact IsQF.falsum.neg
  | cons φ l ih =>
    exact (h φ List.mem_cons_self).conj (ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))

theorem isQF_anyOf (l : List (FForm L nv ng)) (h : ∀ φ ∈ l, φ.IsQF) : (anyOf l).IsQF := by
  induction l with
  | nil => exact IsQF.falsum
  | cons φ l ih =>
    exact (h φ List.mem_cons_self).disj (ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))

end FForm

/-! ### Semantics: `Γ` read as `K` -/

section Semantics

variable {M : Type*} [(LTK L).Structure M] {nv ng : ℕ}

/-- The value of a sorted term in `M^♭`. -/
@[expose] noncomputable def FTerm.realize (xv : Fin nv → M) (xg : Fin ng → M) :
    {s : FSort} → FTerm L nv ng s → M
  | _, .varV i => xv i
  | _, .varG j => xg j
  | _, .funV f ts => funMap (L := LTK L) (Sum.inl f) (fun i => (ts i).realize xv xg)
  | _, .funG f ts => funMap (L := LTK L) (Sum.inl f) (fun i => (ts i).realize xv xg)
  | _, .vv t => tkFun L .vv (t.realize xv xg)
  | _, .ac t => tkFun L .ac (t.realize xv xg)
  | _, .pi t => tkFun L .π (t.realize xv xg)
  | _, .expV t => tkFun L .exp (t.realize xv xg)
  | _, .logV t => tkFun L .log (t.realize xv xg)
  | _, .expG t => tkFun L .exp (t.realize xv xg)
  | _, .logG t => tkFun L .log (t.realize xv xg)

/-- Satisfaction of a sorted formula in `M^♭`; the `Γ`-quantifiers range over `K`. -/
@[expose] def FForm.Realize : {nv ng : ℕ} → FForm L nv ng → (Fin nv → M) → (Fin ng → M) → Prop
  | _, _, .falsum, _, _ => False
  | _, _, .equal t t', xv, xg => t.realize xv xg = t'.realize xv xg
  | _, _, .relV R ts, xv, xg =>
    RelMap (L := LTK L) (Sum.inl R) (fun i => (ts i).realize xv xg)
  | _, _, .relG R ts, xv, xg =>
    RelMap (L := LTK L) (Sum.inl R) (fun i => (ts i).realize xv xg)
  | _, _, .K t, xv, xg => tkK L (t.realize xv xg)
  | _, _, .imp φ ψ, xv, xg => φ.Realize xv xg → ψ.Realize xv xg
  | _, _, .allV φ, xv, xg => ∀ x : M, φ.Realize (Fin.snoc xv x) xg
  | _, _, .allG φ, xv, xg => ∀ x : M, tkK L x → φ.Realize xv (Fin.snoc xg x)

namespace FForm

theorem realize_neg (φ : FForm L nv ng) (xv : Fin nv → M) (xg : Fin ng → M) :
    φ.neg.Realize xv xg ↔ ¬φ.Realize xv xg := Iff.rfl

theorem realize_conj (φ ψ : FForm L nv ng) (xv : Fin nv → M) (xg : Fin ng → M) :
    (φ.conj ψ).Realize xv xg ↔ φ.Realize xv xg ∧ ψ.Realize xv xg := by
  show ¬(φ.Realize xv xg → ¬ψ.Realize xv xg) ↔ _
  tauto

theorem realize_disj (φ ψ : FForm L nv ng) (xv : Fin nv → M) (xg : Fin ng → M) :
    (φ.disj ψ).Realize xv xg ↔ φ.Realize xv xg ∨ ψ.Realize xv xg := by
  show (¬φ.Realize xv xg → ψ.Realize xv xg) ↔ _
  tauto

theorem realize_allOf (l : List (FForm L nv ng)) (xv : Fin nv → M) (xg : Fin ng → M) :
    (allOf l).Realize xv xg ↔ ∀ φ ∈ l, φ.Realize xv xg := by
  induction l with
  | nil => simp only [allOf, List.foldr_nil, List.not_mem_nil, false_imp_iff, imp_true_iff,
      iff_true]; exact fun h => h
  | cons φ l ih =>
    simp only [allOf, List.foldr_cons, List.forall_mem_cons] at ih ⊢
    rw [realize_conj, ih]

theorem realize_anyOf (l : List (FForm L nv ng)) (xv : Fin nv → M) (xg : Fin ng → M) :
    (anyOf l).Realize xv xg ↔ ∃ φ ∈ l, φ.Realize xv xg := by
  induction l with
  | nil => simp only [anyOf, List.foldr_nil, List.not_mem_nil, false_and, exists_false,
      iff_false]; exact fun h => h
  | cons φ l ih =>
    simp only [anyOf, List.foldr_cons, List.exists_mem_cons_iff] at ih ⊢
    rw [realize_disj, ih]

end FForm

end Semantics

/-! ### Translation into `L_TK` -/

section Translation

variable {nv ng : ℕ}

/-- A sorted term as an `L_TK`-term in the variables `Fin nv ⊕ Fin ng`. -/
@[expose] def FTerm.toTK : {s : FSort} → FTerm L nv ng s → (LTK L).Term (Fin nv ⊕ Fin ng)
  | _, .varV i => Term.var (Sum.inl i)
  | _, .varG j => Term.var (Sum.inr j)
  | _, .funV f ts => Term.func (Sum.inl f) (fun i => (ts i).toTK)
  | _, .funG f ts => Term.func (Sum.inl f) (fun i => (ts i).toTK)
  | _, .vv t => Term.func (tkSym L .vv) (fun _ => t.toTK)
  | _, .ac t => Term.func (tkSym L .ac) (fun _ => t.toTK)
  | _, .pi t => Term.func (tkSym L .π) (fun _ => t.toTK)
  | _, .expV t => Term.func (tkSym L .exp) (fun _ => t.toTK)
  | _, .logV t => Term.func (tkSym L .log) (fun _ => t.toTK)
  | _, .expG t => Term.func (tkSym L .exp) (fun _ => t.toTK)
  | _, .logG t => Term.func (tkSym L .log) (fun _ => t.toTK)

/-- The variables after adding a last `VF`-variable, as variables and one bound variable. -/
@[expose] def eV (nv ng : ℕ) : Fin (nv + 1) ⊕ Fin ng → (Fin nv ⊕ Fin ng) ⊕ Fin 1 :=
  Sum.elim (Fin.lastCases (Sum.inr 0) fun i => Sum.inl (Sum.inl i)) fun j => Sum.inl (Sum.inr j)

/-- The variables after adding a last `Γ`-variable, as variables and one bound variable. -/
@[expose] def eG (nv ng : ℕ) : Fin nv ⊕ Fin (ng + 1) → (Fin nv ⊕ Fin ng) ⊕ Fin 1 :=
  Sum.elim (fun i => Sum.inl (Sum.inl i)) (Fin.lastCases (Sum.inr 0) fun j => Sum.inl (Sum.inr j))

/-- A sorted formula as an `L_TK`-formula; the `Γ`-quantifiers are relativized to `K`. -/
@[expose] noncomputable def FForm.toTK : {nv ng : ℕ} → FForm L nv ng →
    (LTK L).Formula (Fin nv ⊕ Fin ng)
  | _, _, .falsum => ⊥
  | _, _, .equal t t' => t.toTK.equal t'.toTK
  | _, _, .relV R ts => Relations.formula (Sum.inl R) (fun i => (ts i).toTK)
  | _, _, .relG R ts => Relations.formula (Sum.inl R) (fun i => (ts i).toTK)
  | _, _, .K t => Relations.formula₁ (kSym L) t.toTK
  | _, _, .imp φ ψ => φ.toTK.imp ψ.toTK
  | _, _, .allV φ => (φ.toTK.relabel (eV _ _)).iAlls (Fin 1)
  | _, _, .allG φ =>
    ((Relations.formula₁ (kSym L) (Term.var (Sum.inr 0))).imp (φ.toTK.relabel (eG _ _))).iAlls
      (Fin 1)

variable {M : Type*} [(LTK L).Structure M]

theorem const_eq_vec (a : M) : (fun _ : Fin 1 => a) = ![a] := by
  funext i
  fin_cases i
  rfl

theorem FTerm.realize_toTK (xv : Fin nv → M) (xg : Fin ng → M) {s : FSort} (t : FTerm L nv ng s) :
    t.toTK.realize (Sum.elim xv xg) = t.realize xv xg := by
  induction t with
  | varV i => rfl
  | varG j => rfl
  | funV f ts ih =>
    show funMap _ (fun i => (ts i).toTK.realize _) = _
    simp only [ih]
    rfl
  | funG f ts ih =>
    show funMap _ (fun i => (ts i).toTK.realize _) = _
    simp only [ih]
    rfl
  | vv t ih | ac t ih | pi t ih | expV t ih | logV t ih | expG t ih | logG t ih =>
    show funMap _ (fun _ => t.toTK.realize _) = funMap _ ![t.realize xv xg]
    rw [ih, const_eq_vec]

theorem eV_comp (xv : Fin nv → M) (xg : Fin ng → M) (x : Fin 1 → M) :
    (fun a => Sum.elim (Sum.elim xv xg) x a) ∘ eV nv ng =
      Sum.elim (Fin.snoc xv (x 0) : Fin (nv + 1) → M) xg := by
  funext z
  rcases z with i | j
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [eV]
    · simp [eV]
  · rfl

theorem eG_comp (xv : Fin nv → M) (xg : Fin ng → M) (x : Fin 1 → M) :
    (fun a => Sum.elim (Sum.elim xv xg) x a) ∘ eG nv ng =
      Sum.elim xv (Fin.snoc xg (x 0) : Fin (ng + 1) → M) := by
  funext z
  rcases z with i | j
  · rfl
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [eG]
    · simp [eG]

theorem FForm.realize_toTK : ∀ {nv ng : ℕ} (φ : FForm L nv ng) (xv : Fin nv → M)
    (xg : Fin ng → M), φ.toTK.Realize (Sum.elim xv xg) ↔ φ.Realize xv xg
  | _, _, .falsum, _, _ => Iff.rfl
  | _, _, .equal t t', xv, xg => by
    simp only [FForm.toTK, Formula.realize_equal, FTerm.realize_toTK]
    rfl
  | _, _, .relV R ts, xv, xg => by
    refine (Formula.realize_rel (L := LTK L) (R := Sum.inl R)).trans ?_
    simp only [FTerm.realize_toTK]
    rfl
  | _, _, .relG R ts, xv, xg => by
    refine (Formula.realize_rel (L := LTK L) (R := Sum.inl R)).trans ?_
    simp only [FTerm.realize_toTK]
    rfl
  | _, _, .K t, xv, xg => by
    simp only [FForm.toTK, Formula.realize_rel₁, FTerm.realize_toTK]
    rfl
  | _, _, .imp φ ψ, xv, xg => by
    simp only [FForm.toTK, Formula.realize_imp, realize_toTK φ, realize_toTK ψ]
    rfl
  | _, _, .allV φ, xv, xg => by
    simp only [FForm.toTK, Formula.realize_iAlls, Formula.realize_relabel]
    constructor
    · intro h x
      have := h (fun _ => x)
      rw [eV_comp, realize_toTK] at this
      exact this
    · intro h x
      rw [eV_comp, realize_toTK]
      exact h (x 0)
  | _, _, .allG φ, xv, xg => by
    simp only [FForm.toTK, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel₁,
      Formula.realize_relabel, Term.realize_var, Sum.elim_inr]
    constructor
    · intro h x hx
      have := h (fun _ => x) hx
      rw [eG_comp, realize_toTK] at this
      exact this
    · intro h x hx
      rw [eG_comp, realize_toTK]
      exact h (x 0) hx

theorem FForm.IsQF.toTK {nv ng : ℕ} {φ : FForm L nv ng} (h : φ.IsQF) : φ.toTK.IsQF := by
  induction h with
  | falsum => exact BoundedFormula.IsQF.falsum
  | equal t t' => exact (BoundedFormula.IsAtomic.equal _ _).isQF
  | relV R ts => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | relG R ts => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | K t => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

end Translation

/-! ### Translation with renamed variables -/

section Rename

variable {nv ng : ℕ} {α : Type*}

/-- A sorted term as an `L_TK`-term, the variables renamed by `ev`, `eg`. -/
@[expose] def FTerm.toTKr (ev : Fin nv → α) (eg : Fin ng → α) :
    {s : FSort} → FTerm L nv ng s → (LTK L).Term α
  | _, .varV i => Term.var (ev i)
  | _, .varG j => Term.var (eg j)
  | _, .funV f ts => Term.func (Sum.inl f) (fun i => (ts i).toTKr ev eg)
  | _, .funG f ts => Term.func (Sum.inl f) (fun i => (ts i).toTKr ev eg)
  | _, .vv t => Term.func (tkSym L .vv) (fun _ => t.toTKr ev eg)
  | _, .ac t => Term.func (tkSym L .ac) (fun _ => t.toTKr ev eg)
  | _, .pi t => Term.func (tkSym L .π) (fun _ => t.toTKr ev eg)
  | _, .expV t => Term.func (tkSym L .exp) (fun _ => t.toTKr ev eg)
  | _, .logV t => Term.func (tkSym L .log) (fun _ => t.toTKr ev eg)
  | _, .expG t => Term.func (tkSym L .exp) (fun _ => t.toTKr ev eg)
  | _, .logG t => Term.func (tkSym L .log) (fun _ => t.toTKr ev eg)

/-- A quantifier-free sorted formula as a quantifier-free `L_TK`-formula, the variables renamed by
`ev`, `eg`. (Quantifiers are sent to `⊥`; the translation is used for quantifier-free formulas
only.) -/
@[expose] def FForm.toTKr (ev : Fin nv → α) (eg : Fin ng → α) :
    FForm L nv ng → (LTK L).Formula α
  | .falsum => ⊥
  | .equal t t' => (t.toTKr ev eg).equal (t'.toTKr ev eg)
  | .relV R ts => Relations.formula (Sum.inl R) (fun i => (ts i).toTKr ev eg)
  | .relG R ts => Relations.formula (Sum.inl R) (fun i => (ts i).toTKr ev eg)
  | .K t => Relations.formula (kSym L) (fun _ => t.toTKr ev eg)
  | .imp φ ψ => (φ.toTKr ev eg).imp (ψ.toTKr ev eg)
  | .allV _ => ⊥
  | .allG _ => ⊥

variable {M : Type*} [(LTK L).Structure M]

theorem FTerm.realize_toTKr (ev : Fin nv → α) (eg : Fin ng → α) (w : α → M) {s : FSort}
    (t : FTerm L nv ng s) : (t.toTKr ev eg).realize w = t.realize (w ∘ ev) (w ∘ eg) := by
  induction t with
  | varV i => rfl
  | varG j => rfl
  | funV f ts ih =>
    show funMap _ (fun i => ((ts i).toTKr ev eg).realize _) = _
    simp only [ih]
    rfl
  | funG f ts ih =>
    show funMap _ (fun i => ((ts i).toTKr ev eg).realize _) = _
    simp only [ih]
    rfl
  | vv t ih | ac t ih | pi t ih | expV t ih | logV t ih | expG t ih | logG t ih =>
    show funMap _ (fun _ => (t.toTKr ev eg).realize _) = funMap _ ![t.realize _ _]
    rw [ih, const_eq_vec]

theorem FForm.realize_toTKr (ev : Fin nv → α) (eg : Fin ng → α) (w : α → M) {φ : FForm L nv ng}
    (hφ : φ.IsQF) : (φ.toTKr ev eg).Realize w ↔ φ.Realize (w ∘ ev) (w ∘ eg) := by
  induction hφ with
  | falsum => exact Iff.rfl
  | equal t t' =>
    simp only [FForm.toTKr, Formula.realize_equal, FTerm.realize_toTKr]
    rfl
  | relV R ts =>
    refine (Formula.realize_rel (L := LTK L) (R := Sum.inl R)).trans ?_
    simp only [FTerm.realize_toTKr]
    rfl
  | relG R ts =>
    refine (Formula.realize_rel (L := LTK L) (R := Sum.inl R)).trans ?_
    simp only [FTerm.realize_toTKr]
    rfl
  | K t =>
    refine (Formula.realize_rel (L := LTK L) (R := kSym L)).trans ?_
    simp only [FTerm.realize_toTKr]
    show RelMap (kSym L) (fun _ => t.realize _ _) ↔ RelMap (kSym L) ![t.realize _ _]
    rw [const_eq_vec]
  | imp _ _ ih₁ ih₂ =>
    simp only [FForm.toTKr, Formula.realize_imp, ih₁, ih₂]
    rfl

end Rename

end PseudoExp.Section2
