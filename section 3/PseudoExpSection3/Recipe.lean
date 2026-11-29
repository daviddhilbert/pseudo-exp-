module

public import PseudoExpSection3.Remark33
public import PseudoExpSection3.GeoDef

/-!
# Recipes for the points of `KΔ(𝔭)`

`dcl_K(A)` is the `L_exp`-closure of the elements `ȧ`, `ä` (`a ∈ A`). So every element of
`dcl_K(S ∪ {d})` is the value of a term built from the `L_T`-function symbols, `exp` and `log` at
`vv`, `ac` of elements of `S` and of the coordinates of `d` (`exists_kTerm`), and conversely
(`kTerm_eval_mem_dclK`). A point of `KΔ(𝔭) = KΔ(S ∪ {d})` is `a · π(b)` with `a, b` such values.

A *recipe* is either an element of `S` or a pair of such terms. Its value at `d` lies in
`S ∪ KΔ(S ∪ {d})` (`Recipe.val_mem`), every point of that set is the value of a recipe
(`exists_recipe`), and the value is a function of `d` definable over `S` (`tkFun1_recipe_val`).
Recipes serve as the parameters of the uniform families in the compactness arguments.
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

/-- Terms built from the function symbols of `L_T`, `exp` and `log`. -/
inductive KTerm (L : Language.{u, u}) (V : Type u) : Type u
  | var : V → KTerm L V
  | func : ∀ {n : ℕ}, L.Functions n → (Fin n → KTerm L V) → KTerm L V
  | exp : KTerm L V → KTerm L V
  | log : KTerm L V → KTerm L V

namespace TKVFModel

open SignedValuedData

variable (D : TKVFModel hT hexp M)

/-- The value of a `KTerm`. -/
@[expose] noncomputable def kEval {V : Type u} (g : V → M) : KTerm L V → M
  | .var v => g v
  | .func f ts => Structure.funMap f fun i => kEval g (ts i)
  | .exp t => D.exp (kEval g t)
  | .log t => D.log (kEval g t)

/-- The generators: `vv` and `ac` of elements of `S` and of the coordinates of `d`. -/
@[expose] noncomputable def genVal (S : Set M) {N : ℕ} (d : Fin N → M) :
    Bool × (S ⊕ Fin N) → M
  | (true, .inl s) => D.vv s
  | (false, .inl s) => D.ac s
  | (true, .inr i) => D.vv (d i)
  | (false, .inr i) => D.ac (d i)

variable {D}

theorem kTerm_eval_mem_dclK (S : Set M) {N : ℕ} (d : Fin N → M)
    (t : KTerm L (Bool × (S ⊕ Fin N))) : D.kEval (D.genVal S d) t ∈ dclK D (S ∪ Set.range d) := by
  have hcl := expClosed_dclK (DN := D) (S ∪ Set.range d)
  induction t with
  | var v =>
    rcases v with ⟨b, s | i⟩
    · cases b
      · exact subset_dclK _ (Or.inr ⟨s, Or.inl s.2, rfl⟩)
      · exact subset_dclK _ (Or.inl ⟨s, Or.inl s.2, rfl⟩)
    · cases b
      · exact subset_dclK _ (Or.inr ⟨d i, Or.inr ⟨i, rfl⟩, rfl⟩)
      · exact subset_dclK _ (Or.inl ⟨d i, Or.inr ⟨i, rfl⟩, rfl⟩)
  | func f ts ih => exact hcl.closed f _ ih
  | exp t ih => exact hcl.exp _ ih
  | log t ih => exact hcl.log _ ih

theorem exists_kTerm (S : Set M) {N : ℕ} (d : Fin N → M) {x : M}
    (hx : x ∈ dclK D (S ∪ Set.range d)) :
    ∃ t : KTerm L (Bool × (S ⊕ Fin N)), x = D.kEval (D.genVal S d) t := by
  classical
  let V : Set M := {x | ∃ t : KTerm L (Bool × (S ⊕ Fin N)), x = D.kEval (D.genVal S d) t}
  have hV : ExpClosed D V := by
    refine ⟨fun f xs hxs => ?_, fun x ⟨t, ht⟩ => ⟨.exp t, by rw [ht]; rfl⟩,
      fun x ⟨t, ht⟩ => ⟨.log t, by rw [ht]; rfl⟩⟩
    choose ts hts using hxs
    exact ⟨.func f ts, by simp only [kEval, ← hts]⟩
  have hgen : D.vv '' (S ∪ Set.range d) ∪ D.ac '' (S ∪ Set.range d) ⊆ V := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · rcases ha with ha | ⟨i, rfl⟩
      · exact ⟨.var (true, .inl ⟨a, ha⟩), rfl⟩
      · exact ⟨.var (true, .inr i), rfl⟩
    · rcases ha with ha | ⟨i, rfl⟩
      · exact ⟨.var (false, .inl ⟨a, ha⟩), rfl⟩
      · exact ⟨.var (false, .inr i), rfl⟩
  exact dclK_le hgen hV hx

/-! ### Definability of the value of a term -/

theorem TKFun1.funMapL {P : Set M} {α : Type*} [Finite α] {n : ℕ} (f : L.Functions n)
    {g : Fin n → (α → M) → M} (hg : ∀ i, D.TKFun1 P (g i)) :
    D.TKFun1 P fun u => Structure.funMap f fun i => g i u := by
  let _ := D.toLTKStructure
  have : (LHom.sumInl : L →ᴸ LTK L).IsExpansionOn M := inferInstance
  have h1 : D.TKFun1 P fun w : Fin n → M => Structure.funMap f w := by
    refine (tkFun1_term ((LHom.sumInl : L →ᴸ LTK L).onTerm
      (Term.func f fun i => Term.var i))).congr fun w => ?_
    rw [LHom.realize_onTerm]
    simp [Term.realize]
  exact h1.comp_vec hg

theorem tkFun1_kEval {S : Set M} (hS : TKClosed D S) {N : ℕ}
    (t : KTerm L (Bool × (S ⊕ Fin N))) :
    D.TKFun1 S fun d : Fin N → M => D.kEval (D.genVal S d) t := by
  induction t with
  | var v =>
    rcases v with ⟨b, s | i⟩
    · cases b
      · exact (tkFun1_const (hS.ac _ s.2)).congr fun d => rfl
      · exact (tkFun1_const (hS.vv _ s.2)).congr fun d => rfl
    · cases b
      · exact (tkFun1_var i).ac.congr fun d => rfl
      · exact (tkFun1_var i).vv.congr fun d => rfl
  | func f ts ih => exact (TKFun1.funMapL f ih).congr fun d => rfl
  | exp t ih => exact ih.exp.congr fun d => rfl
  | log t ih => exact ih.log.congr fun d => rfl

/-! ### Recipes -/

/-- A recipe for a parameter: an element of `S`, or `a · π(b)` with `a`, `b` given by terms. -/
inductive Recipe (S : Set M) (N : ℕ) : Type u
  | const : S → Recipe S N
  | kd : KTerm L (Bool × (S ⊕ Fin N)) → KTerm L (Bool × (S ⊕ Fin N)) → Recipe S N

variable (D) in
/-- The value of a recipe at the `lg`-data `d`. -/
@[expose] noncomputable def Recipe.val {S : Set M} {N : ℕ} (d : Fin N → M) :
    Recipe (L := L) S N → M
  | .const s => s
  | .kd t₁ t₂ => D.kEval (D.genVal S d) t₁ * D.π (D.kEval (D.genVal S d) t₂)

theorem Recipe.val_mem {S : Set M} {N : ℕ} (d : Fin N → M) (R : Recipe (L := L) S N) :
    Recipe.val D d R ∈ S ∪ D.KΔof S d := by
  cases R with
  | const s => exact Or.inl s.2
  | kd t₁ t₂ =>
    exact Or.inr ⟨_, kTerm_eval_mem_dclK S d t₁, _, kTerm_eval_mem_dclK S d t₂, rfl⟩

theorem exists_recipe {S : Set M} {N : ℕ} (d : Fin N → M) {p : M}
    (hp : p ∈ S ∪ D.KΔof S d) : ∃ R : Recipe (L := L) S N, p = Recipe.val D d R := by
  rcases hp with hp | ⟨a, ha, b, hb, rfl⟩
  · exact ⟨.const ⟨p, hp⟩, rfl⟩
  · obtain ⟨t₁, rfl⟩ := exists_kTerm (D := D) S d ha
    obtain ⟨t₂, rfl⟩ := exists_kTerm (D := D) S d hb
    exact ⟨.kd t₁ t₂, rfl⟩

theorem tkFun1_recipe_val {S : Set M} (hS : TKClosed D S) {N : ℕ} (R : Recipe (L := L) S N) :
    D.TKFun1 S fun d : Fin N → M => Recipe.val D d R := by
  cases R with
  | const s => exact tkFun1_const s.2
  | kd t₁ t₂ => exact ((tkFun1_kEval hS t₁).mul (tkFun1_kEval hS t₂).π).congr fun d => rfl

end TKVFModel

end PseudoExp.Section2
