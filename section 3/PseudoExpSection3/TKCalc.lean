module

public import PseudoExpSection3.Calculus
public import PseudoExpSection3.Definability

/-!
# Definable functions in a model of `TKVF`

The functions `vv`, `ac`, `π`, `exp`, `log`, `lg` and the field operations are `∅`-definable in
`L_TK`, so compositions of them with definable functions are definable over the same parameters.
`TKFun1 P f` says that `f : (α → M) → M` has a graph definable in `L_TK` over `P`; `TKFunV P F`
is the same for `F : (α → M) → (β → M)`.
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

variable (D : TKVFModel hT hexp M)

/-- `f` has a graph definable in `L_TK` over `P`. -/
@[expose] def TKFun1 (P : Set M) {α : Type*} (f : (α → M) → M) : Prop :=
  letI := D.toLTKStructure
  DefFun1 (LTK L) P f

/-- `F` has a graph definable in `L_TK` over `P`. -/
@[expose] def TKFunV (P : Set M) {α β : Type*} (F : (α → M) → (β → M)) : Prop :=
  letI := D.toLTKStructure
  DefFun (LTK L) P F

variable {D} {P : Set M} {α β γ : Type*} [Finite α] [Finite β] [Finite γ]

theorem tkFun1_var (a : α) : D.TKFun1 P fun u => u a := by
  let _ := D.toLTKStructure; exact defFun1_var a

theorem tkFun1_const {p : M} (hp : p ∈ P) : D.TKFun1 P fun _ : α → M => p := by
  let _ := D.toLTKStructure; exact defFun1_const hp

theorem tkFun1_term (t : (LTK L).Term α) :
    D.TKFun1 P fun u => (letI := D.toLTKStructure; t.realize u) := by
  let _ := D.toLTKStructure; exact defFun1_term t

theorem TKFun1.comp_vec {n : ℕ} {f : (Fin n → M) → M} (hf : D.TKFun1 P f)
    {g : Fin n → (α → M) → M} (hg : ∀ i, D.TKFun1 P (g i)) :
    D.TKFun1 P fun u => f fun i => g i u := by
  let _ := D.toLTKStructure; exact DefFun1.comp_vec hf hg

theorem TKFun1.congr {f g : (α → M) → M} (hf : D.TKFun1 P f) (e : ∀ u, f u = g u) :
    D.TKFun1 P g := by
  have : f = g := funext e
  rwa [← this]

/-- A unary operation given by a term in one variable. -/
theorem TKFun1.comp_term1 {f : (α → M) → M} (hf : D.TKFun1 P f) (t : (LTK L).Term (Fin 1))
    {op : M → M} (hop : ∀ x, (letI := D.toLTKStructure; t.realize ![x]) = op x) :
    D.TKFun1 P fun u => op (f u) := by
  have h1 : D.TKFun1 P fun w : Fin 1 → M => op (w 0) :=
    (tkFun1_term t).congr fun w => by
      rw [← hop]
      congr 1
      funext i; fin_cases i; rfl
  exact (h1.comp_vec (g := fun _ => f) fun _ => hf).congr fun _ => rfl

/-- A binary operation given by a term in two variables. -/
theorem TKFun1.comp_term2 {f g : (α → M) → M} (hf : D.TKFun1 P f) (hg : D.TKFun1 P g)
    (t : (LTK L).Term (Fin 2)) {op : M → M → M}
    (hop : ∀ x y, (letI := D.toLTKStructure; t.realize ![x, y]) = op x y) :
    D.TKFun1 P fun u => op (f u) (g u) := by
  have h1 : D.TKFun1 P fun w : Fin 2 → M => op (w 0) (w 1) :=
    (tkFun1_term t).congr fun w => by
      rw [← hop]
      congr 1
      funext i; fin_cases i <;> rfl
  refine (h1.comp_vec (g := ![f, g]) fun i => ?_).congr fun _ => rfl
  fin_cases i
  · exact hf
  · exact hg

theorem TKFun1.tk (s : TKFunctions 1) {f : (α → M) → M} (hf : D.TKFun1 P f) :
    D.TKFun1 P fun u => (letI := D.toLTKStructure; tkFun L s (f u)) := by
  let _ := D.toLTKStructure
  exact hf.comp_term1 (appT s (Term.var 0)) fun x => by
    simp only [realize_appT, Term.realize_var]; rfl

theorem TKFun1.vv {f : (α → M) → M} (hf : D.TKFun1 P f) : D.TKFun1 P fun u => D.vv (f u) :=
  hf.tk .vv

theorem TKFun1.ac {f : (α → M) → M} (hf : D.TKFun1 P f) : D.TKFun1 P fun u => D.ac (f u) :=
  hf.tk .ac

theorem TKFun1.π {f : (α → M) → M} (hf : D.TKFun1 P f) : D.TKFun1 P fun u => D.π (f u) :=
  hf.tk .π

theorem TKFun1.exp {f : (α → M) → M} (hf : D.TKFun1 P f) : D.TKFun1 P fun u => D.exp (f u) :=
  hf.tk .exp

theorem TKFun1.log {f : (α → M) → M} (hf : D.TKFun1 P f) : D.TKFun1 P fun u => D.log (f u) :=
  hf.tk .log

theorem TKFun1.mul {f g : (α → M) → M} (hf : D.TKFun1 P f) (hg : D.TKFun1 P g) :
    D.TKFun1 P fun u => f u * g u := by
  let _ := D.toLTKStructure
  exact hf.comp_term2 hg (mulT hT.terms (Term.var 0) (Term.var 1)) fun x y => by
    rw [realize_mulT D.interprets_terms]; rfl

theorem TKFun1.sub {f g : (α → M) → M} (hf : D.TKFun1 P f) (hg : D.TKFun1 P g) :
    D.TKFun1 P fun u => f u - g u := by
  let _ := D.toLTKStructure
  exact hf.comp_term2 hg (subT hT.terms (Term.var 0) (Term.var 1)) fun x y => by
    rw [realize_subT D.interprets_terms]; rfl

theorem TKFun1.inv {f : (α → M) → M} (hf : D.TKFun1 P f) : D.TKFun1 P fun u => (f u)⁻¹ := by
  let _ := D.toLTKStructure
  exact hf.comp_term1 (invT hT.terms (Term.var 0)) fun x => by
    rw [realize_invT D.interprets_terms]; rfl

theorem TKFun1.neg {f : (α → M) → M} (hf : D.TKFun1 P f) : D.TKFun1 P fun u => -f u := by
  let _ := D.toLTKStructure
  exact hf.comp_term1 (negT hT.terms (Term.var 0)) fun x => by
    rw [realize_negT D.interprets_terms]; rfl

theorem TKFun1.add {f g : (α → M) → M} (hf : D.TKFun1 P f) (hg : D.TKFun1 P g) :
    D.TKFun1 P fun u => f u + g u :=
  (hf.sub hg.neg).congr fun u => by ring

theorem TKFun1.div {f g : (α → M) → M} (hf : D.TKFun1 P f) (hg : D.TKFun1 P g) :
    D.TKFun1 P fun u => f u / g u :=
  (hf.mul hg.inv).congr fun u => by rw [div_eq_mul_inv]


theorem TKFun1.lg {f : (α → M) → M} (hf : D.TKFun1 P f) : D.TKFun1 P fun u => D.lg (f u) :=
  (hf.vv.π.mul (hf.ac.div hf.vv)).congr fun u => rfl

/-! ### Definable sets from definable functions -/

theorem tkDef_eq {f g : (α → M) → M} (hf : D.TKFun1 P f) (hg : D.TKFun1 P g) :
    D.TKDef P {u | f u = g u} := by
  let _ := D.toLTKStructure; exact definable_eq_fun hf hg

theorem tkDef_le {f g : (α → M) → M} (hf : D.TKFun1 P f) (hg : D.TKFun1 P g) :
    D.TKDef P {u | f u ≤ g u} := by
  let _ := D.toLTKStructure
  have h0 : (∅ : Set M).Definable (LTK L) {w : Fin 2 → M | w 0 ≤ w 1} := by
    rw [Set.empty_definable_iff]
    refine ⟨leF hT.terms (Term.var 0) (Term.var 1), ?_⟩
    ext w
    simp only [Set.mem_ofPred_eq, Formula.Realize]
    rw [← Formula.Realize, realize_leF D.interprets_terms]
    rfl
  have hF : DefFun (LTK L) P fun u : α → M => ![f u, g u] := defFun_of_coords fun i => by
    fin_cases i
    · exact hf
    · exact hg
  refine definable_congr (hF.preimage (h0.mono (Set.empty_subset P))) fun u => ?_
  simp

theorem tkDef_lt {f g : (α → M) → M} (hf : D.TKFun1 P f) (hg : D.TKFun1 P g) :
    D.TKDef P {u | f u < g u} := by
  have := (tkDef_le hg hf).compl
  refine this.congr ?_
  ext u
  simp [not_le]

theorem TKFun1.abs {f : (α → M) → M} (hf : D.TKFun1 P f) : D.TKFun1 P fun u => |f u| := by
  classical
  let _ := D.toLTKStructure
  have h0 : D.TKFun1 P fun _ : α → M => (0 : M) := by
    refine (tkFun1_term (zeroT hT.terms)).congr fun u => ?_
    exact realize_zeroT D.interprets_terms _
  have hle : D.TKDef P {u | 0 ≤ f u} := tkDef_le h0 hf
  have := DefFun1.ite hle hf hf.neg
  refine TKFun1.congr this fun u => ?_
  simp only [Set.mem_ofPred_eq]
  split_ifs with h
  · exact (abs_of_nonneg h).symm
  · exact (abs_of_neg (not_le.mp h)).symm

/-- `KΔ` is `∅`-definable: `x ∈ KΔ ↔ lg x = x`. -/
theorem tkDef_mem_KΔ {f : (α → M) → M} (hf : D.TKFun1 P f) :
    D.TKDef P {u | f u ∈ D.KΔ} :=
  (tkDef_eq hf.lg hf).congr (by ext u; simp [D.toSignedValuedData.lg_eq_self_iff])

end TKVFModel

end PseudoExp.Section2
