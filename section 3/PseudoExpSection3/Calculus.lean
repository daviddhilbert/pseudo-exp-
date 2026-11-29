module

public import Mathlib.ModelTheory.Definability
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Tactic.FinCases

/-!
# A calculus of definable sets and functions

The proofs of Section 3 say "by compactness" and "definable" many times; in Lean each such step
needs the definability of a set built from others by images, preimages, quantifiers over fibers,
and piecewise definitions. This file collects these closure properties for an arbitrary language
`L'` and parameter set `P`, on top of Mathlib's `Set.Definable`.

Conventions. A set of tuples is `X : Set (α → M)` with `α` finite. A function
`F : (α → M) → (β → M)` is definable when its graph `{v : α ⊕ β → M | v ∘ inr = F (v ∘ inl)}` is
(`DefFun`). A real-valued function `f : (α → M) → M` is definable when its graph in
`α ⊕ Unit` is (`DefFun1`).
-/

public section

set_option linter.unusedSectionVars false

namespace FirstOrder.Language

open Set

universe u v w

variable {L' : Language.{u, v}} {M : Type w} [L'.Structure M] {P : Set M}

namespace Calc

variable (L' P)

/-- `F : (α → M) → (β → M)` has a definable graph. -/
@[expose] def DefFun {α β : Type*} (F : (α → M) → (β → M)) : Prop :=
  P.Definable L' {v : α ⊕ β → M | v ∘ Sum.inr = F (v ∘ Sum.inl)}

/-- `f : (α → M) → M` has a definable graph. -/
@[expose] def DefFun1 {α : Type*} (f : (α → M) → M) : Prop :=
  P.Definable L' {v : α ⊕ Unit → M | v (Sum.inr ()) = f (v ∘ Sum.inl)}

variable {L' P}

/-- Transport definability along a pointwise equivalence. -/
theorem definable_congr {α : Type*} {X Y : Set (α → M)} (h : P.Definable L' X)
    (e : ∀ v, v ∈ Y ↔ v ∈ X) : P.Definable L' Y := by
  have : Y = X := Set.ext e
  rw [this]; exact h

section Quantifiers

variable {α β : Type*} [Finite α] [Finite β]

/-- Existential quantification over a block of variables. -/
theorem definable_exists {X : Set (α ⊕ β → M)} (h : P.Definable L' X) :
    P.Definable L' {u : α → M | ∃ w : β → M, Sum.elim u w ∈ X} := by
  have := h.image_comp (Sum.inl : α → α ⊕ β)
  convert this using 1
  ext u
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨Sum.elim u w, hw, by funext a; rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v ∘ Sum.inr, ?_⟩
    have : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by
      funext x; cases x <;> rfl
    rw [this]; exact hv

/-- Universal quantification over a block of variables. -/
theorem definable_forall {X : Set (α ⊕ β → M)} (h : P.Definable L' X) :
    P.Definable L' {u : α → M | ∀ w : β → M, Sum.elim u w ∈ X} := by
  have := (definable_exists h.compl).compl
  convert this using 1
  ext u
  simp

/-- A set given by a property of `(u, w)` with `u, w` separate blocks. -/
theorem definable_exists' {R : (α → M) → (β → M) → Prop}
    (h : P.Definable L' {v : α ⊕ β → M | R (v ∘ Sum.inl) (v ∘ Sum.inr)}) :
    P.Definable L' {u : α → M | ∃ w, R u w} := by
  convert definable_exists h using 1
  ext u
  simp [Sum.elim_comp_inl, Sum.elim_comp_inr]

theorem definable_forall' {R : (α → M) → (β → M) → Prop}
    (h : P.Definable L' {v : α ⊕ β → M | R (v ∘ Sum.inl) (v ∘ Sum.inr)}) :
    P.Definable L' {u : α → M | ∀ w, R u w} := by
  convert definable_forall h using 1
  ext u
  simp [Sum.elim_comp_inl, Sum.elim_comp_inr]

end Quantifiers

section Basic

variable {α β γ : Type*}

/-- Reindexing a set along a map of variables. -/
theorem definable_comp (f : α → β) {X : Set (α → M)} (h : P.Definable L' X) :
    P.Definable L' {v : β → M | v ∘ f ∈ X} :=
  h.preimage_comp f

theorem definable_of_eq {X Y : Set (α → M)} (h : P.Definable L' X) (e : X = Y) :
    P.Definable L' Y := e ▸ h

theorem definable_imp {X Y : Set (α → M)} (hX : P.Definable L' X) (hY : P.Definable L' Y) :
    P.Definable L' {v | v ∈ X → v ∈ Y} := by
  have := hX.compl.union hY
  convert this using 1
  ext v
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
  tauto

theorem definable_iff' {X Y : Set (α → M)} (hX : P.Definable L' X) (hY : P.Definable L' Y) :
    P.Definable L' {v | v ∈ X ↔ v ∈ Y} := by
  have := (definable_imp hX hY).inter (definable_imp hY hX)
  convert this using 1
  ext v
  simp only [mem_ofPred_eq, mem_inter_iff]
  exact iff_iff_implies_and_implies

/-- Equality of two coordinates. -/
theorem definable_eq_var (a b : α) : P.Definable L' {v : α → M | v a = v b} := by
  refine ⟨(Term.var a).equal (Term.var b), ?_⟩
  ext v
  simp [Formula.realize_equal]

/-- A coordinate equal to a parameter from `P`. -/
theorem definable_eq_const (a : α) {p : M} (hp : p ∈ P) :
    P.Definable L' {v : α → M | v a = p} := by
  refine ⟨(Term.var a).equal (L'.con ⟨p, hp⟩).term, ?_⟩
  ext v
  simp [Formula.realize_equal]

end Basic

section Functions

variable {α β γ : Type*} [Finite α] [Finite β] [Finite γ]

/-- The preimage of a definable set under a definable function. -/
theorem DefFun.preimage {F : (α → M) → (β → M)} (hF : DefFun L' P F) {Y : Set (β → M)}
    (hY : P.Definable L' Y) : P.Definable L' (F ⁻¹' Y) := by
  have h2 : P.Definable L' {v : α ⊕ β → M | v ∘ Sum.inr = F (v ∘ Sum.inl) ∧ v ∘ Sum.inr ∈ Y} :=
    hF.inter (definable_comp Sum.inr hY)
  have := definable_exists' (R := fun u w => w = F u ∧ w ∈ Y) h2
  convert this using 1
  ext u
  simp only [mem_preimage, mem_ofPred_eq]
  exact ⟨fun h => ⟨F u, rfl, h⟩, fun ⟨w, hw, hwY⟩ => hw ▸ hwY⟩

/-- The image of a definable set under a definable function. -/
theorem DefFun.image {F : (α → M) → (β → M)} (hF : DefFun L' P F) {X : Set (α → M)}
    (hX : P.Definable L' X) : P.Definable L' (F '' X) := by
  have h1 : P.Definable L' ({v : α ⊕ β → M | v ∘ Sum.inr = F (v ∘ Sum.inl)} ∩
      {v | v ∘ Sum.inl ∈ X}) := hF.inter (definable_comp Sum.inl hX)
  have h2 : P.Definable L' {v : β ⊕ α → M | v ∘ Sum.inl = F (v ∘ Sum.inr) ∧ v ∘ Sum.inr ∈ X} :=
    definable_congr (h1.preimage_comp (Sum.swap : α ⊕ β → β ⊕ α)) fun v => Iff.rfl
  have := definable_exists' (R := fun w u => w = F u ∧ u ∈ X) h2
  refine definable_congr this fun w => ?_
  simp only [mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨u, hu, e⟩ => ⟨u, e.symm, hu⟩, fun ⟨u, e, hu⟩ => ⟨u, hu, e.symm⟩⟩

/-- Composition of definable functions. -/
theorem DefFun.comp {F : (α → M) → (β → M)} {G : (β → M) → (γ → M)} (hF : DefFun L' P F)
    (hG : DefFun L' P G) : DefFun L' P (G ∘ F) := by
  -- the graph of `G ∘ F` is the projection of `{(u, w, x) | w = F u ∧ x = G w}`
  have h1 : P.Definable L' {v : (α ⊕ γ) ⊕ β → M |
      v ∘ Sum.inr = F (v ∘ Sum.inl ∘ Sum.inl) ∧ v ∘ Sum.inl ∘ Sum.inr = G (v ∘ Sum.inr)} := by
    refine Definable.inter ?_ ?_
    · exact definable_congr (hF.preimage_comp
        (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr : α ⊕ β → (α ⊕ γ) ⊕ β)) fun v => Iff.rfl
    · exact definable_congr (hG.preimage_comp
        (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr) : β ⊕ γ → (α ⊕ γ) ⊕ β)) fun v => Iff.rfl
  have := definable_exists' (R := fun (u : α ⊕ γ → M) (w : β → M) =>
    w = F (u ∘ Sum.inl) ∧ u ∘ Sum.inr = G w) h1
  refine definable_congr this fun u => ?_
  simp only [mem_ofPred_eq, Function.comp_apply]
  exact ⟨fun h => ⟨F (u ∘ Sum.inl), rfl, h⟩, fun ⟨w, hw, h⟩ => hw ▸ h⟩

/-- A function is definable iff each of its coordinates is. -/
theorem defFun_of_coords {F : (α → M) → (β → M)} (h : ∀ b, DefFun1 L' P fun u => F u b) :
    DefFun L' P F := by
  have h1 : P.Definable L' (⋂ b, {v : α ⊕ β → M | v (Sum.inr b) = F (v ∘ Sum.inl) b}) :=
    definable_iInter_of_finite fun b => definable_congr ((h b).preimage_comp
      (Sum.elim Sum.inl (fun _ => Sum.inr b) : α ⊕ Unit → α ⊕ β)) fun v => Iff.rfl
  refine definable_congr h1 fun v => ?_
  simp only [mem_ofPred_eq, mem_iInter]
  exact ⟨fun h b => congrFun h b, fun h => funext h⟩

theorem DefFun.coord {F : (α → M) → (β → M)} (hF : DefFun L' P F) (b : β) :
    DefFun1 L' P fun u => F u b := by
  have h1 : P.Definable L' {v : (α ⊕ Unit) ⊕ β → M |
      v ∘ Sum.inr = F (v ∘ Sum.inl ∘ Sum.inl) ∧ v (Sum.inr b) = v (Sum.inl (Sum.inr ()))} :=
    Definable.inter (definable_congr (hF.preimage_comp (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr :
      α ⊕ β → (α ⊕ Unit) ⊕ β)) fun v => Iff.rfl) (definable_eq_var _ _)
  have := definable_exists' (R := fun (u : α ⊕ Unit → M) (w : β → M) =>
    w = F (u ∘ Sum.inl) ∧ w b = u (Sum.inr ())) h1
  refine definable_congr this fun u => ?_
  simp only [mem_ofPred_eq]
  exact ⟨fun h => ⟨_, rfl, h.symm⟩, fun ⟨w, hw, h⟩ => by rw [← h, hw]⟩

/-- The projection to a coordinate. -/
theorem defFun1_var (a : α) : DefFun1 L' P fun u : α → M => u a :=
  definable_congr (definable_eq_var (Sum.inr () : α ⊕ Unit) (Sum.inl a)) fun _ => Iff.rfl

/-- A constant from `P`. -/
theorem defFun1_const {p : M} (hp : p ∈ P) : DefFun1 L' P fun _ : α → M => p :=
  definable_congr (definable_eq_const (Sum.inr () : α ⊕ Unit) hp) fun _ => Iff.rfl

/-- The value of a term. -/
theorem defFun1_term (t : L'.Term α) : DefFun1 L' P fun u => t.realize u := by
  rw [DefFun1, Set.definable_iff_exists_formula_sum]
  refine ⟨(Term.var (Sum.inr (Sum.inr ()))).equal (t.relabel (Sum.inr ∘ Sum.inl)), ?_⟩
  ext v
  simp only [mem_ofPred_eq, Formula.realize_equal, Term.realize_var, Term.realize_relabel]
  rfl

/-- Applying a definable function to the values of definable functions. -/
theorem DefFun1.comp_vec {n : ℕ} {f : (Fin n → M) → M} (hf : DefFun1 L' P f)
    {g : Fin n → (α → M) → M} (hg : ∀ i, DefFun1 L' P (g i)) :
    DefFun1 L' P fun u => f fun i => g i u := by
  have hG : DefFun L' P fun u : α → M => fun i => g i u := defFun_of_coords hg
  have hf' : DefFun L' P fun w : Fin n → M => fun _ : Unit => f w :=
    defFun_of_coords fun _ => hf
  exact definable_congr ((hG.comp hf').coord ()) fun v => Iff.rfl

/-- The set where a definable function takes a value in a definable set. -/
theorem DefFun1.preimage {f : (α → M) → M} (hf : DefFun1 L' P f) {Y : Set (Fin 1 → M)}
    (hY : P.Definable L' Y) : P.Definable L' {u | (fun _ => f u) ∈ Y} := by
  have hF : DefFun L' P fun u : α → M => fun _ : Fin 1 => f u := defFun_of_coords fun _ => hf
  exact hF.preimage hY

/-- The set where two definable functions agree. -/
theorem definable_eq_fun {f g : (α → M) → M} (hf : DefFun1 L' P f) (hg : DefFun1 L' P g) :
    P.Definable L' {u | f u = g u} := by
  have hF : DefFun L' P fun u : α → M => ![f u, g u] := defFun_of_coords fun i => by
    fin_cases i
    · exact hf
    · exact hg
  refine definable_congr (hF.preimage (definable_eq_var (L' := L') (P := P) (0 : Fin 2) 1))
    fun u => ?_
  simp

/-- A definable function defined by cases on a definable set. -/
theorem DefFun1.ite {X : Set (α → M)} (hX : P.Definable L' X) {f g : (α → M) → M}
    (hf : DefFun1 L' P f) (hg : DefFun1 L' P g) [DecidablePred (· ∈ X)] :
    DefFun1 L' P fun u => if u ∈ X then f u else g u := by
  have h1 := (definable_comp Sum.inl hX).inter hf
  have h2 := (definable_comp Sum.inl hX).compl.inter hg
  refine definable_congr (h1.union h2) fun v => ?_
  simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
  by_cases h : v ∘ Sum.inl ∈ X <;> simp [h]

end Functions

section UniqueOrZero

variable {α : Type*} [Finite α]

/-- The function "the unique `v` with `R(u, v)`, else `0`" has a definable graph if `R` is definable
and `0` is a definable constant. -/
theorem defFun1_uniqueOrZero [Zero M] {R : Set (α ⊕ Unit → M)} (hR : P.Definable L' R)
    (h0 : DefFun1 L' P fun _ : α → M => (0 : M)) [∀ u, Decidable (∃! v, Sum.elim u (fun _ => v) ∈ R)] :
    DefFun1 L' P fun u => if h : ∃! v, Sum.elim u (fun _ => v) ∈ R then h.exists.choose else 0 := by
  classical
  -- `∃! v, R(u, v)` as a definable set of `u`
  have hRv : P.Definable L' {w : (α ⊕ Unit) ⊕ Unit → M | Sum.elim (w ∘ Sum.inl ∘ Sum.inl)
      (fun _ => w (Sum.inr ())) ∈ R} := by
    refine definable_congr (hR.preimage_comp (Sum.elim (Sum.inl ∘ Sum.inl) (fun _ => Sum.inr ()) :
      α ⊕ Unit → (α ⊕ Unit) ⊕ Unit)) fun w => ?_
    simp only [mem_ofPred_eq, mem_preimage]
    constructor <;> intro h <;> convert h using 2 <;> funext x <;> rcases x with x | x <;> rfl
  have hRu : P.Definable L' {w : (α ⊕ Unit) ⊕ Unit → M | Sum.elim (w ∘ Sum.inl ∘ Sum.inl)
      (fun _ => w (Sum.inl (Sum.inr ()))) ∈ R} := by
    refine definable_congr (hR.preimage_comp (Sum.elim (Sum.inl ∘ Sum.inl)
      (fun _ => Sum.inl (Sum.inr ())) : α ⊕ Unit → (α ⊕ Unit) ⊕ Unit)) fun w => ?_
    simp only [mem_ofPred_eq, mem_preimage]
    constructor <;> intro h <;> convert h using 2 <;> funext x <;> rcases x with x | x <;> rfl
  -- `∀ v', R(u, v') → v' = v`, with `v` the graph coordinate
  have hall : P.Definable L' {w : α ⊕ Unit → M | ∀ v' : Unit → M,
      Sum.elim (w ∘ Sum.inl) (fun _ => v' ()) ∈ R → v' () = w (Sum.inr ())} := by
    have := definable_forall' (R := fun (w : α ⊕ Unit → M) (v' : Unit → M) =>
      Sum.elim (w ∘ Sum.inl) (fun _ => v' ()) ∈ R → v' () = w (Sum.inr ()))
      (definable_imp hRv (definable_eq_var (Sum.inr ()) (Sum.inl (Sum.inr ()))))
    exact definable_congr this fun w => Iff.rfl
  have huniq : P.Definable L' {w : α ⊕ Unit → M | ∃ v' : Unit → M,
      Sum.elim (w ∘ Sum.inl) (fun _ => v' ()) ∈ R ∧ ∀ v'' : Unit → M,
        Sum.elim (w ∘ Sum.inl) (fun _ => v'' ()) ∈ R → v'' () = v' ()} := by
    have h1 : P.Definable L' {w : (α ⊕ Unit) ⊕ Unit → M | ∀ v'' : Unit → M,
        Sum.elim (w ∘ Sum.inl ∘ Sum.inl) (fun _ => v'' ()) ∈ R → v'' () = w (Sum.inr ())} := by
      refine definable_congr (hall.preimage_comp (Sum.elim (Sum.inl ∘ Sum.inl) (fun _ => Sum.inr ()) :
        α ⊕ Unit → (α ⊕ Unit) ⊕ Unit)) fun w => ?_
      simp only [mem_ofPred_eq, mem_preimage]
      rfl
    have := definable_exists' (R := fun (w : α ⊕ Unit → M) (v' : Unit → M) =>
      Sum.elim (w ∘ Sum.inl) (fun _ => v' ()) ∈ R ∧ ∀ v'' : Unit → M,
        Sum.elim (w ∘ Sum.inl) (fun _ => v'' ()) ∈ R → v'' () = v' ()) (hRv.inter h1)
    exact definable_congr this fun w => Iff.rfl
  have hRw : P.Definable L' {w : α ⊕ Unit → M | Sum.elim (w ∘ Sum.inl) (fun _ => w (Sum.inr ())) ∈ R} :=
    definable_congr hR fun w => by
      simp only [mem_ofPred_eq]
      constructor <;> intro h <;> convert h using 2 <;> funext x <;> rcases x with x | x <;> rfl
  have hzero : P.Definable L' {w : α ⊕ Unit → M | w (Sum.inr ()) = 0} := h0
  refine definable_congr ((huniq.inter hRw).union (huniq.compl.inter hzero)) fun w => ?_
  simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
  have hiff : (∃ v' : Unit → M, Sum.elim (w ∘ Sum.inl) (fun _ => v' ()) ∈ R ∧ ∀ v'' : Unit → M,
      Sum.elim (w ∘ Sum.inl) (fun _ => v'' ()) ∈ R → v'' () = v' ()) ↔
      ∃! v, Sum.elim (w ∘ Sum.inl) (fun _ => v) ∈ R := by
    constructor
    · rintro ⟨v', h1, h2⟩
      exact ⟨v' (), h1, fun y hy => h2 (fun _ => y) hy⟩
    · rintro ⟨v, h1, h2⟩
      exact ⟨fun _ => v, h1, fun v'' h => h2 _ h⟩
  rw [hiff]
  by_cases hu : ∃! v, Sum.elim (w ∘ Sum.inl) (fun _ => v) ∈ R
  · simp only [hu, dite_true, true_and, not_true_eq_false, false_and, or_false]
    constructor
    · intro h; rw [h]; exact hu.exists.choose_spec
    · intro h; exact hu.unique h hu.exists.choose_spec
  · simp only [hu, dite_false, false_and, false_or, not_false_eq_true, true_and]

end UniqueOrZero

end Calc

end FirstOrder.Language
