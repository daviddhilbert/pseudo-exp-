module

public import Mathlib.Logic.Relation
public import Mathlib.Data.List.Perm.Basic

/-!
# Generic induction lemmas from generalized Euler

Decision U4: these lemmas are copied, with their proofs, from generalized Euler
(`daviddhilbert/generalized-Euler`, revision `b2682573`, Apache License 2.0), section 5:

* `contraction_order_of_adjacent_exchange` and `contraction_class_along_unary_chain`, from
  `Section5/ContractionOrderInduction.lean`. They are the two steps of the proof of Proposition 4.25:
  order independence of contractions from adjacent exchanges, then a chain of relatively unary
  bijections one map at a time.
* `BlowupSteps`, `blowupSteps_trans` and `blowup_exact_grid`, from `Section5/BlowupIteration.lean`:
  exact complementary lengths from a one-step diamond, the formal content of [Yin I, Lemma 5.29]
  (Lemma 4.13).

They use nothing but Mathlib. Only the namespace is changed.
-/

@[expose] public section

namespace PseudoExp.Section4.Generic

section ContractionOrder

variable {I C : Type*} (equivClass : C → C → Prop) (he : Equivalence equivClass)

include he in
/-- Comparison after an arbitrary common prefix is sufficient for independence of the entire
contraction order. -/
theorem contraction_order_of_adjacent_exchange
    (contract : List I → C)
    (exchange : ∀ pre post i j,
      equivClass (contract (pre ++ i :: j :: post)) (contract (pre ++ j :: i :: post)))
    {a b : List I} (order : a.Perm b) :
    equivClass (contract a) (contract b) := by
  suffices h : ∀ pre, equivClass (contract (pre ++ a)) (contract (pre ++ b)) from h []
  induction order with
  | nil => intro pre; exact he.refl _
  | cons i _ ih =>
    intro pre
    simpa only [List.append_assoc, List.singleton_append] using ih (pre ++ [i])
  | swap i j post =>
    intro pre
    exact exchange pre post j i
  | trans _ _ ih₁ ih₂ =>
    intro pre
    exact he.trans (ih₁ pre) (ih₂ pre)

variable {F : Type*} (unaryArrow : F → F → Prop)

include he in
/-- Use an admissible contraction order at each relatively unary arrow and order independence at
its two endpoints. -/
theorem contraction_class_along_unary_chain
    (canonical : F → C) (chosen : F → List I → C)
    (compareOrder : ∀ a order, equivClass (canonical a) (chosen a order))
    (compareUnary : ∀ a b, unaryArrow a b →
      ∃ order, equivClass (chosen a order) (chosen b order))
    {a b : F} (chain : Relation.ReflTransGen unaryArrow a b) :
    equivClass (canonical a) (canonical b) := by
  induction chain with
  | refl => exact he.refl _
  | @tail x y _ hxy ih =>
    obtain ⟨order, eq⟩ := compareUnary x y hxy
    exact he.trans ih (he.trans (compareOrder x order)
      (he.trans eq (he.symm (compareOrder y order))))

end ContractionOrder

section BlowupGrid

variable {X : Type*} (step : X → X → Prop)

/-- A chain of exactly the specified number of forward steps. -/
def BlowupSteps : Nat → X → X → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ c, step a c ∧ BlowupSteps n c b

theorem blowupSteps_trans {a b c : X} {m n : Nat}
    (h : BlowupSteps step m a b) (g : BlowupSteps step n b c) :
    BlowupSteps step (m + n) a c := by
  induction m generalizing a with
  | zero =>
    have he : a = b := h
    subst a
    simpa only [Nat.zero_add] using g
  | succ m ih =>
    obtain ⟨x, hx, tail⟩ := h
    rw [Nat.succ_add]
    exact ⟨x, hx, ih tail⟩

variable (diamond : ∀ {a b c}, step a b → step a c → ∃ d, step b d ∧ step c d)

include diamond in
private theorem blowup_strip {a b c : X} {n : Nat}
    (h : step a b) (g : BlowupSteps step n a c) :
    ∃ d, BlowupSteps step n b d ∧ step c d := by
  induction n generalizing a b with
  | zero =>
    have he : a = c := g
    subst c
    exact ⟨b, rfl, h⟩
  | succ n ih =>
    obtain ⟨x, hx, tail⟩ := g
    obtain ⟨y, hby, hxy⟩ := diamond h hx
    obtain ⟨z, hyz, hcz⟩ := ih hxy tail
    exact ⟨z, ⟨y, hby, hyz⟩, hcz⟩

include diamond in
/-- A one-step diamond gives the exact complementary lengths of [Yin I, Lemma 5.29]. Empty blowup
loci are allowed as individual steps. -/
theorem blowup_exact_grid {a b c : X} {m n : Nat}
    (h : BlowupSteps step m a b) (g : BlowupSteps step n a c) :
    ∃ d, BlowupSteps step n b d ∧ BlowupSteps step m c d := by
  induction m generalizing a c with
  | zero =>
    have he : a = b := h
    subst b
    exact ⟨c, g, rfl⟩
  | succ m ih =>
    obtain ⟨x, hx, tail⟩ := h
    obtain ⟨y, hxy, hcy⟩ := blowup_strip step diamond hx g
    obtain ⟨z, hbz, hyz⟩ := ih tail hxy
    exact ⟨z, hbz, ⟨y, hcy, hyz⟩⟩

end BlowupGrid

end PseudoExp.Section4.Generic
