module

public import Mathlib.Logic.Relation

/-!
# Generic induction lemmas from generalized Euler

Decision U4: these lemmas are copied, with their proofs, from generalized Euler
(`daviddhilbert/generalized-Euler`, revision `b2682573`, Apache License 2.0; the file is unchanged
at releases v1.0.2, `1a631ea`, and v1.0.4, `fc88d5f`), section 5, `Section5/BlowupIteration.lean`:

* `BlowupSteps`, `blowupSteps_trans` and `blowup_exact_grid`: exact complementary lengths from a
  one-step diamond, the formal content of [Yin I, Lemma 5.29] (Lemma 4.13).

They use nothing but Mathlib. Only the namespace is changed. Decision U4 also copied
`contraction_order_of_adjacent_exchange` and `contraction_class_along_unary_chain`, from
`Section5/ContractionOrderInduction.lean`; they were removed on 30 November 2026, unused: the
independence of the order of contraction (`OrderIndep`) and the chains of relatively unary
bijections (`Hyp4X.contrVal_eq_of_chain`) are proved directly.
-/

@[expose] public section

namespace PseudoExp.Section4.Generic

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
