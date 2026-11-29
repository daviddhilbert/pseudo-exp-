module

public import PseudoExpSection2.StarPrelim
public import PseudoExpSection2.ExtensionFromQE
import all Section2.ConvexLanguage

/-!
# Closed partial elementary relations

The construction (★) builds an embedding as the union of a chain of relations `R ⊆ N × V`. This
file collects what is used about such relations.

* `Closed2 R`: `R` is partial elementary (`PE2`) and its domain `Dom R` is closed under the
  function symbols. Then `R` respects every term, the field operations, the order, and the named
  powers (`Closed2.realize_term`, `Closed2.mul_mem`, `Closed2.le_iff`, `Closed2.pw_mem`, …).
* `domSub`, `domEmb`: a closed relation is the graph of an embedding of the substructure `Dom R`.
* `graphOf`: conversely, the graph of an embedding of a substructure is closed, when `T` eliminates
  quantifiers.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u

variable {L : Language.{u, u}}

section Relations

variable {N V : Type u} [L.Structure N] [L.Structure V]

/-- The domain of a relation. -/
@[expose] def Dom (R : Set (N × V)) : Set N := {x | ∃ y, (x, y) ∈ R}

theorem mem_Dom {R : Set (N × V)} {x : N} {y : V} (h : (x, y) ∈ R) : x ∈ Dom R := ⟨y, h⟩

theorem mem_Dom_sUnion {c : Set (Set (N × V))} {x : N} :
    x ∈ Dom (⋃₀ c) ↔ ∃ R ∈ c, x ∈ Dom R := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨R, hR, hxy⟩ := Set.mem_sUnion.mp hy
    exact ⟨R, hR, y, hxy⟩
  · rintro ⟨R, hR, y, hxy⟩
    exact ⟨y, Set.mem_sUnion.mpr ⟨R, hR, hxy⟩⟩

theorem Dom_mono {R R' : Set (N × V)} (h : R ⊆ R') : Dom R ⊆ Dom R' :=
  fun _ ⟨y, hy⟩ => ⟨y, h hy⟩

theorem comp_vec2 {α β : Type*} (f : α → β) (a b : α) : f ∘ ![a, b] = ![f a, f b] := by
  funext i
  fin_cases i <;> rfl

theorem comp_vec1 {α β : Type*} (f : α → β) (a : α) : f ∘ ![a] = ![f a] := by
  funext i
  fin_cases i
  rfl

/-- A partial elementary relation whose domain is closed under the function symbols. -/
structure Closed2 (R : Set (N × V)) : Prop where
  pe : PE2 (L := L) R
  closed : ∀ {n} (f : L.Functions n) (x : Fin n → N), (∀ i, x i ∈ Dom R) → funMap f x ∈ Dom R

namespace Closed2

variable {R : Set (N × V)}

theorem term_mem (h : Closed2 (L := L) R) {β : Type*} (t : L.Term β) (xs : β → N)
    (hxs : ∀ i, xs i ∈ Dom R) : t.realize xs ∈ Dom R := by
  induction t with
  | var i => exact hxs i
  | func f ts ih => exact h.closed f _ ih

theorem realize_term (h : Closed2 (L := L) R) {n : ℕ} (t : L.Term (Fin n)) (xs : Fin n → N)
    (ys : Fin n → V) (hxy : ∀ i, (xs i, ys i) ∈ R) : (t.realize xs, t.realize ys) ∈ R := by
  obtain ⟨w, hw⟩ := h.term_mem t xs (fun i => mem_Dom (hxy i))
  let z : Fin (n + 1) → N × V := Fin.snoc (fun i => (xs i, ys i)) (t.realize xs, w)
  have hz : ∀ i, z i ∈ R := fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [z, Fin.snoc_last] using hw
    · simpa only [z, Fin.snoc_castSucc] using hxy j
  have h' := h.pe ((t.relabel Fin.castSucc).equal (Term.var (Fin.last n))) z hz
  have e₁ : Prod.fst ∘ z = Fin.snoc xs (t.realize xs) := by
    simp only [z, Fin.comp_snoc]; rfl
  have e₂ : Prod.snd ∘ z = Fin.snoc ys w := by
    simp only [z, Fin.comp_snoc]; rfl
  rw [e₁, e₂] at h'
  simp only [Formula.realize_equal, Term.realize_relabel, Term.realize_var,
    Fin.snoc_comp_castSucc, Fin.snoc_last] at h'
  rw [h'.mp trivial]
  exact hw

theorem realize_closedTerm (h : Closed2 (L := L) R) (t : L.Term Empty) :
    (t.realize (Empty.elim : Empty → N), t.realize (Empty.elim : Empty → V)) ∈ R := by
  have := h.realize_term (t.relabel (Empty.elim : Empty → Fin 0)) finZeroElim finZeroElim
    (fun i => i.elim0)
  simp only [Term.realize_relabel] at this
  convert this using 3

theorem funMap_mem (h : Closed2 (L := L) R) {n : ℕ} (f : L.Functions n) (xs : Fin n → N)
    (ys : Fin n → V) (hxy : ∀ i, (xs i, ys i) ∈ R) : (funMap f xs, funMap f ys) ∈ R := by
  have := h.realize_term (Term.func f fun i => Term.var i) xs ys hxy
  simpa only [Term.realize_func, Term.realize_var] using this

theorem relMap_iff (h : Closed2 (L := L) R) {n : ℕ} (r : L.Relations n) (xs : Fin n → N)
    (ys : Fin n → V) (hxy : ∀ i, (xs i, ys i) ∈ R) : RelMap r ys ↔ RelMap r xs := by
  have := h.pe (r.formula fun i => Term.var i) (fun i => (xs i, ys i)) hxy
  simp only [Formula.realize_rel, Term.realize_var] at this
  exact this.symm

theorem eq_iff (h : Closed2 (L := L) R) {a b : N} {a' b' : V} (ha : (a, a') ∈ R)
    (hb : (b, b') ∈ R) : a' = b' ↔ a = b := by
  constructor
  · rintro rfl; exact PE2.injective h.pe ha hb
  · rintro rfl; exact PE2.functional h.pe ha hb

section Field

variable [Field N] [LinearOrder N] [Field V] [LinearOrder V] {F : OrderedFieldTerms L}
  (hFN : InterpretsOrderedFieldTerms (A := N) F) (hFV : InterpretsOrderedFieldTerms (A := V) F)
include hFN hFV

theorem zero_mem (h : Closed2 (L := L) R) : ((0 : N), (0 : V)) ∈ R := by
  have := h.realize_closedTerm F.zero
  rwa [hFN.zero, hFV.zero] at this

theorem one_mem (h : Closed2 (L := L) R) : ((1 : N), (1 : V)) ∈ R := by
  have := h.realize_closedTerm F.one
  rwa [hFN.one, hFV.one] at this

theorem mul_mem (h : Closed2 (L := L) R) {a b : N} {a' b' : V} (ha : (a, a') ∈ R)
    (hb : (b, b') ∈ R) : (a * b, a' * b') ∈ R := by
  have := h.realize_term F.mul ![a, b] ![a', b'] (fun i => by fin_cases i <;> assumption)
  rwa [hFN.mul, hFV.mul] at this

theorem sub_mem (h : Closed2 (L := L) R) {a b : N} {a' b' : V} (ha : (a, a') ∈ R)
    (hb : (b, b') ∈ R) : (a - b, a' - b') ∈ R := by
  have := h.realize_term F.sub ![a, b] ![a', b'] (fun i => by fin_cases i <;> assumption)
  rwa [hFN.sub, hFV.sub] at this

theorem inv_mem (h : Closed2 (L := L) R) {a : N} {a' : V} (ha : (a, a') ∈ R) :
    (a⁻¹, a'⁻¹) ∈ R := by
  have := h.realize_term F.inv ![a] ![a'] (fun i => by fin_cases i; assumption)
  rwa [hFN.inv, hFV.inv] at this

theorem neg_mem (h : Closed2 (L := L) R) {a : N} {a' : V} (ha : (a, a') ∈ R) :
    (-a, -a') ∈ R := by
  have := h.sub_mem hFN hFV (h.zero_mem hFN hFV) ha
  rwa [zero_sub, zero_sub] at this

theorem add_mem (h : Closed2 (L := L) R) {a b : N} {a' b' : V} (ha : (a, a') ∈ R)
    (hb : (b, b') ∈ R) : (a + b, a' + b') ∈ R := by
  have := h.sub_mem hFN hFV ha (h.neg_mem hFN hFV hb)
  rwa [sub_neg_eq_add, sub_neg_eq_add] at this

theorem div_mem (h : Closed2 (L := L) R) {a b : N} {a' b' : V} (ha : (a, a') ∈ R)
    (hb : (b, b') ∈ R) : (a / b, a' / b') ∈ R := by
  have := h.mul_mem hFN hFV ha (h.inv_mem hFN hFV hb)
  rwa [← div_eq_mul_inv, ← div_eq_mul_inv] at this

theorem le_iff (h : Closed2 (L := L) R) {a b : N} {a' b' : V} (ha : (a, a') ∈ R)
    (hb : (b, b') ∈ R) : a' ≤ b' ↔ a ≤ b := by
  have := h.relMap_iff F.le ![a, b] ![a', b'] (fun i => by fin_cases i <;> assumption)
  rw [hFN.le, hFV.le] at this
  exact this

theorem lt_iff (h : Closed2 (L := L) R) {a b : N} {a' b' : V} (ha : (a, a') ∈ R)
    (hb : (b, b') ∈ R) : a' < b' ↔ a < b := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, h.le_iff hFN hFV ha hb, Ne, h.eq_iff ha hb]

theorem pos_iff (h : Closed2 (L := L) R) {a : N} {a' : V} (ha : (a, a') ∈ R) :
    0 < a' ↔ 0 < a :=
  h.lt_iff hFN hFV (h.zero_mem hFN hFV) ha

theorem abs_mem [IsOrderedAddMonoid N] [IsOrderedAddMonoid V] (h : Closed2 (L := L) R) {a : N}
    {a' : V} (ha : (a, a') ∈ R) : (|a|, |a'|) ∈ R := by
  rcases le_or_gt 0 a with h0 | h0
  · have h0' : 0 ≤ a' := (h.le_iff hFN hFV (h.zero_mem hFN hFV) ha).mpr h0
    rwa [abs_of_nonneg h0, abs_of_nonneg h0']
  · have h0' : a' < 0 := (h.lt_iff hFN hFV ha (h.zero_mem hFN hFV)).mpr h0
    rw [abs_of_neg h0, abs_of_neg h0']
    exact h.neg_mem hFN hFV ha

end Field

section Powers

variable {T : L.Theory} {E : Type u} [_root_.Field E] [Field N] [LinearOrder N]
  [IsStrictOrderedRing N] [Field V] [LinearOrder V] [IsStrictOrderedRing V]

theorem pw_mem (hT : Hypogenous T E) [N ⊨ T] (h : Closed2 (L := L) R)
    (gN : NamedFieldPowers N hT.graph) (gV : NamedFieldPowers V hT.graph) (e : E) {a : N}
    {a' : V} (ha : (a, a') ∈ R) : (pw gN e a, pw gV e a') ∈ R := by
  obtain ⟨w, hw⟩ := pw_mem_of_closed hT gN (Dom R) (fun f x hx => h.closed f x hx) e (mem_Dom ha)
  have h' := h.pe (hT.graph e) ![(a, a'), (pw gN e a, w)]
    (fun i => by fin_cases i <;> assumption)
  rw [comp_vec2, comp_vec2] at h'
  simp only [realize_graph_iff gN, realize_graph_iff gV] at h'
  rwa [← h'.mp trivial] at hw

end Powers

end Closed2

/-! ### Substructures and embeddings -/

variable {R : Set (N × V)}

/-- The domain of a closed relation, as a substructure. -/
@[expose] def domSub (h : Closed2 (L := L) R) : L.Substructure N where
  carrier := Dom R
  fun_mem := fun {_} f x hx => h.closed f x hx

theorem mem_domSub (h : Closed2 (L := L) R) {x : N} : x ∈ domSub h ↔ x ∈ Dom R := Iff.rfl

/-- A closed relation is the graph of an embedding of its domain. -/
noncomputable def domEmb (h : Closed2 (L := L) R) : domSub h ↪[L] V where
  toFun x := Classical.choose x.2
  inj' a b hab := by
    have ha : ((a : N), Classical.choose a.2) ∈ R := Classical.choose_spec a.2
    have hb : ((b : N), Classical.choose b.2) ∈ R := Classical.choose_spec b.2
    have hab' : Classical.choose a.2 = Classical.choose b.2 := hab
    rw [hab'] at ha
    exact Subtype.ext (PE2.injective h.pe ha hb)
  map_fun' {n} f x := by
    have hx : ∀ i, (((x i : domSub h) : N), Classical.choose (x i).2) ∈ R :=
      fun i => Classical.choose_spec (x i).2
    have hf := h.funMap_mem f (fun i => ((x i : domSub h) : N)) _ hx
    have hfx : (((funMap f x : domSub h) : N), Classical.choose (funMap f x).2) ∈ R :=
      Classical.choose_spec (funMap f x).2
    exact PE2.functional h.pe hfx hf
  map_rel' {n} r x := by
    have hx : ∀ i, (((x i : domSub h) : N), Classical.choose (x i).2) ∈ R :=
      fun i => Classical.choose_spec (x i).2
    exact h.relMap_iff r _ _ hx

theorem domEmb_mem (h : Closed2 (L := L) R) (x : domSub h) : ((x : N), domEmb h x) ∈ R :=
  Classical.choose_spec x.2

theorem domEmb_eq (h : Closed2 (L := L) R) {x : domSub h} {y : V} (hy : ((x : N), y) ∈ R) :
    domEmb h x = y :=
  PE2.functional h.pe (domEmb_mem h x) hy

/-- The graph of an embedding of a substructure. -/
@[expose] def graphOf {D : L.Substructure N} (f : D ↪[L] V) : Set (N × V) :=
  Set.range fun z : D => ((z : N), f z)

theorem mem_graphOf {D : L.Substructure N} (f : D ↪[L] V) (z : D) : ((z : N), f z) ∈ graphOf f :=
  ⟨z, rfl⟩

theorem mem_graphOf_iff {D : L.Substructure N} (f : D ↪[L] V) {x : N} {y : V} :
    (x, y) ∈ graphOf f ↔ ∃ h : x ∈ D, f ⟨x, h⟩ = y := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
    exact ⟨z.2, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

theorem Dom_graphOf {D : L.Substructure N} (f : D ↪[L] V) : Dom (graphOf f) = D := by
  ext x
  constructor
  · rintro ⟨y, hy⟩
    exact ((mem_graphOf_iff f).mp hy).1
  · intro hx
    exact ⟨f ⟨x, hx⟩, mem_graphOf f ⟨x, hx⟩⟩

/-- The graph of an embedding of a substructure into a model of a theory with QE is closed. -/
theorem closed2_graphOf {T : L.Theory} [N ⊨ T] [V ⊨ T] [Nonempty N] [Nonempty V]
    (hqe : EliminatesQuantifiers T) {D : L.Substructure N} (f : D ↪[L] V) :
    Closed2 (L := L) (graphOf f) := by
  refine ⟨?_, ?_⟩
  · intro n φ x hx
    choose s hs using hx
    have e₁ : Prod.fst ∘ x = D.subtype ∘ s := funext fun i => by
      rw [Function.comp_apply, ← hs i]; rfl
    have e₂ : Prod.snd ∘ x = f ∘ s := funext fun i => by
      rw [Function.comp_apply, ← hs i]; rfl
    rw [e₁, e₂]
    exact partialElementaryOfQE hqe D.subtype f φ s
  · intro n g x hx
    rw [Dom_graphOf] at hx ⊢
    exact D.fun_mem g x hx

/-- The graph of an extension contains the old relation. -/
theorem subset_graphOf {R : Set (N × V)} (h : Closed2 (L := L) R) {D' : L.Substructure N}
    (f' : D' ↪[L] V) (hD : (Dom R : Set N) ⊆ D')
    (hext : ∀ x : domSub h, f' ⟨x, hD x.2⟩ = domEmb h x) : R ⊆ graphOf f' := by
  rintro ⟨x, y⟩ hxy
  rw [mem_graphOf_iff]
  refine ⟨hD (mem_Dom hxy), ?_⟩
  rw [hext ⟨x, mem_Dom hxy⟩, domEmb_eq h (x := ⟨x, mem_Dom hxy⟩) hxy]

end Relations

end PseudoExp.Section2
