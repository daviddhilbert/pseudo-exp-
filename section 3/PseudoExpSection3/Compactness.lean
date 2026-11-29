module

public import Mathlib.ModelTheory.Definability
public import Section2.SaturatedElementaryExtension

/-!
# Compactness in a saturated model

The proofs of Section 3 often say "by compactness". Each time, a definable set is covered by a
family of definable sets, and finitely many of them suffice. This is saturation: if no finite
subfamily covered `X`, the type "in `X` and in none of the `V i`" would be finitely satisfiable over
the parameters, hence realized, which contradicts the cover.

* `exists_finite_subcover`: in a `κ`-saturated structure, if `X` and all `V i` are definable over
  `P` with `|P| < κ` and the `V i` cover `X`, then finitely many of them cover `X`. The family may
  be of any size.
-/

public section

namespace FirstOrder.Language

open Set GeneralizedEuler.Section2

universe u

variable {L : Language.{u, u}} {M : Type u} [L.Structure M]

/-- A formula with free variables `P ⊕ Fin n`, as a bounded formula over `P` in `n` variables. -/
@[expose] def formulaToBounded {P : Type u} {n : ℕ} (φ : L.Formula (P ⊕ Fin n)) :
    L.BoundedFormula P n :=
  BoundedFormula.relabel (id : P ⊕ Fin n → P ⊕ Fin n) φ

theorem realize_formulaToBounded {P : Type u} {n : ℕ} (φ : L.Formula (P ⊕ Fin n)) (v : P → M)
    (x : Fin n → M) : (formulaToBounded φ).Realize v x ↔ φ.Realize (Sum.elim v x) := by
  unfold formulaToBounded Formula.Realize
  rw [BoundedFormula.realize_relabel]
  have h1 : (Sum.elim v (x ∘ Fin.castAdd 0) ∘ (id : P ⊕ Fin n → P ⊕ Fin n)) = Sum.elim v x := by
    funext z; rcases z with z | z <;> rfl
  rw [h1]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

/-- **Compactness.** In a `κ`-saturated structure, a cover of a definable set by sets definable over
a set of fewer than `κ` parameters has a finite subcover. -/
theorem exists_finite_subcover {κ : Cardinal.{u}} (hsat : SaturatedExtension.IsSat (L := L) M κ)
    {P : Set M} (hP : Cardinal.mk P < κ) {n : ℕ} {X : Set (Fin n → M)} (hX : P.Definable L X)
    {ι : Type*} {V : ι → Set (Fin n → M)} (hV : ∀ i, P.Definable L (V i))
    (hcov : X ⊆ ⋃ i, V i) : ∃ s : Finset ι, X ⊆ ⋃ i ∈ s, V i := by
  classical
  rw [Set.definable_iff_exists_formula_sum] at hX
  obtain ⟨φX, hφX⟩ := hX
  have hV' := fun i => (Set.definable_iff_exists_formula_sum.mp (hV i))
  choose φ hφ using hV'
  let ψX := formulaToBounded φX
  let ψ : ι → L.BoundedFormula P n := fun i => (formulaToBounded (φ i)).not
  let v : P → M := Subtype.val
  have memX : ∀ x, x ∈ X ↔ ψX.Realize v x := fun x => by
    rw [realize_formulaToBounded, hφX]; rfl
  have memV : ∀ i x, x ∈ V i ↔ ¬ (ψ i).Realize v x := fun i x => by
    simp only [ψ, BoundedFormula.realize_not, not_not]
    rw [realize_formulaToBounded, hφ i]; rfl
  let p : Set (L.BoundedFormula P n) := insert ψX (Set.range ψ)
  by_contra hne
  push Not at hne
  have hfin : SaturatedExtension.FinSat (L := L) v p := by
    intro l hl
    have hl' : ∀ χ ∈ l, χ = ψX ∨ ∃ i, χ = ψ i := fun χ h => by
      rcases hl χ h with h | ⟨i, hi⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, hi.symm⟩
    let idx : L.BoundedFormula P n → Option ι := fun χ =>
      if h : ∃ i, χ = ψ i then some h.choose else none
    let s : Finset ι := (l.filterMap idx).toFinset
    obtain ⟨x, hxX, hxs⟩ := Set.not_subset.mp (hne s)
    refine ⟨x, fun χ hχ => ?_⟩
    rcases hl' χ hχ with rfl | ⟨i, rfl⟩
    · exact (memX x).mp hxX
    · have h : ∃ j, ψ i = ψ j := ⟨i, rfl⟩
      have hj : ψ i = ψ h.choose := h.choose_spec
      have hjs : h.choose ∈ s := by
        simp only [s, List.mem_toFinset, List.mem_filterMap]
        exact ⟨ψ i, hχ, by simp only [idx, h, ↓reduceDIte]⟩
      have hxj : x ∉ V h.choose := fun hx => hxs (Set.mem_biUnion hjs hx)
      rw [hj]
      by_contra hc
      exact hxj ((memV _ x).mpr hc)
  obtain ⟨x, hx⟩ := hsat P v hP p hfin
  have hxX : x ∈ X := (memX x).mpr (hx ψX (Set.mem_insert _ _))
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hxX)
  exact (memV i x).mp hi (hx (ψ i) (Set.mem_insert_of_mem _ ⟨i, rfl⟩))

end FirstOrder.Language
