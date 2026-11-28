module

public import PseudoExpSection2.ExtensionFromQE
public import PseudoExpSection2.LanguageTK
import all Section2.ConvexLanguage

/-!
# `T_convex` inside `TKVF`: translation of formulas and saturation

generalized Euler's `convexLanguage L` is `L_T` with a predicate for the valuation ring. In a model
of `TKVF` the valuation ring is `𝒪 = {x | |vv x| ≤ 1}`. So every `convexLanguage`-formula
translates into an `L_TK`-formula with the same meaning (`convexToTK`, `realize_convexToTK`).

Consequently a model of `TKVF` that is `κ`-saturated in `L_TK` is `κ`-saturated as a model of
`T_convex` (`isSat_convex_of_isSat`). This is used in the final stage of the
quantifier-elimination proof, where the cited QE of `T_convex` extends embeddings.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u v

variable {L : Language.{u, v}}

/-- A `convexLanguage`-term is an `L_T`-term, read in `L_TK`. -/
@[expose] def convexTermToTK {β : Type*} : (convexLanguage L).Term β → (LTK L).Term β
  | .var b => .var b
  | .func (Sum.inl f) ts => .func ((LHom.sumInl : L →ᴸ LTK L).onFunction f)
      (fun i => convexTermToTK (ts i))
  | .func (Sum.inr f) _ => Empty.elim f

variable (F : OrderedFieldTerms L)

/-- The translation of `convexLanguage`-formulas into `L_TK`, reading `O(t)` as `|vv t| ≤ 1`. -/
@[expose] def convexToTK {α : Type*} : ∀ {n}, (convexLanguage L).BoundedFormula α n →
    (LTK L).BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (convexTermToTK t₁) (convexTermToTK t₂)
  | n, .rel R ts => match R, ts with
    | Sum.inl r, ts => .rel ((LHom.sumInl : L →ᴸ LTK L).onRelation r)
        (fun i => convexTermToTK (ts i))
    | Sum.inr RingPredicate.mem, ts =>
        BoundedFormula.relabel (fun z : α ⊕ Fin n => z)
          (absLeOneF F (appT .vv (convexTermToTK (ts 0))))
  | _, .imp φ ψ => .imp (convexToTK φ) (convexToTK ψ)
  | _, .all φ => .all (convexToTK φ)

section Realize

variable {F} {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [L.Structure M]
  [(LTK L).Structure M] [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn M]
  (hF : InterpretsOrderedFieldTerms (A := M) F) (O : ValuationSubring M)
  (hO : ∀ x, x ∈ O ↔ |tkFun L .vv x| ≤ 1)
include hF hO

omit hF hO [IsStrictOrderedRing M] [LinearOrder M] in
theorem realize_convexTermToTK {β : Type*} (t : (convexLanguage L).Term β) (w : β → M) :
    letI := convexStructure O L
    (convexTermToTK t).realize w = t.realize w := by
  let _ := convexStructure O L
  induction t with
  | var b => rfl
  | func f ts ih =>
    rcases f with f | f
    · simp only [convexTermToTK, Term.realize_func, LHom.map_onFunction, ih]
      rfl
    · exact Empty.elim f

theorem realize_convexToTK {α : Type*} {n : ℕ} (φ : (convexLanguage L).BoundedFormula α n)
    (v : α → M) (xs : Fin n → M) :
    letI := convexStructure O L
    (convexToTK F φ).Realize v xs ↔ φ.Realize v xs := by
  let _ := convexStructure O L
  induction φ with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
    simp only [convexToTK, BoundedFormula.Realize, realize_convexTermToTK O]
  | rel R ts =>
    rcases R with r | r
    · simp only [convexToTK, BoundedFormula.Realize, LHom.map_onRelation,
        realize_convexTermToTK O]
      rfl
    · cases r
      simp only [convexToTK, BoundedFormula.realize_relabel]
      rw [show (Sum.elim v (xs ∘ Fin.castAdd 0) ∘ fun z : α ⊕ Fin _ => z) = Sum.elim v xs from by
        funext z; rcases z with a | i <;> rfl]
      rw [show (xs ∘ Fin.natAdd _ : Fin 0 → M) = default from Subsingleton.elim _ _]
      change Formula.Realize (absLeOneF F (appT .vv (convexTermToTK (ts 0)))) (Sum.elim v xs) ↔ _
      rw [realize_absLeOneF hF, realize_appT, realize_convexTermToTK O, ← hO]
      exact Iff.rfl
  | imp φ ψ ih₁ ih₂ =>
    simp only [convexToTK, BoundedFormula.Realize]
    exact imp_congr (ih₁ xs) (ih₂ xs)
  | all φ ih =>
    simp only [convexToTK, BoundedFormula.Realize]
    exact forall_congr' fun x => ih _

end Realize

section Saturation

universe w

variable {L : Language.{w, w}} {F : OrderedFieldTerms L} {M : Type w} [Field M] [LinearOrder M]
  [IsStrictOrderedRing M] [L.Structure M] [(LTK L).Structure M]
  [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn M]

/-- A model of `TKVF` that is `κ`-saturated in `L_TK` is `κ`-saturated as a `T_convex`-model. -/
theorem isSat_convex_of_isSat (hF : InterpretsOrderedFieldTerms (A := M) F)
    (O : ValuationSubring M) (hO : ∀ x, x ∈ O ↔ |tkFun L .vv x| ≤ 1) {κ : Cardinal.{w}}
    (hsat : SaturatedExtension.IsSat (L := LTK L) M κ) :
    letI := convexStructure O L
    SaturatedExtension.IsSat (L := convexLanguage L) M κ := by
  let _ := convexStructure O L
  intro α v hα n p hp
  obtain ⟨x, hx⟩ := hsat α v hα (convexToTK F '' p) (by
    intro l hl
    let pre : ∀ ψ ∈ l, (convexLanguage L).BoundedFormula α n := fun ψ h =>
      Classical.choose (hl ψ h)
    have hpre : ∀ ψ (h : ψ ∈ l), pre ψ h ∈ p ∧ convexToTK F (pre ψ h) = ψ := fun ψ h =>
      Classical.choose_spec (hl ψ h)
    obtain ⟨x, hx⟩ := hp (l.attach.map fun ψ : {ψ // ψ ∈ l} => pre ψ.1 ψ.2) (by
      intro χ hχ
      obtain ⟨ψ, -, rfl⟩ := List.mem_map.mp hχ
      exact (hpre ψ.1 ψ.2).1)
    refine ⟨x, fun ψ hψ => ?_⟩
    rw [← (hpre ψ hψ).2, realize_convexToTK hF O hO]
    exact hx _ (List.mem_map.mpr ⟨⟨ψ, hψ⟩, List.mem_attach _ _, rfl⟩))
  exact ⟨x, fun φ hφ => (realize_convexToTK hF O hO φ v x).mp (hx _ ⟨φ, hφ, rfl⟩)⟩

end Saturation

end PseudoExp.Section2
