module

public import PseudoExpSection2.ConvexTranslation
public import PseudoExpSection2.TKVFModels
public import PseudoExpSection2.LemmaP
public import PseudoExpSection3.Geometry

/-!
# Definability with a visible base

Section 3 of the paper fixes a small substructure `𝕊` of the monster model and regards it as part
of the language, so "definable" means `𝕊`-definable. Definition 3.2 also asks for definability in
the `L_TRV`-reduct over `KΔ` of a polydisc.

* `TKDef P X`: `X ⊆ VF^α` is definable in `L_TK` with parameters from `P`.
* `CDefOn P X`: `X` is definable in the `T_convex`-reduct `(VF, 𝒪)` with parameters from `P`. Since
  `L_TRV` is a definitional expansion of the `T_convex`-reduct (the sort `RV` is
  `VF^× / (1 + 𝔪)`), this is "`L_TRV`-definable over `P`" for subsets of `VF^α`.
* `KΔof S w = KΔ(S ∪ {w})`: `KΔ` of the polydisc with `lg`-data `w`, over the base `S`
  (Notation 2.16, `KΔrel`).

`CDefOn P X` implies `TKDef P X` (`CDefOn.tkDef`), through the translation of `convexLanguage` into
`L_TK` (Section 2, `convexToTK`).
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

variable (D : TKVFModel hT hexp M)

/-- `X` is definable in `L_TK` with parameters from `P`. -/
@[expose] def TKDef (P : Set M) {α : Type*} (X : Set (α → M)) : Prop :=
  let _ := D.toLTKStructure
  P.Definable (LTK L) X

/-- `X` is definable in the `T_convex`-reduct `(VF, 𝒪)` with parameters from `P`, that is,
`L_TRV`-definable over `P`. -/
@[expose] def CDefOn (P : Set M) {α : Type*} (X : Set (α → M)) : Prop :=
  let _ := convexStructure D.valuationSubring L
  P.Definable (convexLanguage L) X

/-- `KΔ` of the polydisc with `lg`-data `w`, over the base `S`. -/
@[expose] def KΔof (S : Set M) {n : ℕ} (w : Fin n → M) : Set M := KΔrel D (S ∪ Set.range w)

variable {D}

section TKDef

variable {P Q : Set M} {α β : Type*}

theorem TKDef.mono {X : Set (α → M)} (h : D.TKDef P X) (hPQ : P ⊆ Q) : D.TKDef Q X := by
  let _ := D.toLTKStructure
  exact Set.Definable.mono h hPQ

theorem TKDef.inter {X Y : Set (α → M)} (h : D.TKDef P X) (h' : D.TKDef P Y) :
    D.TKDef P (X ∩ Y) := by
  let _ := D.toLTKStructure
  exact Set.Definable.inter h h'

theorem TKDef.union {X Y : Set (α → M)} (h : D.TKDef P X) (h' : D.TKDef P Y) :
    D.TKDef P (X ∪ Y) := by
  let _ := D.toLTKStructure
  exact Set.Definable.union h h'

theorem TKDef.compl {X : Set (α → M)} (h : D.TKDef P X) : D.TKDef P Xᶜ := by
  let _ := D.toLTKStructure
  exact Set.Definable.compl h

theorem TKDef.diff {X Y : Set (α → M)} (h : D.TKDef P X) (h' : D.TKDef P Y) :
    D.TKDef P (X \ Y) := h.inter h'.compl

theorem TKDef.preimage_comp (f : α → β) {X : Set (α → M)} (h : D.TKDef P X) :
    D.TKDef P ((fun g : β → M => g ∘ f) ⁻¹' X) := by
  let _ := D.toLTKStructure
  exact Set.Definable.preimage_comp f h

theorem TKDef.image_comp [Finite α] [Finite β] (f : α → β) {X : Set (β → M)}
    (h : D.TKDef P X) : D.TKDef P ((fun g : β → M => g ∘ f) '' X) := by
  let _ := D.toLTKStructure
  exact Set.Definable.image_comp h f

theorem tkDef_univ : D.TKDef P (Set.univ : Set (α → M)) := by
  let _ := D.toLTKStructure
  exact Set.definable_univ

theorem tkDef_empty : D.TKDef P (∅ : Set (α → M)) := by
  let _ := D.toLTKStructure
  exact Set.definable_empty

theorem TKDef.congr {X Y : Set (α → M)} (h : D.TKDef P X) (e : X = Y) : D.TKDef P Y := e ▸ h

end TKDef

section CDefOn

variable {P Q : Set M} {α β : Type*}

theorem CDefOn.mono {X : Set (α → M)} (h : D.CDefOn P X) (hPQ : P ⊆ Q) : D.CDefOn Q X := by
  let _ := convexStructure D.valuationSubring L
  exact Set.Definable.mono h hPQ

theorem CDefOn.inter {X Y : Set (α → M)} (h : D.CDefOn P X) (h' : D.CDefOn P Y) :
    D.CDefOn P (X ∩ Y) := by
  let _ := convexStructure D.valuationSubring L
  exact Set.Definable.inter h h'

theorem CDefOn.union {X Y : Set (α → M)} (h : D.CDefOn P X) (h' : D.CDefOn P Y) :
    D.CDefOn P (X ∪ Y) := by
  let _ := convexStructure D.valuationSubring L
  exact Set.Definable.union h h'

theorem CDefOn.compl {X : Set (α → M)} (h : D.CDefOn P X) : D.CDefOn P Xᶜ := by
  let _ := convexStructure D.valuationSubring L
  exact Set.Definable.compl h

theorem CDefOn.preimage_comp (f : α → β) {X : Set (α → M)} (h : D.CDefOn P X) :
    D.CDefOn P ((fun g : β → M => g ∘ f) ⁻¹' X) := by
  let _ := convexStructure D.valuationSubring L
  exact Set.Definable.preimage_comp f h

theorem CDefOn.image_comp [Finite α] [Finite β] (f : α → β) {X : Set (β → M)}
    (h : D.CDefOn P X) : D.CDefOn P ((fun g : β → M => g ∘ f) '' X) := by
  let _ := convexStructure D.valuationSubring L
  exact Set.Definable.image_comp h f

theorem cdefOn_univ : D.CDefOn P (Set.univ : Set (α → M)) := by
  let _ := convexStructure D.valuationSubring L
  exact Set.definable_univ

theorem cdefOn_empty : D.CDefOn P (∅ : Set (α → M)) := by
  let _ := convexStructure D.valuationSubring L
  exact Set.definable_empty

theorem CDefOn.congr {X Y : Set (α → M)} (h : D.CDefOn P X) (e : X = Y) : D.CDefOn P Y :=
  e ▸ h

/-- `L_TRV`-definable sets are `L_TK`-definable over the same parameters. -/
theorem CDefOn.tkDef {X : Set (α → M)} (h : D.CDefOn P X) : D.TKDef P X := by
  let _ := convexStructure D.valuationSubring L
  let _ := D.toLTKStructure
  unfold CDefOn at h
  rw [Set.definable_iff_exists_formula_sum] at h
  obtain ⟨φ, rfl⟩ := h
  rw [TKDef, Set.definable_iff_exists_formula_sum]
  refine ⟨convexToTK hT.terms φ, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq]
  exact (realize_convexToTK D.interprets_terms D.valuationSubring (fun _ => Iff.rfl) φ _
    default).symm

end CDefOn

end TKVFModel

end PseudoExp.Section2
