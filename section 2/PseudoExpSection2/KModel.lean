module

public import PseudoExpSection2.KResidue
public import Mathlib.Algebra.Order.Field.Subfield
import all Section2.FieldCellTransfer

/-!
# `K` as a model of `T`

The predicate `K` of a model of `TKVF` is an elementary `L_T`-substructure (Remark 2.3). This file
gives the substructure type `D.kSubstructure` the ordered-field structure of the subfield `K`, and
shows that it is an ordered field interpreting the terms of `L_T`, and a model of `T`. Hence the
results that `T` gives about its models apply to `K`, notably o-minimality (`isOMinimal_K`).
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u v w

variable {L : Language.{u, v}} {T : L.Theory} {E : Type w} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}

namespace TKVFModel

variable {M : Type w} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M] (D : TKVFModel hT hexp M)

noncomputable instance kField : Field D.kSubstructure := inferInstanceAs (Field D.K)

noncomputable instance kLinearOrder : LinearOrder D.kSubstructure :=
  inferInstanceAs (LinearOrder D.K)

instance kIsStrictOrderedRing : IsStrictOrderedRing D.kSubstructure :=
  inferInstanceAs (IsStrictOrderedRing D.K)

@[simp] theorem k_coe_zero : ((0 : D.kSubstructure) : M) = 0 := rfl
@[simp] theorem k_coe_one : ((1 : D.kSubstructure) : M) = 1 := rfl
@[simp] theorem k_coe_add (x y : D.kSubstructure) : ((x + y : D.kSubstructure) : M) = x + y := rfl
@[simp] theorem k_coe_mul (x y : D.kSubstructure) : ((x * y : D.kSubstructure) : M) = x * y := rfl
@[simp] theorem k_coe_sub (x y : D.kSubstructure) : ((x - y : D.kSubstructure) : M) = x - y := rfl
@[simp] theorem k_coe_neg (x : D.kSubstructure) : ((-x : D.kSubstructure) : M) = -x := rfl
@[simp] theorem k_coe_inv (x : D.kSubstructure) : ((x⁻¹ : D.kSubstructure) : M) = (x : M)⁻¹ :=
  rfl
@[simp] theorem k_coe_div (x y : D.kSubstructure) : ((x / y : D.kSubstructure) : M) = x / y :=
  rfl
theorem k_le_iff (x y : D.kSubstructure) : x ≤ y ↔ (x : M) ≤ y := Iff.rfl
theorem k_lt_iff (x y : D.kSubstructure) : x < y ↔ (x : M) < y := Iff.rfl

/-- `K` interprets the ordered-field terms of `L_T`. -/
theorem interprets_terms_K : InterpretsOrderedFieldTerms (A := D.kSubstructure) hT.terms := by
  have hF := D.interprets_terms
  have hreal : ∀ {β : Type} (t : L.Term β) (w : β → D.kSubstructure),
      ((t.realize w : D.kSubstructure) : M) = t.realize (fun b => (w b : M)) := by
    intro β t w
    exact (HomClass.realize_term D.kSubstructure.subtype).symm
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · apply Subtype.ext
    rw [hreal, show (fun b => ((Empty.elim b : D.kSubstructure) : M)) = Empty.elim from
      funext fun e => e.elim, hF.zero]
    rfl
  · intro x
    apply Subtype.ext
    rw [hreal, hF.sub]
    rfl
  · intro x
    apply Subtype.ext
    rw [hreal, hF.mul]
    rfl
  · intro x
    apply Subtype.ext
    rw [hreal, hF.inv]
    rfl
  · apply Subtype.ext
    rw [hreal, show (fun b => ((Empty.elim b : D.kSubstructure) : M)) = Empty.elim from
      funext fun e => e.elim, hF.one]
    rfl
  · intro x
    show RelMap hT.terms.le (fun i => (x i : M)) ↔ (x 0 : M) ≤ x 1
    exact hF.le _

/-- `K` is a model of `T`. -/
theorem models_T_K : D.kSubstructure ⊨ T := by
  have : M ⊨ T := D.models_T
  have : T.IsUniversal := hT.universal
  exact Theory.IsUniversal.models_of_embedding D.kSubstructure.subtype

/-- `K` is o-minimal, as a model of the o-minimal theory `T`. -/
theorem isOMinimal_K : IsOMinimal (K := D.kSubstructure) L := by
  have : D.kSubstructure ⊨ T := D.models_T_K
  exact hT.ominimal D.kSubstructure D.interprets_terms_K

end TKVFModel

/-- Generalized Euler's `IsOMinimalFieldTheory` (corrected in its release v1.0.2, and so in the
pinned release v1.0.4) asks for o-minimality of the models of `T` under every family of
ordered-field terms of `L`; so it gives the o-minimality that `Hypogenous` asks for, under the
terms `F`. -/
theorem isOMinimalOrderedFieldTheory_of_isOMinimalFieldTheory {T : L.Theory}
    (h : IsOMinimalFieldTheory.{u, v, w} T) (F : OrderedFieldTerms L) :
    IsOMinimalOrderedFieldTheory.{u, v, w} T F :=
  fun A _ _ _ _ _ hA => h A F hA

end PseudoExp.Section2
