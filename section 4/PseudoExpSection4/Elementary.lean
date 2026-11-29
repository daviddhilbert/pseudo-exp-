module

public import PseudoExpSection3.Definability
public import PseudoExpSection3
public import PseudoExpSection2.QECore

/-!
# The base is an elementary substructure

A set `S` closed under the symbols of `L_TK` is the carrier of an `L_TK`-substructure (`tkSub`),
which is a model of `TKVF` (Section 2, `TKVF.substructure_models`). Since `TKVF` eliminates
quantifiers (Theorem 2.13), the inclusion is elementary. Hence every nonempty `S`-definable set
has a point with coordinates in `S` (`exists_mem_of_tkDef`).

This is used to move parameters into `S`: in Theorem 4.2, and for the agreement of `Def^C_K` with
the `K(𝕊)`-definable sets of the field `K` (the paragraph after Definition 4.1).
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

variable {D : TKVFModel hT hexp M} {S : Set M}

/-- A set closed under the symbols of `L_TK` is closed under every function symbol of `L_TK`. -/
theorem _root_.PseudoExp.Section2.TKClosed.funMap_mem (hS : TKClosed D S) {n : ℕ} (f : (LTK L).Functions n)
    (x : Fin n → M) (hx : ∀ i, x i ∈ S) :
    (letI := D.toLTKStructure; Structure.funMap f x) ∈ S := by
  rcases f with f | s
  · exact hS.closed f x hx
  · cases s
    · exact hS.vv _ (hx 0)
    · exact hS.ac _ (hx 0)
    · exact hS.π _ (hx 0)
    · exact hS.exp _ (hx 0)
    · exact hS.log _ (hx 0)

variable (D) in
/-- The `L_TK`-substructure with carrier `S`. -/
@[expose] def tkSub (hS : TKClosed D S) :
    letI := D.toLTKStructure; (LTK L).Substructure M :=
  letI := D.toLTKStructure
  { carrier := S
    fun_mem := fun {_} f x hx => hS.funMap_mem f x hx }

/-- **Elementarity of the base.** If `S` is closed under `L_TK` and contains `0`, a nonempty
`S`-definable set has a point with all coordinates in `S`. Assumes the cited hypotheses of
Theorem 2.13 (through quantifier elimination). -/
theorem exists_mem_of_tkDef {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp) (hS : TKClosed D S)
    (hS0 : (0 : M) ∈ S) {α : Type*} [Finite α] {X : Set (α → M)} (hX : D.TKDef S X)
    (hne : X.Nonempty) : ∃ x ∈ X, ∀ i, x i ∈ S := by
  letI := D.toLTKStructure
  have hM : M ⊨ TKVF hT Texp := D.models_TKVF
  let N := D.tkSub hS
  have hN : N ⊨ TKVF hT Texp := TKVF.substructure_models hT hexp hM N
  haveI : Nonempty N := ⟨⟨0, hS0⟩⟩
  haveI : Nonempty M := ⟨0⟩
  let e : N ↪ₑ[LTK L] M :=
    elementaryEmbeddingOfQE (eliminatesQuantifiers_TKVF hT hexp hTc hres hval) N.subtype
  obtain ⟨φ, hφ⟩ := (Set.definable_iff_exists_formula_sum (L := LTK L)).mp hX
  -- `∃ x, φ(s, x)` holds in `M`, hence in `N`
  have hex : (φ.iExs α).Realize (fun s : S => (s : M)) := by
    obtain ⟨x, hx⟩ := hne
    rw [hφ] at hx
    exact (Formula.realize_iExs).mpr ⟨x, hx⟩
  have hexN : (φ.iExs α).Realize (fun s : S => (⟨s, s.2⟩ : N)) := by
    have := e.map_formula (φ.iExs α) (fun s : S => (⟨s, s.2⟩ : N))
    rw [← this]
    exact hex
  obtain ⟨y, hy⟩ := (Formula.realize_iExs).mp hexN
  refine ⟨fun i => (y i : M), ?_, fun i => (y i).2⟩
  rw [hφ]
  have := e.map_formula φ (Sum.elim (fun s : S => (⟨s, s.2⟩ : N)) y)
  rw [← this] at hy
  show φ.Realize (Sum.elim Subtype.val (fun i => (y i : M)))
  convert hy using 2
  funext a
  rcases a with a | a <;> rfl

end TKVFModel

end PseudoExp.Section2
