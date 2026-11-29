module

public import PseudoExpSection3.TKCalc
public import PseudoExpSection3.Correct

/-!
# Definability of the geometric operations

The hull of a definable set, its frozen coordinates, the relation "`z'` lies in the polydisc of the
hull through `z`", the normalization `normz`, and the map of a component with definable locus and
focus are all definable in `L_TK` over the same parameters.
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

open SignedValuedData

variable {D : TKVFModel hT hexp M} {P : Set M} {N : ℕ} {α : Type*} [Finite α]

open Classical

theorem TKFunV.coord {β : Type*} [Finite β] {F : (α → M) → (β → M)} (hF : D.TKFunV P F)
    (j : β) : D.TKFun1 P fun u => F u j := by
  let _ := D.toLTKStructure; exact DefFun.coord hF j

theorem tkFunV_of_coords {β : Type*} [Finite β] {F : (α → M) → (β → M)}
    (h : ∀ j, D.TKFun1 P fun u => F u j) : D.TKFunV P F := by
  let _ := D.toLTKStructure; exact defFun_of_coords h

theorem TKFunV.preimage {β : Type*} [Finite β] {F : (α → M) → (β → M)} (hF : D.TKFunV P F)
    {Y : Set (β → M)} (hY : D.TKDef P Y) : D.TKDef P (F ⁻¹' Y) := by
  let _ := D.toLTKStructure; exact DefFun.preimage hF hY

theorem TKFunV.image {F : (Fin N → M) → (Fin N → M)} (hF : D.TKFunV P F) {X : Set (Fin N → M)}
    (hX : D.TKDef P X) : D.TKDef P (F '' X) := by
  let _ := D.toLTKStructure; exact DefFun.image hF hX

theorem TKFunV.comp {β : Type*} [Finite β] {F : (α → M) → (β → M)} {G : (β → M) → (Fin N → M)}
    (hF : D.TKFunV P F) (hG : D.TKFunV P G) : D.TKFunV P (G ∘ F) := by
  let _ := D.toLTKStructure; exact DefFun.comp hF hG

theorem tkFunV_comp_map {β : Type*} [Finite β] (f : β → α) :
    D.TKFunV P fun u : α → M => u ∘ f :=
  tkFunV_of_coords fun b => tkFun1_var (f b)

theorem TKFun1.comp_vecV {F : (α → M) → (Fin N → M)} (hF : D.TKFunV P F)
    {f : (Fin N → M) → M} (hf : D.TKFun1 P f) : D.TKFun1 P fun u => f (F u) :=
  hf.comp_vec (g := fun j u => F u j) fun j => hF.coord j

theorem TKDef.preimage_fun {F : (α → M) → (Fin N → M)} (hF : D.TKFunV P F)
    {Y : Set (Fin N → M)} (hY : D.TKDef P Y) : D.TKDef P {u | F u ∈ Y} := hF.preimage hY

theorem tkDef_forall {β : Type*} [Finite β] {R : (α → M) → (β → M) → Prop}
    (h : D.TKDef P {v : α ⊕ β → M | R (v ∘ Sum.inl) (v ∘ Sum.inr)}) :
    D.TKDef P {u | ∀ w, R u w} := by
  let _ := D.toLTKStructure; exact definable_forall' h

theorem tkDef_exists {β : Type*} [Finite β] {R : (α → M) → (β → M) → Prop}
    (h : D.TKDef P {v : α ⊕ β → M | R (v ∘ Sum.inl) (v ∘ Sum.inr)}) :
    D.TKDef P {u | ∃ w, R u w} := by
  let _ := D.toLTKStructure; exact definable_exists' h

theorem TKDef.imp {X Y : Set (α → M)} (hX : D.TKDef P X) (hY : D.TKDef P Y) :
    D.TKDef P {v | v ∈ X → v ∈ Y} := by
  let _ := D.toLTKStructure; exact definable_imp hX hY

theorem tkDef_iInter {ι : Type*} [Finite ι] {X : ι → Set (α → M)} (h : ∀ i, D.TKDef P (X i)) :
    D.TKDef P (⋂ i, X i) := by
  let _ := D.toLTKStructure; exact Set.definable_iInter_of_finite h

/-- Equality of `lg`-data of two definable tuples. -/
theorem tkDef_lgv_eq {F G : (α → M) → (Fin N → M)} (hF : D.TKFunV P F) (hG : D.TKFunV P G) :
    D.TKDef P {u | D.lgv (F u) = D.lgv (G u)} := by
  refine (tkDef_iInter fun j => tkDef_eq (hF.coord j).lg (hG.coord j).lg).congr ?_
  ext u
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  exact ⟨fun h => funext h, fun h j => congrFun h j⟩

/-- `lgv` of a definable tuple is definable. -/
theorem TKFunV.lgv {F : (α → M) → (Fin N → M)} (hF : D.TKFunV P F) :
    D.TKFunV P fun u => D.lgv (F u) :=
  tkFunV_of_coords fun j => (hF.coord j).lg

/-- Frozen coordinates of a definable set over definable `lg`-data. -/
theorem tkDef_mem_frozen {X : Set (Fin N → M)} (hX : D.TKDef P X) (j : Fin N)
    {W : (α → M) → (Fin N → M)} (hW : D.TKFunV P W) :
    D.TKDef P {u | j ∈ D.frozen X (W u)} := by
  have hW' : D.TKFunV P fun v : α ⊕ Fin N → M => W (v ∘ Sum.inl) :=
    (tkFunV_comp_map Sum.inl).comp hW
  have hy : D.TKFunV P fun v : α ⊕ Fin N → M => v ∘ Sum.inr := tkFunV_comp_map Sum.inr
  have h1 : D.TKDef P {v : α ⊕ Fin N → M | v ∘ Sum.inr ∈ X} := hy.preimage hX
  have h2 : D.TKDef P {v : α ⊕ Fin N → M | D.lgv (v ∘ Sum.inr) = W (v ∘ Sum.inl)} := by
    refine (tkDef_iInter fun k => tkDef_eq (hy.coord k).lg (hW'.coord k)).congr ?_
    ext v
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h => funext h, fun h k => congrFun h k⟩
  have h3 : D.TKDef P {v : α ⊕ Fin N → M | v (Sum.inr j) = W (v ∘ Sum.inl) j} :=
    tkDef_eq (tkFun1_var _) (hW'.coord j)
  exact tkDef_forall (R := fun u y => y ∈ X → D.lgv y = W u → y j = W u j)
    (h1.imp (h2.imp h3))

/-- The relation "`z'` lies in the polydisc of the hull of `X` through `z`". -/
theorem tkDef_mem_hullPolydisc {X : Set (Fin N → M)} (hX : D.TKDef P X)
    {Z Z' : (α → M) → (Fin N → M)} (hZ : D.TKFunV P Z) (hZ' : D.TKFunV P Z') :
    D.TKDef P {u | Z' u ∈ D.hullPolydisc X (Z u)} := by
  have h1 := tkDef_lgv_eq hZ' hZ
  have h2 : D.TKDef P (⋂ j, {u | j ∈ D.frozen X (D.lgv (Z u)) → Z' u j = D.lgv (Z u) j}) :=
    tkDef_iInter fun j => (tkDef_mem_frozen hX j hZ.lgv).imp (tkDef_eq (hZ'.coord j)
      (hZ.lgv.coord j))
  refine (h1.inter h2).congr ?_
  ext u
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rfl

/-- The hull of a definable set is definable. -/
theorem tkDef_rvHull {X : Set (Fin N → M)} (hX : D.TKDef P X) : D.TKDef P (D.rvHull X) := by
  have hx : D.TKFunV P fun v : Fin N ⊕ Fin N → M => v ∘ Sum.inr := tkFunV_comp_map Sum.inr
  have hz : D.TKFunV P fun v : Fin N ⊕ Fin N → M => v ∘ Sum.inl := tkFunV_comp_map Sum.inl
  have h1 : D.TKDef P {v : Fin N ⊕ Fin N → M | v ∘ Sum.inr ∈ X} := hx.preimage hX
  have h2 := tkDef_mem_hullPolydisc hX hx hz
  refine (tkDef_exists (R := fun z x => x ∈ X ∧ z ∈ D.hullPolydisc X x) (h1.inter h2)).congr ?_
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, hzx, hfr⟩; exact ⟨x, hx, hzx, hfr⟩
  · rintro ⟨x, hx, hzx, hfr⟩; exact ⟨x, hx, hzx, hfr⟩

/-- `normz` is definable. -/
theorem tkFunV_normz (i s : Fin N) : D.TKFunV P (D.normz i s) := by
  refine tkFunV_of_coords fun j => ?_
  by_cases hjs : j = s
  · subst hjs
    refine (tkFun1_term (zeroT hT.terms)).congr fun u => ?_
    let _ := D.toLTKStructure
    rw [realize_zeroT D.interprets_terms]
    simp [normz]
  by_cases hji : j = i
  · subst hji
    refine (tkFun1_var j).lg.congr fun u => ?_
    simp [normz, Function.update_of_ne hjs]
  · refine (tkFun1_var j).congr fun u => ?_
    simp [normz, Function.update_of_ne hjs, Function.update_of_ne hji]

/-- The map of a component with definable locus and focus is definable. -/
theorem tkFunV_compFun {c : SComp M N} (hL : D.TKDef P c.locus) (hF : D.TKFun1 P c.focus) :
    D.TKFunV P (D.compFun c) := by
  refine tkFunV_of_coords fun j => ?_
  by_cases hjs : j = c.slot
  · subst hjs
    exact (tkFun1_var c.coord).lg.congr fun u => (compFun_slot c u).symm
  by_cases hjc : j = c.coord
  · subst hjc
    let _ := D.toLTKStructure
    have := DefFun1.ite (X := c.locus) hL ((tkFun1_var c.coord).sub hF) (tkFun1_var c.coord)
    refine TKFun1.congr this fun u => ?_
    simp only [compFun]
    rw [Function.update_of_ne hjs, Function.update_self]
  · exact (tkFun1_var j).congr fun u => (compFun_of_ne c u hjc hjs).symm

end TKVFModel

end PseudoExp.Section2
