module

public import PseudoExpSection3.Thm38T1

/-!
# Theorem 3.8: gluing over a product, with the definability conditions

`glue_valid`: a glued family of chains (`Thm38Glue`) is a special bijection valid over `S` as soon
as the families of loci and foci are definable over `S` and the local condition of Definition 3.2
holds stage by stage for the glued components (`LocDefChain`).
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

variable {D : TKVFModel hT hexp M}

open Classical

variable {S : Set M} {K₁ K₂ K : ℕ}

variable (D) in
/-- The local condition of Definition 3.2 for a component on a set. -/
@[expose] def LocDef (S : Set M) {K : ℕ} (X : Set (Fin K → M)) (c : SComp M K) : Prop :=
  ∀ z ∈ c.locus, z ∈ D.rvHull X → ∃ μ : (Fin K → M) → M,
    (∀ y ∈ D.hullPolydisc X z ∩ X, μ y = c.focus y) ∧
    (∀ y ∈ D.hullPolydisc X z, D.lg (μ y) = D.lg (y c.coord)) ∧
    (∀ y ∈ D.hullPolydisc X z, ∀ y' ∈ D.hullPolydisc X z,
      (∀ j, j ≠ c.coord → y j = y' j) → μ y = μ y') ∧
    D.CDefOn (S ∪ D.KΔof S (D.lgv z))
      {w : Fin (K + 1) → M | Fin.init w ∈ D.hullPolydisc X z ∧ w (Fin.last K) = μ (Fin.init w)}

variable (D) in
/-- The local condition, stage by stage, for a glued family. -/
@[expose] def LocDefChain (S : Set M) (dc : Decomp K₁ K₂ K) (Y : Set (Fin K₂ → M)) :
    ((Fin K₂ → M) → Set (Fin K₁ → M)) → List (FComp M K₁ K₂) → Prop
  | _, [] => True
  | Xf, fc :: fcs => D.LocDef S (prodSet dc Y Xf) (fc.glue dc Y) ∧
      LocDefChain S dc Y (fun y => D.compFun (fc.inst y) '' Xf y) fcs

theorem tkDef_graph {K : ℕ} {P : Set M} {f : (Fin K → M) → M} (hf : D.TKFun1 P f) :
    D.TKDef P {w : Fin (K + 1) → M | w (Fin.last K) = f (Fin.init w)} :=
  tkDef_eq (tkFun1_var _) (hf.comp_vecV (tkFunV_comp_map Fin.castSucc))

/-- **A glued family of chains is a special bijection valid over `S`.** -/
theorem glue_valid (dc : Decomp K₁ K₂ K) {Y : Set (Fin K₂ → M)} (hY : D.IsRVPullback Y)
    (hYdef : D.TKDef S Y) :
    ∀ (fcs : List (FComp M K₁ K₂)) (Xf : (Fin K₂ → M) → Set (Fin K₁ → M)),
      (∀ y ∈ Y, D.GeoValid (Xf y) (fcs.map (·.inst y))) → D.UnifChain Y Xf fcs →
      (∀ fc ∈ fcs, D.TKDef S {v : Fin K₁ ⊕ Fin K₂ → M | v ∘ Sum.inl ∈ fc.locus (v ∘ Sum.inr)} ∧
        D.TKFun1 S fun v : Fin K₁ ⊕ Fin K₂ → M => fc.focus (v ∘ Sum.inr) (v ∘ Sum.inl)) →
      D.LocDefChain S dc Y Xf fcs →
      D.Valid S (prodSet dc Y Xf) (fcs.map (·.glue dc Y))
  | [], _, _, _, _, _ => trivial
  | fc :: fcs, Xf, hfib, ⟨hU, hUs⟩, hdef, ⟨hloc, hlocs⟩ => by
    have hgeo := geoComp_glue dc hY (fun y hy => (hfib y hy).1) hU
    have hrest := glue_valid dc hY hYdef fcs (fun y => D.compFun (fc.inst y) '' Xf y)
      (fun y hy => (hfib y hy).2) hUs (fun fc' h => hdef fc' (List.mem_cons_of_mem _ h)) hlocs
    have hmap : D.TKFunV S fun z : Fin K → M =>
        (Sum.elim (z ∘ dc.e₁) (z ∘ dc.e₂) : Fin K₁ ⊕ Fin K₂ → M) :=
      tkFunV_elim (tkFunV_comp_map _) (tkFunV_comp_map _)
    have hfoc : D.TKFun1 S (fc.glue dc Y).focus := by
      have h1 : D.TKFun1 S fun z : Fin K → M => if z ∈ (fun u => u ∘ dc.e₂) ⁻¹' Y then
          fc.focus (Sum.elim (z ∘ dc.e₁) (z ∘ dc.e₂) ∘ Sum.inr)
            (Sum.elim (z ∘ dc.e₁) (z ∘ dc.e₂) ∘ Sum.inl) else 0 := by
        let _ := D.toLTKStructure
        exact DefFun1.ite ((tkFunV_comp_map dc.e₂).preimage hYdef)
          ((hdef fc (List.mem_cons_self ..)).2.comp_fun hmap) (tkFun1_zero' (D := D))
      refine TKFun1.congr h1 fun z => ?_
      simp only [FComp.glue, Set.mem_preimage]
      rfl
    refine ⟨⟨hgeo, ?_, tkDef_graph hfoc, hloc⟩, ?_⟩
    · exact (hmap.preimage (hdef fc (List.mem_cons_self ..)).1).congr rfl
    · rw [image_glue]
      exact hrest

end TKVFModel

end PseudoExp.Section2
