module

public import PseudoExpSection3.Thm38GlueV

/-!
# Theorem 3.8: constant families

* `constF`, `unifChain_const`, `locDefChain_const`: a special bijection on the first block, glued
  over the second block without depending on it (lifting `T_1` to the polydisc).
* `image_glue_chain`: the image of a product under a glued family of chains is the product of the
  images.

The splitting of the coordinates (`dcOne`) and the padded polydisc as a product
(`padTo_rvPolydisc_eq_prodSet`) are in `Thm38Split`.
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

/-- A component, as a constant family. -/
@[expose] def constF {M : Type*} {K₁ K₂ : ℕ} (c : SComp M K₁) (h : c.slot ≠ c.coord) :
    FComp M K₁ K₂ :=
  ⟨c.coord, c.slot, h, fun _ => c.locus, fun _ => c.focus⟩

theorem map_inst_pmap_constF {M : Type*} {K₁ K₂ : ℕ} :
    ∀ (cs : List (SComp M K₁)) (h : ∀ c ∈ cs, c.slot ≠ c.coord) (y : Fin K₂ → M),
      (cs.pmap constF h).map (·.inst y) = cs
  | [], _, _ => rfl
  | c :: cs, h, y => by
    simp only [List.pmap_cons, List.map_cons]
    rw [map_inst_pmap_constF cs _ y]
    rfl

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M}

open Classical

variable {S : Set M} {K₁ K₂ K : ℕ}

theorem unif_const {Y : Set (Fin K₂ → M)} {X : Set (Fin K₁ → M)} {c : SComp M K₁}
    (hc : D.GeoComp X c) : D.Unif Y (fun _ => X) (fun _ => c.locus) := by
  intro y _ y' _ _
  refine ⟨fun x hx => ⟨x, hx, rfl⟩, fun _ => rfl, fun x x' hx hx' hl => ?_⟩
  have key : ∀ x x', x ∈ D.rvHull X → x' ∈ D.rvHull X → D.lgv x = D.lgv x' →
      x ∈ c.locus → x' ∈ c.locus := by
    intro x x' hx hx' hl hxL
    apply hc.locus_sat x hxL hx
    obtain ⟨x₀, hx₀, hl₀, -⟩ := hx
    have hmem : x' ∈ D.lgFiber (D.rvHull X) (D.lgv x₀) := ⟨hx', hl.symm.trans hl₀⟩
    rw [lgFiber_rvHull hx₀] at hmem
    rw [hullPolydisc_congr _ hl₀]
    exact hmem
  exact ⟨key x x' hx hx' hl, key x' x hx' hx hl.symm⟩

theorem unifChain_const {Y : Set (Fin K₂ → M)} :
    ∀ (cs : List (SComp M K₁)) (h : ∀ c ∈ cs, c.slot ≠ c.coord) (X : Set (Fin K₁ → M)),
      D.GeoValid X cs → D.UnifChain Y (fun _ => X) (cs.pmap constF h)
  | [], _, _, _ => trivial
  | c :: cs, h, X, ⟨hc, hcs⟩ => ⟨unif_const hc,
      unifChain_const cs (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) _ hcs⟩

/-- The local condition for a constant glued component. -/
theorem locDef_const (dc : Decomp K₁ K₂ K) {Y : Set (Fin K₂ → M)} (hY : D.IsRVPullback Y)
    {X : Set (Fin K₁ → M)} {c : SComp M K₁} (hc : D.IsComp S X c) (h : c.slot ≠ c.coord) :
    D.LocDef S (prodSet dc Y (fun _ => X)) ((constF c h).glue dc Y) := by
  have hU : D.Unif Y (fun _ => X) (constF (K₂ := K₂) c h).locus := unif_const hc.toGeoComp
  intro z hz hzH
  obtain ⟨z₀, hz₀, hl, hfr⟩ := hzH
  have hzp : z ∈ D.hullPolydisc (prodSet dc Y (fun _ => X)) z₀ := ⟨hl, hfr⟩
  have hcongr : D.hullPolydisc (prodSet dc Y (fun _ => X)) z =
      D.hullPolydisc (prodSet dc Y (fun _ => X)) z₀ := hullPolydisc_congr _ hl
  obtain ⟨h₂, h₁⟩ := (mem_hullPolydisc_prodSet dc hU hz₀ z).mp hzp
  have hl₁ : D.lgv (z ∘ dc.e₁) = D.lgv (z₀ ∘ dc.e₁) := h₁.1
  have hl₂ : D.lgv (z ∘ dc.e₂) = D.lgv (z₀ ∘ dc.e₂) := h₂.1
  have hz₁H : z ∘ dc.e₁ ∈ D.rvHull X := hullPolydisc_subset hz₀.2 h₁
  obtain ⟨μ₁, k1, k2, k3, kdef⟩ := hc.local_def (z ∘ dc.e₁) hz hz₁H
  -- the polydisc of the product through `z`
  have hmem : ∀ y, y ∈ D.hullPolydisc (prodSet dc Y (fun _ => X)) z ↔
      y ∘ dc.e₂ ∈ D.hullPolydisc Y (z ∘ dc.e₂) ∧ y ∘ dc.e₁ ∈ D.hullPolydisc X (z ∘ dc.e₁) := by
    intro y
    rw [hcongr, mem_hullPolydisc_prodSet dc hU hz₀ y, hullPolydisc_congr Y hl₂,
      hullPolydisc_congr X hl₁]
  refine ⟨fun y => μ₁ (y ∘ dc.e₁), fun y hy => ?_, fun y hy => ?_, fun y hy y' hy' hyy => ?_, ?_⟩
  · obtain ⟨hyH, hyP⟩ := hy
    have hyH' := (hmem y).mp hyH
    show μ₁ (y ∘ dc.e₁) = (if y ∘ dc.e₂ ∈ Y then c.focus (y ∘ dc.e₁) else 0)
    rw [if_pos hyP.1]
    exact k1 _ ⟨hyH'.2, hyP.2⟩
  · exact k2 _ ((hmem y).mp hy).2
  · exact k3 _ ((hmem y).mp hy).2 _ ((hmem y').mp hy').2
      (fun j hj => hyy (dc.e₁ j) (fun h' => hj (dc.inj₁ h')))
  · -- definability over `S ∪ KΔ` of the polydisc
    set P := S ∪ D.KΔof S (D.lgv z)
    have hmono : D.KΔof S (D.lgv (z ∘ dc.e₁)) ⊆ D.KΔof S (D.lgv z) :=
      KΔof_mono fun j => Or.inr ⟨dc.e₁ j, rfl⟩
    have hG := (kdef.mono (Set.union_subset_union_right S hmono)).preimage_comp (liftLast dc.e₁)
    have hPz : ∀ j, D.lgv (z ∘ dc.e₂) j ∈ P := fun j =>
      Or.inr (mem_KΔof (D.lgv_mem_KΔ z) (dc.e₂ j))
    have hHY := cDefOn_hullPolydisc (A := Y) hPz (Fin.castSucc ∘ dc.e₂)
    refine (hHY.inter hG).congr ?_
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    have hw : w ∘ liftLast dc.e₁ = Fin.snoc (Fin.init w ∘ dc.e₁) (w (Fin.last K)) := by
      conv_lhs => rw [← Fin.snoc_init_self w]
      exact snoc_comp_liftLast _ _ _
    rw [hw, Fin.init_snoc, Fin.snoc_last, hmem]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩

theorem locDefChain_const (dc : Decomp K₁ K₂ K) {Y : Set (Fin K₂ → M)} (hY : D.IsRVPullback Y) :
    ∀ (cs : List (SComp M K₁)) (h : ∀ c ∈ cs, c.slot ≠ c.coord) (X : Set (Fin K₁ → M)),
      D.Valid S X cs → D.LocDefChain S dc Y (fun _ => X) (cs.pmap constF h)
  | [], _, _, _ => trivial
  | c :: cs, h, X, ⟨hc, hcs⟩ => ⟨locDef_const dc hY hc _,
      locDefChain_const dc hY cs (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) _ hcs⟩

theorem image_glue_chain (dc : Decomp K₁ K₂ K) {Y : Set (Fin K₂ → M)} :
    ∀ (fcs : List (FComp M K₁ K₂)) (Xf : (Fin K₂ → M) → Set (Fin K₁ → M)),
      D.chainFun (fcs.map (·.glue dc Y)) '' prodSet dc Y Xf =
        prodSet dc Y (fun y => D.chainFun (fcs.map (·.inst y)) '' Xf y)
  | [], Xf => by simp only [List.map_nil, image_chainFun_nil]
  | fc :: fcs, Xf => by
    rw [List.map_cons, image_chainFun_cons, image_glue, image_glue_chain dc fcs]
    congr 1
    funext y
    rw [List.map_cons, image_chainFun_cons]

end TKVFModel

end PseudoExp.Section2
