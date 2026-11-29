module

public import PseudoExpSection3.Thm38Fiber

/-!
# Theorem 3.8: definable families of sets and components

In the inductive step of Theorem 3.8 the special bijections `R_a` on the fibers depend on a point
`a`. Compactness over `a` needs the conditions of Definition 3.2 on a family `a ↦ R_a` to be
definable conditions on `a`. A family of sets in `VF^β`, indexed by `u ∈ VF^α`, is a set
`Fam ⊆ VF^(α ⊕ β)`; its fiber at `u` is `fib Fam u`.

* `tkDef_fib_frozen`, `tkDef_fib_hullPolydisc`, `tkDef_fib_rvHull`: frozen coordinates, polydiscs
  of the hull, and the hull of a definable family are definable.
* `tkDef_fib_image`: the images of the fibers under a definable family of maps form a definable
  family.
* `FamComp`, `tkDef_famGeoComp`, `tkDef_famGeoValid`: families of components, and the geometric
  conditions of Definition 3.2 on a family of chains, are definable conditions on the parameter.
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

/-- The fiber of a family of sets. -/
@[expose] def fib {M : Type*} {α β : Type*} (Fam : Set (α ⊕ β → M)) (u : α → M) : Set (β → M) :=
  {z | Sum.elim u z ∈ Fam}

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M}

open Classical

variable {P : Set M} {α γ : Type*} [Finite α] [Finite γ] {K : ℕ}

theorem tkFunV_elim {β : Type*} [Finite β] {U : (γ → M) → (α → M)} (hU : D.TKFunV P U)
    {Z : (γ → M) → (β → M)} (hZ : D.TKFunV P Z) :
    D.TKFunV P fun v => (Sum.elim (U v) (Z v) : α ⊕ β → M) := by
  refine tkFunV_of_coords fun q => ?_
  rcases q with a | b
  · exact hU.coord a
  · exact hZ.coord b

/-- Membership in a fiber of a definable family. -/
theorem tkDef_mem_fib {Fam : Set (α ⊕ Fin K → M)} (hF : D.TKDef P Fam)
    {U : (γ → M) → (α → M)} (hU : D.TKFunV P U) {Z : (γ → M) → (Fin K → M)}
    (hZ : D.TKFunV P Z) : D.TKDef P {v | Z v ∈ fib Fam (U v)} :=
  (tkFunV_elim hU hZ).preimage hF

/-- Frozen coordinates of the fibers of a definable family. -/
theorem tkDef_fib_frozen {Fam : Set (α ⊕ Fin K → M)} (hF : D.TKDef P Fam) (j : Fin K)
    {U : (γ → M) → (α → M)} (hU : D.TKFunV P U) {W : (γ → M) → (Fin K → M)}
    (hW : D.TKFunV P W) : D.TKDef P {v | j ∈ D.frozen (fib Fam (U v)) (W v)} := by
  have hU' : D.TKFunV P fun x : γ ⊕ Fin K → M => U (x ∘ Sum.inl) :=
    tkFunV_of_coords fun a => (hU.coord a).comp_fun (tkFunV_comp_map Sum.inl)
  have hW' : D.TKFunV P fun x : γ ⊕ Fin K → M => W (x ∘ Sum.inl) :=
    tkFunV_of_coords fun a => (hW.coord a).comp_fun (tkFunV_comp_map Sum.inl)
  have hy : D.TKFunV P fun x : γ ⊕ Fin K → M => x ∘ Sum.inr := tkFunV_comp_map Sum.inr
  have h1 := tkDef_mem_fib hF hU' hy
  have h2 := tkDef_eqV hy.lgv hW'
  have h3 := tkDef_eq (hy.coord j) (hW'.coord j)
  refine (tkDef_forall (R := fun v y => y ∈ fib Fam (U v) → D.lgv y = W v → y j = W v j)
    (h1.imp (h2.imp h3))).congr rfl

/-- Polydiscs of the hulls of the fibers of a definable family. -/
theorem tkDef_fib_hullPolydisc {Fam : Set (α ⊕ Fin K → M)} (hF : D.TKDef P Fam)
    {U : (γ → M) → (α → M)} (hU : D.TKFunV P U) {Z Z' : (γ → M) → (Fin K → M)}
    (hZ : D.TKFunV P Z) (hZ' : D.TKFunV P Z') :
    D.TKDef P {v | Z' v ∈ D.hullPolydisc (fib Fam (U v)) (Z v)} := by
  have h1 := tkDef_lgv_eq hZ' hZ
  have h2 : D.TKDef P (⋂ j, {v | j ∈ D.frozen (fib Fam (U v)) (D.lgv (Z v)) →
      Z' v j = D.lgv (Z v) j}) :=
    tkDef_iInter fun j => (tkDef_fib_frozen hF j hU hZ.lgv).imp (tkDef_eq (hZ'.coord j)
      (hZ.lgv.coord j))
  refine (h1.inter h2).congr ?_
  ext v
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, SignedValuedData.hullPolydisc,
    SignedValuedData.rvPolydisc]

/-- The hulls of the fibers of a definable family. -/
theorem tkDef_fib_rvHull {Fam : Set (α ⊕ Fin K → M)} (hF : D.TKDef P Fam)
    {U : (γ → M) → (α → M)} (hU : D.TKFunV P U) {Z : (γ → M) → (Fin K → M)}
    (hZ : D.TKFunV P Z) : D.TKDef P {v | Z v ∈ D.rvHull (fib Fam (U v))} := by
  have hU' : D.TKFunV P fun x : γ ⊕ Fin K → M => U (x ∘ Sum.inl) :=
    tkFunV_of_coords fun a => (hU.coord a).comp_fun (tkFunV_comp_map Sum.inl)
  have hZ' : D.TKFunV P fun x : γ ⊕ Fin K → M => Z (x ∘ Sum.inl) :=
    tkFunV_of_coords fun a => (hZ.coord a).comp_fun (tkFunV_comp_map Sum.inl)
  have hy : D.TKFunV P fun x : γ ⊕ Fin K → M => x ∘ Sum.inr := tkFunV_comp_map Sum.inr
  refine (tkDef_exists (R := fun v y => y ∈ fib Fam (U v) ∧
    Z v ∈ D.hullPolydisc (fib Fam (U v)) y)
    ((tkDef_mem_fib hF hU' hy).inter (tkDef_fib_hullPolydisc hF hU' hy hZ'))).congr rfl

/-- The images of the fibers under a definable family of maps. -/
theorem tkDef_fib_image {K' : ℕ} {Fam : Set (α ⊕ Fin K → M)} (hF : D.TKDef P Fam)
    {G : (α ⊕ Fin K → M) → (Fin K' → M)} (hG : D.TKFunV P G) :
    D.TKDef P {v : α ⊕ Fin K' → M |
      v ∘ Sum.inr ∈ (fun x => G (Sum.elim (v ∘ Sum.inl) x)) '' fib Fam (v ∘ Sum.inl)} := by
  have hu : D.TKFunV P fun x : (α ⊕ Fin K') ⊕ Fin K → M => x ∘ Sum.inl ∘ Sum.inl :=
    tkFunV_comp_map _
  have hy : D.TKFunV P fun x : (α ⊕ Fin K') ⊕ Fin K → M => x ∘ Sum.inr := tkFunV_comp_map _
  have hz : D.TKFunV P fun x : (α ⊕ Fin K') ⊕ Fin K → M => x ∘ Sum.inl ∘ Sum.inr :=
    tkFunV_comp_map _
  have h1 := tkDef_mem_fib hF hu hy
  have h2 := tkDef_eqV ((tkFunV_elim hu hy).comp hG) hz
  refine (tkDef_exists (R := fun v y => y ∈ fib Fam (v ∘ Sum.inl) ∧
    G (Sum.elim (v ∘ Sum.inl) y) = v ∘ Sum.inr) (h1.inter h2)).congr ?_
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_image]

/-! ### Families of components -/

/-- A family of components on `VF^K`, indexed by `u ∈ VF^α`: fixed coordinate and slot, a family
of loci and a family of foci. -/
structure FamComp (M : Type u) (α : Type*) (K : ℕ) where
  coord : Fin K
  slot : Fin K
  loc : Set (α ⊕ Fin K → M)
  foc : (α ⊕ Fin K → M) → M

/-- The member of a family of components at `u`. -/
@[expose] def FamComp.at' {α : Type*} (c : FamComp M α K) (u : α → M) : SComp M K :=
  ⟨c.coord, c.slot, fib c.loc u, fun z => c.foc (Sum.elim u z)⟩

/-- The geometric conditions of Definition 3.2 for a family, at the parameter `u`, are a definable
condition on `u`. -/
theorem tkDef_famGeoComp {Fam : Set (α ⊕ Fin K → M)} (hF : D.TKDef P Fam)
    (c : FamComp M α K) (hL : D.TKDef P c.loc) (hf : D.TKFun1 P c.foc) :
    D.TKDef P {u : α → M | D.GeoComp (fib Fam u) (c.at' u)} := by
  have hu1 : D.TKFunV P fun x : α ⊕ Fin K → M => x ∘ Sum.inl := tkFunV_comp_map _
  have hz1 : D.TKFunV P fun x : α ⊕ Fin K → M => x ∘ Sum.inr := tkFunV_comp_map _
  -- `slot ≠ coord`
  have h0 : D.TKDef P {u : α → M | c.slot ≠ c.coord} := by
    by_cases h : c.slot ≠ c.coord
    · simp only [h, ne_eq, not_false_eq_true, Set.ofPred_true]; exact tkDef_univ
    · simp only [h, Set.ofPred_false]; exact tkDef_empty
  -- the slot is zero
  have h1 : D.TKDef P {u : α → M | ∀ z, z ∈ fib Fam u → z c.slot = 0} :=
    tkDef_forall (R := fun u z => z ∈ fib Fam u → z c.slot = 0)
      ((tkDef_mem_fib hF hu1 hz1).imp (tkDef_eq (tkFun1_var _) tkFun1_zero'))
  -- the hull, the locus
  have hHz := tkDef_fib_rvHull hF hu1 hz1
  have hLz : D.TKDef P {x : α ⊕ Fin K → M | x ∘ Sum.inr ∈ fib c.loc (x ∘ Sum.inl)} :=
    tkDef_mem_fib hL hu1 hz1
  -- locus saturation
  have h2 : D.TKDef P {u : α → M | ∀ z, z ∈ fib c.loc u → z ∈ D.rvHull (fib Fam u) →
      ∀ z', z' ∈ D.hullPolydisc (fib Fam u) z → z' ∈ fib c.loc u} := by
    refine tkDef_forall (R := fun u z => z ∈ fib c.loc u → z ∈ D.rvHull (fib Fam u) →
      ∀ z', z' ∈ D.hullPolydisc (fib Fam u) z → z' ∈ fib c.loc u) (hLz.imp (hHz.imp ?_))
    have hu2 : D.TKFunV P fun x : (α ⊕ Fin K) ⊕ Fin K → M => x ∘ Sum.inl ∘ Sum.inl :=
      tkFunV_comp_map _
    have hz2 : D.TKFunV P fun x : (α ⊕ Fin K) ⊕ Fin K → M => x ∘ Sum.inl ∘ Sum.inr :=
      tkFunV_comp_map _
    have hz2' : D.TKFunV P fun x : (α ⊕ Fin K) ⊕ Fin K → M => x ∘ Sum.inr := tkFunV_comp_map _
    exact tkDef_forall (R := fun x z' => z' ∈ D.hullPolydisc (fib Fam (x ∘ Sum.inl)) (x ∘ Sum.inr) →
      z' ∈ fib c.loc (x ∘ Sum.inl))
      ((tkDef_fib_hullPolydisc hF hu2 hz2 hz2').imp (tkDef_mem_fib hL hu2 hz2'))
  -- the targeted coordinate is not frozen
  have h3 : D.TKDef P {u : α → M | ∀ z, z ∈ fib c.loc u → z ∈ D.rvHull (fib Fam u) →
      c.coord ∉ D.frozen (fib Fam u) (D.lgv z)} :=
    tkDef_forall (R := fun u z => z ∈ fib c.loc u → z ∈ D.rvHull (fib Fam u) →
      c.coord ∉ D.frozen (fib Fam u) (D.lgv z))
      (hLz.imp (hHz.imp (tkDef_fib_frozen hF c.coord hu1 hz1.lgv).compl))
  -- the focus depends on the other coordinates and on `lg` of the targeted one
  have h4 : D.TKDef P {u : α → M | ∀ z z' : Fin K → M,
      (∀ j, j ≠ c.coord → j ≠ c.slot → z j = z' j) → D.lg (z c.coord) = D.lg (z' c.coord) →
      c.foc (Sum.elim u z) = c.foc (Sum.elim u z')} := by
    have hu2 : D.TKFunV P fun x : α ⊕ (Fin K ⊕ Fin K) → M => x ∘ Sum.inl := tkFunV_comp_map _
    have hz : D.TKFunV P fun x : α ⊕ (Fin K ⊕ Fin K) → M => x ∘ Sum.inr ∘ Sum.inl :=
      tkFunV_comp_map _
    have hz' : D.TKFunV P fun x : α ⊕ (Fin K ⊕ Fin K) → M => x ∘ Sum.inr ∘ Sum.inr :=
      tkFunV_comp_map _
    have hag : D.TKDef P (⋂ j : {j : Fin K // j ≠ c.coord ∧ j ≠ c.slot},
        {x : α ⊕ (Fin K ⊕ Fin K) → M | (x ∘ Sum.inr ∘ Sum.inl) j.1 = (x ∘ Sum.inr ∘ Sum.inr) j.1}) :=
      tkDef_iInter fun j => tkDef_eq (hz.coord _) (hz'.coord _)
    have hlg := tkDef_eq (hz.coord c.coord).lg (hz'.coord c.coord).lg
    have hfe := tkDef_eq (hf.comp_fun (tkFunV_elim hu2 hz)) (hf.comp_fun (tkFunV_elim hu2 hz'))
    refine (tkDef_forall (R := fun u (w : Fin K ⊕ Fin K → M) =>
      (∀ j : {j : Fin K // j ≠ c.coord ∧ j ≠ c.slot}, (w ∘ Sum.inl) j.1 = (w ∘ Sum.inr) j.1) →
      D.lg ((w ∘ Sum.inl) c.coord) = D.lg ((w ∘ Sum.inr) c.coord) →
      c.foc (Sum.elim u (w ∘ Sum.inl)) = c.foc (Sum.elim u (w ∘ Sum.inr)))
      ((hag.congr (by ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq]; try rfl)).imp
        (hlg.imp hfe))).congr ?_
    ext u
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h z z' hzz' hl
      exact h (Sum.elim z z') (fun j => hzz' j.1 j.2.1 j.2.2) hl
    · intro h w hw hl
      exact h (w ∘ Sum.inl) (w ∘ Sum.inr) (fun j hj hs => hw ⟨j, hj, hs⟩) hl
  -- the focus lies in the right `rv`-fiber
  have h5 : D.TKDef P {u : α → M | ∀ z, z ∈ fib c.loc u → z ∈ D.rvHull (fib Fam u) →
      D.lg (c.foc (Sum.elim u z)) = D.lg (z c.coord)} :=
    tkDef_forall (R := fun u z => z ∈ fib c.loc u → z ∈ D.rvHull (fib Fam u) →
      D.lg (c.foc (Sum.elim u z)) = D.lg (z c.coord))
      (hLz.imp (hHz.imp (tkDef_eq (hf.comp_fun (tkFunV_elim hu1 hz1)).lg (hz1.coord _).lg)))
  refine (h0.inter (h1.inter (h2.inter (h3.inter (h4.inter h5))))).congr ?_
  ext u
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a0, a1, a2, a3, a4, a5⟩
    exact ⟨a0, a1, fun z hz hzH => a2 z hz hzH, fun z hz hzH => a3 z hz hzH, a4, a5⟩
  · rintro ⟨a0, a1, a2, a3, a4, a5⟩
    exact ⟨a0, a1, fun z hz hzH z' hz' => a2 z hz hzH hz', a3, a4, a5⟩

/-- The image family under a family of components. -/
theorem tkDef_famImage {Fam : Set (α ⊕ Fin K → M)} (hF : D.TKDef P Fam)
    (c : FamComp M α K) (hL : D.TKDef P c.loc) (hf : D.TKFun1 P c.foc) :
    D.TKDef P {v : α ⊕ Fin K → M |
      v ∘ Sum.inr ∈ D.compFun (c.at' (v ∘ Sum.inl)) '' fib Fam (v ∘ Sum.inl)} := by
  have hc : D.TKFunV P fun x : α ⊕ Fin K → M => D.compFun (c.at' (x ∘ Sum.inl)) (x ∘ Sum.inr) := by
    have hu1 : D.TKFunV P fun x : α ⊕ Fin K → M => x ∘ Sum.inl := tkFunV_comp_map _
    have hz1 : D.TKFunV P fun x : α ⊕ Fin K → M => x ∘ Sum.inr := tkFunV_comp_map _
    have hLx : D.TKDef P {x : α ⊕ Fin K → M | x ∘ Sum.inr ∈ fib c.loc (x ∘ Sum.inl)} :=
      tkDef_mem_fib hL hu1 hz1
    refine tkFunV_of_coords fun q => ?_
    simp only [compFun, FamComp.at']
    by_cases hqs : q = c.slot
    · subst hqs
      exact ((hz1.coord c.coord).lg).congr fun x => by simp
    · by_cases hqc : q = c.coord
      · subst hqc
        have hite : D.TKFun1 P fun x : α ⊕ Fin K → M =>
            if x ∘ Sum.inr ∈ fib c.loc (x ∘ Sum.inl) then
              (x ∘ Sum.inr) c.coord - c.foc (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr))
            else (x ∘ Sum.inr) c.coord := by
          let _ := D.toLTKStructure
          exact DefFun1.ite hLx ((hz1.coord _).sub (hf.comp_fun (tkFunV_elim hu1 hz1)))
            (hz1.coord _)
        refine hite.congr fun x => ?_
        rw [Function.update_of_ne hqs, Function.update_self]
        rfl
      · exact (hz1.coord q).congr fun x => by
          rw [Function.update_of_ne hqs, Function.update_of_ne hqc]
  have := tkDef_fib_image hF hc
  refine this.congr ?_
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨x, hx, he⟩
    refine ⟨x, hx, ?_⟩
    rw [← he]
    congr 1
  · rintro ⟨x, hx, he⟩
    refine ⟨x, hx, ?_⟩
    rw [← he]
    congr 1

end TKVFModel

end PseudoExp.Section2
