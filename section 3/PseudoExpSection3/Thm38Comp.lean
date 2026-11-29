module

public import PseudoExpSection3.Thm38Sch

/-!
# Theorem 3.8: schemes over the parameter `a`, and compactness

The inductive step of Theorem 3.8 gives, for each point `a` of the `rv`-disc `𝔡` of the first
coordinate, a special bijection `R_a` on the fiber `𝔭'`, over the base `𝕊⟨a⟩`. A *scheme* (`Sch`)
describes such special bijections uniformly: families of loci and foci definable over `S` (in the
parameter `a`) and, per component, finitely many local options. `Sch.W` says that the instance of a
scheme at `a` is a special bijection on the fiber in the geometric sense, that its foci are locally
described by the options, and that it makes `τ(a, -, c)` `rv`-contractible for all `c`. This is a
definable condition on `a` (`Sch.tkDef_W`).

* `Sch.exists_of_valid`: every `R_a` is the instance at `a` of a scheme that works at `a`.
* `exists_finite_schs`: by compactness, finitely many schemes cover `𝔡`.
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

variable {S : Set M}

theorem KΔrel_subset_tkClosure (A : Set M) : KΔrel D A ⊆ tkClosure D A := by
  have hcl := tkClosed_tkClosure (DN := D) A
  have hK : dclK D A ⊆ tkClosure D A := by
    refine dclK_le ?_ hcl.toExpClosed
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact hcl.vv x (subset_tkClosure A hx)
    · exact hcl.ac x (subset_tkClosure A hx)
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact LClosed.mul_mem D.interprets_terms hcl.closed (hK hx) (hcl.π y (hK hy))

theorem tkClosure_mono' {A B : Set M} (h : A ⊆ B) : tkClosure D A ⊆ tkClosure D B :=
  tkClosure_le (h.trans (subset_tkClosure (DN := D) B)) (tkClosed_tkClosure (DN := D) B)

/-- The fiber of a family definable over `S` is definable over `S ∪ {a}`. -/
theorem tkDef_fib {β : Type*} [Finite β] {Fam : Set (Fin 1 ⊕ β → M)} (hF : D.TKDef S Fam)
    (a : M) : D.TKDef (S ∪ {a}) (fib Fam (fun _ => a)) := by
  have hmap : D.TKFunV (S ∪ {a}) fun z : β → M => (Sum.elim (fun _ : Fin 1 => a) z : Fin 1 ⊕ β → M) :=
    tkFunV_elim (tkFunV_of_coords fun _ => tkFun1_const (D := D) (p := a) (Set.mem_union_right S (Set.mem_singleton a)))
      (tkFunV_comp_map id)
  exact hmap.preimage (hF.mono Set.subset_union_left)

/-! ### Options from the local condition of Definition 3.2 -/

/-- A set definable in `(VF, 𝒪)` over `𝕊⟨a⟩ ∪ KΔ(d)` is the set of an option at `a` and `d`. -/
theorem exists_opt_of_cDefOn {a : M} {K : ℕ} {d : Fin K → M}
    {G : Set (Fin (K + 1) → M)}
    (hG : D.CDefOn (tkClosure D (S ∪ {a}) ∪ D.KΔof (tkClosure D (S ∪ {a})) d) G) :
    ∃ o : Opt (L := L) S K, o.set D a d = G := by
  let _ := D.toLTKStructure
  obtain ⟨r, π, hπ, χ, rfl⟩ := cdefOn_iff_exists_params.mp hG
  set C : Set M := S ∪ ({a} ∪ Set.range d)
  have hSa : tkClosure D (S ∪ {a}) ⊆ tkClosure D C :=
    tkClosure_mono' (Set.union_subset_union_right S Set.subset_union_left)
  have hmem : ∀ t, π t ∈ tkClosure D C := by
    intro t
    rcases hπ t with h | h
    · exact hSa h
    · refine tkClosure_le ?_ (tkClosed_tkClosure C) (KΔrel_subset_tkClosure _ h)
      refine Set.union_subset (hSa.trans fun x hx => hx) ?_
      rintro _ ⟨j, rfl⟩
      exact subset_tkClosure C (Or.inr (Or.inr ⟨j, rfl⟩))
  have ht : ∀ t, ∃ e : (LTK L).Term C, e.realize Subtype.val = π t := fun t =>
    Substructure.mem_closure_iff_exists_term.mp (tkClosure_subset_closure (D := D) C (hmem t))
  choose e he using ht
  -- naming the generators
  let g : C → S ⊕ (Fin 1 ⊕ Fin K) := fun x =>
    if h : x.1 ∈ S then Sum.inl ⟨x.1, h⟩ else if x.1 = a then Sum.inr (Sum.inl 0)
    else if h' : ∃ j, d j = x.1 then Sum.inr (Sum.inr h'.choose) else Sum.inr (Sum.inl 0)
  have hg : ∀ x : C, Sum.elim Subtype.val (Sum.elim (fun _ : Fin 1 => a) d) (g x) = x.1 := by
    intro x
    simp only [g]
    split_ifs with h1 h2 h3
    · rfl
    · exact h2.symm
    · exact h3.choose_spec
    · exfalso
      rcases x.2 with hx | hx | ⟨j, hj⟩
      · exact h1 hx
      · exact h2 hx
      · exact h3 ⟨j, hj⟩
  refine ⟨⟨r, χ, fun t => (e t).relabel g⟩, ?_⟩
  have hpar : Opt.par D ⟨r, χ, fun t => (e t).relabel g⟩ a d = π := by
    funext t
    simp only [Opt.par, Term.realize_relabel]
    rw [← he t]
    congr 1
    funext x
    exact hg x
  ext w
  simp only [Opt.set, Set.mem_ofPred_eq]
  rw [hpar]

/-- An option whose set is the graph of a function as in the local condition works. -/
theorem optWorks_of_localDef {K : ℕ} {a : M} {X : Set (Fin K → M)} {c : SComp M K}
    {z : Fin K → M} {μ : (Fin K → M) → M}
    (h1 : ∀ y ∈ D.hullPolydisc X z ∩ X, μ y = c.focus y)
    (h2 : ∀ y ∈ D.hullPolydisc X z, D.lg (μ y) = D.lg (y c.coord))
    (h3 : ∀ y ∈ D.hullPolydisc X z, ∀ y' ∈ D.hullPolydisc X z,
      (∀ j, j ≠ c.coord → y j = y' j) → μ y = μ y')
    {o : Opt (L := L) S K}
    (ho : o.set D a (D.lgv z) =
      {w : Fin (K + 1) → M | Fin.init w ∈ D.hullPolydisc X z ∧ w (Fin.last K) = μ (Fin.init w)}) :
    D.OptWorks o a X c z := by
  have hm : ∀ y v, Fin.snoc y v ∈ o.set D a (D.lgv z) ↔ y ∈ D.hullPolydisc X z ∧ v = μ y := by
    intro y v
    rw [ho]
    simp only [Set.mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
  refine ⟨fun y hy => ⟨μ y, (hm y _).mpr ⟨hy, rfl⟩⟩, fun y _ v v' hv hv' => ?_,
    fun y hy hyX v hv => ?_, fun y hy v hv => ?_, fun y hy y' hy' hyy v v' hv hv' => ?_⟩
  · rw [((hm y v).mp hv).2, ((hm y v').mp hv').2]
  · rw [((hm y v).mp hv).2]; exact h1 y ⟨hy, hyX⟩
  · rw [((hm y v).mp hv).2]; exact h2 y hy
  · rw [((hm y v).mp hv).2, ((hm y' v').mp hv').2]; exact h3 y hy y' hy' hyy

/-! ### Schemes -/

variable (D) in
/-- A scheme: a uniform description, in the parameter `a`, of special bijections of length `ℓ` in
append form on `VF^N`. -/
structure Sch (S : Set M) (N ℓ : ℕ) : Type u where
  comps : Fin ℓ → FamComp M (Fin 1) (N + ℓ)
  slot_eq : ∀ k, (comps k).slot = Fin.natAdd N k
  hne : ∀ k, (comps k).coord ≠ Fin.natAdd N k
  loc_def : ∀ k, D.TKDef S (comps k).loc
  foc_def : ∀ k, D.TKFun1 S (comps k).foc
  opts : Fin ℓ → List (Opt (L := L) S (N + ℓ))

namespace Sch

variable {N ℓ m : ℕ} (ρ : D.Sch S N ℓ)

/-- The list of families. -/
@[expose] def list : List (FamComp M (Fin 1) (N + ℓ)) := List.ofFn ρ.comps

/-- The instance at the parameter `u`. -/
@[expose] def inst (u : Fin 1 → M) : List (SComp M (N + ℓ)) := ρ.list.map (·.at' u)

theorem mem_list {c : FamComp M (Fin 1) (N + ℓ)} (hc : c ∈ ρ.list) :
    D.TKDef S c.loc ∧ D.TKFun1 S c.foc := by
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hc
  exact ⟨ρ.loc_def k, ρ.foc_def k⟩

/-- The constant family `padTo ℓ P'`. -/
@[expose] def fam0 (P' : Set (Fin N → M)) (ℓ : ℕ) : Set (Fin 1 ⊕ Fin (N + ℓ) → M) :=
  {v | v ∘ Sum.inr ∈ padTo ℓ P'}

theorem fib_fam0 (P' : Set (Fin N → M)) (u : Fin 1 → M) : fib (fam0 P' ℓ) u = padTo ℓ P' := rfl

/-- The family of images after the first `k` components. -/
@[expose] def img (P' : Set (Fin N → M)) (k : ℕ) : Set (Fin 1 ⊕ Fin (N + ℓ) → M) :=
  D.famImg (fam0 P' ℓ) (ρ.list.take k)

theorem fib_img (P' : Set (Fin N → M)) (k : ℕ) (u : Fin 1 → M) :
    fib (ρ.img P' k) u = D.chainFun ((ρ.inst u).take k) '' padTo ℓ P' := by
  rw [img, fib_famImg, fib_fam0, inst, List.map_take]

/-- The options cover the loci. -/
@[expose] def Cover (P' : Set (Fin N → M)) (u : Fin 1 → M) : Prop :=
  ∀ k : Fin ℓ, ∀ z, z ∈ fib (ρ.comps k).loc u → z ∈ D.rvHull (fib (ρ.img P' k) u) →
    ∃ o ∈ ρ.opts k, D.OptWorks o (u 0) (fib (ρ.img P' k) u) ((ρ.comps k).at' u) z

/-- The instance makes `τ(a, -, c)` `rv`-contractible for every `c`. -/
@[expose] def Contr (P' : Set (Fin N → M)) (τ' : M → (Fin N → M) → (Fin m → M) → M)
    (u : Fin 1 → M) : Prop :=
  ∀ c : Fin m → M, (∀ j, c j ∈ D.KΔ) → ∀ y ∈ P', ∀ y' ∈ P',
    D.lgv (D.chainFun (ρ.inst u) (padPt ℓ y)) = D.lgv (D.chainFun (ρ.inst u) (padPt ℓ y')) →
    D.lg (τ' (u 0) y c) = D.lg (τ' (u 0) y' c)

/-- **The scheme works at `u`.** -/
@[expose] def W (P' : Set (Fin N → M)) (τ' : M → (Fin N → M) → (Fin m → M) → M) (w0 : M)
    (u : Fin 1 → M) : Prop :=
  D.lg (u 0) = w0 ∧ D.famGeoValid (fam0 P' ℓ) ρ.list u ∧ ρ.Cover P' u ∧ ρ.Contr P' τ' u

theorem tkDef_fam0 {P' : Set (Fin N → M)} (hP' : D.TKDef S P') :
    D.TKDef S (fam0 P' ℓ) :=
  (tkFunV_comp_map Sum.inr).preimage (tkDef_padTo hP' ℓ)

theorem tkDef_img {P' : Set (Fin N → M)} (hP' : D.TKDef S P') (k : ℕ) :
    D.TKDef S (ρ.img P' k) :=
  tkDef_famImg _ _ (tkDef_fam0 hP') fun c hc => ρ.mem_list (List.mem_of_mem_take hc)

/-- **What a scheme achieves is a definable condition on the parameter.** -/
theorem tkDef_W {P' : Set (Fin N → M)} (hP' : D.TKDef S P')
    {τ' : M → (Fin N → M) → (Fin m → M) → M}
    (hτ' : D.TKFun1 S fun v : (Fin 1 ⊕ Fin N) ⊕ Fin m → M =>
      τ' (v (Sum.inl (Sum.inl 0))) (v ∘ Sum.inl ∘ Sum.inr) (v ∘ Sum.inr))
    {w0 : M} (hdisc : D.TKDef S {v : Fin 1 → M | D.lg (v 0) = w0}) :
    D.TKDef S {u | ρ.W P' τ' w0 u} := by
  have h1 := tkDef_famGeoValid (fam0 P' ℓ) ρ.list (tkDef_fam0 hP') fun c hc => ρ.mem_list hc
  -- the options
  have h2 : D.TKDef S {u : Fin 1 → M | ρ.Cover P' u} := by
    have hk : ∀ k : Fin ℓ, D.TKDef S {u : Fin 1 → M | ∀ z, z ∈ fib (ρ.comps k).loc u →
        z ∈ D.rvHull (fib (ρ.img P' k) u) →
        ∃ o ∈ ρ.opts k, D.OptWorks o (u 0) (fib (ρ.img P' k) u) ((ρ.comps k).at' u) z} := by
      intro k
      have hu1 : D.TKFunV S fun x : Fin 1 ⊕ Fin (N + ℓ) → M => x ∘ Sum.inl := tkFunV_comp_map _
      have hz1 : D.TKFunV S fun x : Fin 1 ⊕ Fin (N + ℓ) → M => x ∘ Sum.inr := tkFunV_comp_map _
      have hL := tkDef_mem_fib (ρ.loc_def k) hu1 hz1
      have hH := tkDef_fib_rvHull (ρ.tkDef_img hP' k) hu1 hz1
      have hO : D.TKDef S {x : Fin 1 ⊕ Fin (N + ℓ) → M | ∃ o ∈ ρ.opts k, D.OptWorks o
          (x (Sum.inl 0)) (fib (ρ.img P' k) (x ∘ Sum.inl)) ((ρ.comps k).at' (x ∘ Sum.inl))
          (x ∘ Sum.inr)} := by
        refine (tkDef_iUnion_fin fun j : Fin (ρ.opts k).length => tkDef_optWorks ((ρ.opts k).get j)
          (ρ.tkDef_img hP' k) (ρ.comps k) (ρ.loc_def k) (ρ.foc_def k)).congr ?_
        ext x
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨j, hj⟩; exact ⟨_, List.get_mem _ _, hj⟩
        · rintro ⟨o, ho, hw⟩
          obtain ⟨j, rfl⟩ := List.get_of_mem ho
          exact ⟨j, hw⟩
      exact tkDef_forall (R := fun u z => z ∈ fib (ρ.comps k).loc u →
        z ∈ D.rvHull (fib (ρ.img P' k) u) →
        ∃ o ∈ ρ.opts k, D.OptWorks o (u 0) (fib (ρ.img P' k) u) ((ρ.comps k).at' u) z)
        (hL.imp (hH.imp hO))
    exact (tkDef_iInter hk).congr (by ext u; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Cover])
  -- the contraction
  have h3 : D.TKDef S {u : Fin 1 → M | ρ.Contr P' τ' u} := by
    have hu : D.TKFunV S fun x : Fin 1 ⊕ (Fin m ⊕ (Fin N ⊕ Fin N)) → M => x ∘ Sum.inl :=
      tkFunV_comp_map _
    have hc : D.TKFunV S fun x : Fin 1 ⊕ (Fin m ⊕ (Fin N ⊕ Fin N)) → M =>
        x ∘ Sum.inr ∘ Sum.inl := tkFunV_comp_map _
    have hy : D.TKFunV S fun x : Fin 1 ⊕ (Fin m ⊕ (Fin N ⊕ Fin N)) → M =>
        x ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl := tkFunV_comp_map _
    have hy' : D.TKFunV S fun x : Fin 1 ⊕ (Fin m ⊕ (Fin N ⊕ Fin N)) → M =>
        x ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr := tkFunV_comp_map _
    have hch := tkFunV_famChainFun ρ.list fun c hc => ρ.mem_list hc
    have hchy : D.TKFunV S fun x : Fin 1 ⊕ (Fin m ⊕ (Fin N ⊕ Fin N)) → M =>
        D.chainFun (ρ.inst (x ∘ Sum.inl)) (padPt ℓ (x ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl)) :=
      (tkFunV_elim hu (hy.comp (tkFunV_padPt ℓ))).comp hch
    have hchy' : D.TKFunV S fun x : Fin 1 ⊕ (Fin m ⊕ (Fin N ⊕ Fin N)) → M =>
        D.chainFun (ρ.inst (x ∘ Sum.inl)) (padPt ℓ (x ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr)) :=
      (tkFunV_elim hu (hy'.comp (tkFunV_padPt ℓ))).comp hch
    have hτy : D.TKFun1 S fun x : Fin 1 ⊕ (Fin m ⊕ (Fin N ⊕ Fin N)) → M =>
        τ' (x (Sum.inl 0)) (x ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl) :=
      hτ'.comp_fun (tkFunV_elim (tkFunV_elim hu hy) hc)
    have hτy' : D.TKFun1 S fun x : Fin 1 ⊕ (Fin m ⊕ (Fin N ⊕ Fin N)) → M =>
        τ' (x (Sum.inl 0)) (x ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr) (x ∘ Sum.inr ∘ Sum.inl) :=
      hτ'.comp_fun (tkFunV_elim (tkFunV_elim hu hy') hc)
    have hK : D.TKDef S {x : Fin 1 ⊕ (Fin m ⊕ (Fin N ⊕ Fin N)) → M |
        ∀ j, (x ∘ Sum.inr ∘ Sum.inl) j ∈ D.KΔ} :=
      (tkDef_iInter fun j => tkDef_mem_KΔ (hc.coord j)).congr (by
        ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq])
    have hall := tkDef_forall (R := fun (u : Fin 1 → M) (w : Fin m ⊕ (Fin N ⊕ Fin N) → M) =>
      (∀ j, (w ∘ Sum.inl) j ∈ D.KΔ) →
      w ∘ Sum.inr ∘ Sum.inl ∈ P' → w ∘ Sum.inr ∘ Sum.inr ∈ P' →
      D.lgv (D.chainFun (ρ.inst u) (padPt ℓ (w ∘ Sum.inr ∘ Sum.inl))) =
        D.lgv (D.chainFun (ρ.inst u) (padPt ℓ (w ∘ Sum.inr ∘ Sum.inr))) →
      D.lg (τ' (u 0) (w ∘ Sum.inr ∘ Sum.inl) (w ∘ Sum.inl)) =
        D.lg (τ' (u 0) (w ∘ Sum.inr ∘ Sum.inr) (w ∘ Sum.inl)))
      (hK.imp
        ((hy.preimage hP').imp ((hy'.preimage hP').imp ((tkDef_lgv_eq hchy hchy').imp
          (tkDef_eq hτy.lg hτy'.lg)))))
    refine hall.congr ?_
    ext u
    simp only [Set.mem_ofPred_eq, Contr]
    constructor
    · intro h c hc y hy y' hy' hl
      exact h (Sum.elim c (Sum.elim y y')) hc hy hy' hl
    · intro h w hc hy hy' hl
      exact h _ hc _ hy _ hy' hl
  refine (hdisc.inter (h1.inter (h2.inter h3))).congr ?_
  ext u
  rfl

/-- The scheme built from a special bijection, before its options are chosen. -/
theorem exists_comps_of_valid {a : M} {R : List (SComp M (N + ℓ))} (hAF : AppendForm R)
    {X : Set (Fin (N + ℓ) → M)} (hR : D.Valid (tkClosure D (S ∪ {a})) X R) :
    ∃ cs : Fin ℓ → FamComp M (Fin 1) (N + ℓ),
      (∀ k, (cs k).slot = Fin.natAdd N k) ∧ (∀ k, (cs k).coord ≠ Fin.natAdd N k) ∧
      (∀ k, D.TKDef S (cs k).loc) ∧
      (∀ k, D.TKFun1 S (cs k).foc) ∧ (List.ofFn cs).map (·.at' fun _ => a) = R := by
  obtain ⟨hlen, hslot⟩ := hAF
  have hcomp : ∀ k : Fin ℓ, D.IsComp (tkClosure D (S ∪ {a})) (D.chainFun (R.take k) '' X)
      R[k.1] := fun k => hR.getElem _
  have hloc : ∀ k : Fin ℓ, ∃ Fam : Set (Fin 1 ⊕ Fin (N + ℓ) → M), D.TKDef S Fam ∧
      fib Fam (fun _ => a) = (R[k.1]'(by rw [hlen]; exact k.2)).locus := fun k =>
    exists_fam_of_tkDef (tkDef_of_tkClosure (hcomp k).def_locus)
  have hfoc : ∀ k : Fin ℓ, ∃ g : (Fin 1 ⊕ Fin (N + ℓ) → M) → M, D.TKFun1 S g ∧
      ∀ z, g (Sum.elim (fun _ => a) z) = (R[k.1]'(by rw [hlen]; exact k.2)).focus z := fun k =>
    exists_famFun_of_tkFun1 (tkDef_of_tkClosure (tkFun1_of_graph (hcomp k).def_focus))
  choose Fam hFam hFamv using hloc
  choose g hg hgv using hfoc
  refine ⟨fun k => ⟨(R[k.1]'(by rw [hlen]; exact k.2)).coord, Fin.natAdd N k, Fam k, g k⟩,
    fun k => rfl, fun k h => (hcomp k).slot_ne (by rw [hslot k.1 (by rw [hlen]; exact k.2)]; exact h.symm),
    hFam, hg, ?_⟩
  apply List.ext_getElem
  · simp [hlen]
  intro k h₁ h₂
  simp only [List.getElem_map, List.getElem_ofFn, FamComp.at']
  have hk : k < ℓ := by simpa using h₁
  rcases hRk : R[k] with ⟨c, s, l, f⟩
  have hs := hslot k h₂
  rw [hRk] at hs
  have hl := hFamv ⟨k, hk⟩
  have hf := hgv ⟨k, hk⟩
  simp only [hRk] at hl hf
  simp only at hs
  rw [hs]
  congr
  funext z; exact hf z

/-- **Every special bijection on the fiber over `a` comes from a scheme that works at `a`.** The
options are chosen by compactness over the base `𝕊⟨a⟩`, from the local condition of
Definition 3.2. -/
theorem exists_of_valid (H : D.Hyp38 S) {P' : Set (Fin N → M)} (hP' : D.TKDef S P')
    {τ' : M → (Fin N → M) → (Fin m → M) → M} {w0 a : M} (ha : D.lg a = w0)
    {R : List (SComp M (N + ℓ))} (hAF : AppendForm R)
    (hR : D.Valid (tkClosure D (S ∪ {a})) (padTo ℓ P') R)
    (hcontr : ∀ c : Fin m → M, (∀ j, c j ∈ D.KΔ) → ∀ y ∈ P', ∀ y' ∈ P',
      D.lgv (D.chainFun R (padPt ℓ y)) = D.lgv (D.chainFun R (padPt ℓ y')) →
      D.lg (τ' a y c) = D.lg (τ' a y' c)) :
    ∃ ρ : D.Sch S N ℓ, ρ.W P' τ' w0 (fun _ => a) := by
  obtain ⟨cs, hslot, hne, hloc, hfoc, hinst⟩ := exists_comps_of_valid hAF hR
  set u : Fin 1 → M := fun _ => a
  set Sa := tkClosure D (S ∪ {a})
  have hSSa : S ∪ {a} ⊆ Sa := subset_tkClosure _
  let ρ₀ : D.Sch S N ℓ := ⟨cs, hslot, hne, hloc, hfoc, fun _ => []⟩
  have hinst₀ : ρ₀.inst u = R := hinst
  have hlen : R.length = ℓ := by rw [← hinst₀]; simp [inst, list]
  have hat : ∀ k : Fin ℓ, (cs k).at' u = R[k.1]'(by rw [hlen]; exact k.2) := by
    intro k
    have := List.getElem_of_eq hinst₀ (i := k.1) (by simp [inst, list])
    simpa [inst, list] using this
  have himg : ∀ k : Fin ℓ, fib (ρ₀.img P' k) u = D.chainFun (R.take k) '' padTo ℓ P' := by
    intro k; rw [fib_img, hinst₀]
  -- saturation over `𝕊⟨a⟩`
  obtain ⟨κ, hsat, hSκ, hL⟩ := H.satL
  have hSaκ : Cardinal.mk Sa < κ :=
    card_tkClosure_lt (D := D) (H.h34.aleph0_lt hSκ) hSκ (Set.finite_singleton a) hL
  -- the options, component by component
  have hopts : ∀ k : Fin ℓ, ∃ l : List (Opt (L := L) S (N + ℓ)), ∀ z,
      z ∈ fib (cs k).loc u → z ∈ D.rvHull (fib (ρ₀.img P' k) u) →
      ∃ o ∈ l, D.OptWorks o (u 0) (fib (ρ₀.img P' k) u) ((cs k).at' u) z := by
    intro k
    have hX : D.TKDef (S ∪ {a}) (fib (ρ₀.img P' k) u) := tkDef_fib (ρ₀.tkDef_img hP' k) a
    have hZ : D.TKDef Sa {z | z ∈ fib (cs k).loc u ∧ z ∈ D.rvHull (fib (ρ₀.img P' k) u)} :=
      (((tkDef_fib (hloc k) a).inter (tkDef_rvHull hX)).mono hSSa).congr rfl
    have hV : ∀ o : Opt (L := L) S (N + ℓ),
        D.TKDef Sa {z | D.OptWorks o (u 0) (fib (ρ₀.img P' k) u) ((cs k).at' u) z} := fun o =>
      ((tkDef_fib (tkDef_optWorks o (ρ₀.tkDef_img hP' k) (cs k) (hloc k) (hfoc k)) a).mono
        hSSa).congr rfl
    -- every point of the domain has an option
    have hcov : {z | z ∈ fib (cs k).loc u ∧ z ∈ D.rvHull (fib (ρ₀.img P' k) u)} ⊆
        ⋃ o : Opt (L := L) S (N + ℓ),
          {z | D.OptWorks o (u 0) (fib (ρ₀.img P' k) u) ((cs k).at' u) z} := by
      rintro z ⟨hzL, hzH⟩
      have hc := hR.getElem (j := k.1) (by rw [hlen]; exact k.2)
      rw [← himg k, ← hat k] at hc
      obtain ⟨μ, h1, h2, h3, hdef⟩ := hc.local_def z hzL hzH
      obtain ⟨o, ho⟩ := exists_opt_of_cDefOn (S := S) (a := a) (d := D.lgv z) hdef
      exact Set.mem_iUnion.mpr ⟨o, optWorks_of_localDef h1 h2 h3 ho⟩
    obtain ⟨s, hs⟩ := (letI := D.toLTKStructure; exists_finite_subcover hsat hSaκ hZ hV hcov)
    refine ⟨s.toList, fun z hzL hzH => ?_⟩
    have := hs ⟨hzL, hzH⟩
    simp only [Set.mem_iUnion] at this
    obtain ⟨o, ho, hw⟩ := this
    exact ⟨o, Finset.mem_toList.mpr ho, hw⟩
  choose l hl using hopts
  refine ⟨⟨cs, hslot, hne, hloc, hfoc, l⟩, ha, ?_, fun k z hz hzH => hl k z hz hzH, ?_⟩
  · rw [famGeoValid_iff, fib_fam0]
    have : List.map (fun x => x.at' u) (List.ofFn cs) = R := hinst
    show D.GeoValid (padTo ℓ P') (List.map (fun x => x.at' u) (List.ofFn cs))
    rw [this]
    exact hR.geoValid
  · intro c hc y hy y' hy' hle
    exact hcontr c hc y hy y' hy' (hinst₀ ▸ hle)

end Sch

/-- **Compactness over schemes**: finitely many schemes cover the `rv`-disc. -/
theorem exists_finite_schs (H : D.Hyp38 S) {N m : ℕ} {P' : Set (Fin N → M)}
    (hP' : D.TKDef S P') {τ' : M → (Fin N → M) → (Fin m → M) → M}
    (hτ' : D.TKFun1 S fun v : (Fin 1 ⊕ Fin N) ⊕ Fin m → M =>
      τ' (v (Sum.inl (Sum.inl 0))) (v ∘ Sum.inl ∘ Sum.inr) (v ∘ Sum.inr))
    {w0 : M} (hdisc : D.TKDef S {v : Fin 1 → M | D.lg (v 0) = w0})
    (hex : ∀ a, D.lg a = w0 → ∃ ℓ, ∃ ρ : D.Sch S N ℓ, ρ.W P' τ' w0 (fun _ => a)) :
    ∃ (p : ℕ) (ℓs : Fin p → ℕ) (ρs : ∀ j, D.Sch S N (ℓs j)),
      ∀ a, D.lg a = w0 → ∃ j, (ρs j).W P' τ' w0 (fun _ => a) := by
  obtain ⟨κ, hsat, hSκ, -⟩ := H.satL
  have hV : ∀ i : Σ ℓ, D.Sch S N ℓ, D.TKDef S {u | i.2.W P' τ' w0 u} := fun i =>
    i.2.tkDef_W hP' hτ' hdisc
  have hcov : {v : Fin 1 → M | D.lg (v 0) = w0} ⊆ ⋃ i : Σ ℓ, D.Sch S N ℓ,
      {u | i.2.W P' τ' w0 u} := by
    intro v hv
    obtain ⟨ℓ, ρ, hρ⟩ := hex (v 0) hv
    have hv' : v = fun _ => v 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
    exact Set.mem_iUnion.mpr ⟨⟨ℓ, ρ⟩, hv' ▸ hρ⟩
  obtain ⟨s, hs⟩ := (letI := D.toLTKStructure; exists_finite_subcover hsat hSκ hdisc hV hcov)
  let e := s.equivFin
  refine ⟨s.card, fun j => (e.symm j).1.1, fun j => (e.symm j).1.2, fun a ha => ?_⟩
  have := hs (show (fun _ : Fin 1 => a) ∈ {v : Fin 1 → M | D.lg (v 0) = w0} from ha)
  simp only [Set.mem_iUnion] at this
  obtain ⟨i, hi, hw⟩ := this
  refine ⟨e ⟨i, hi⟩, ?_⟩
  show ((e.symm (e ⟨i, hi⟩)).1.2).W P' τ' w0 (fun _ => a)
  rw [_root_.Equiv.symm_apply_apply]
  exact hw

end TKVFModel

end PseudoExp.Section2
