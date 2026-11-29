module

public import PseudoExpSection3.Thm38Param

/-!
# Theorem 3.8: chains of families, and the definability of what a scheme achieves

* `famImg`, `famGeoValid`: the images of a family of sets under a list of families of components,
  and the geometric conditions of Definition 3.2 stage by stage; `famGeoValid_iff` identifies them
  with `GeoValid` on each fiber, and `tkDef_famGeoValid` shows they are definable in the parameter.
* `tkFunV_famChainFun`: the chain of a list of families is a definable function of the parameter and
  the point.
* `tkDef_optSet`, `tkDef_optWorks`: options and their success are definable.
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

variable {S : Set M} {α : Type*} [Finite α] {K : ℕ}

variable (D) in
/-- The image family under one family of components. -/
@[expose] def famImg1 (Fam : Set (α ⊕ Fin K → M)) (c : FamComp M α K) : Set (α ⊕ Fin K → M) :=
  {v | v ∘ Sum.inr ∈ D.compFun (c.at' (v ∘ Sum.inl)) '' fib Fam (v ∘ Sum.inl)}

theorem fib_famImg1 (Fam : Set (α ⊕ Fin K → M)) (c : FamComp M α K) (u : α → M) :
    fib (D.famImg1 Fam c) u = D.compFun (c.at' u) '' fib Fam u := rfl

variable (D) in
/-- The image family under a list of families of components. -/
@[expose] def famImg : Set (α ⊕ Fin K → M) → List (FamComp M α K) → Set (α ⊕ Fin K → M)
  | Fam, [] => Fam
  | Fam, c :: cs => famImg (D.famImg1 Fam c) cs

theorem fib_famImg : ∀ (Fam : Set (α ⊕ Fin K → M)) (cs : List (FamComp M α K)) (u : α → M),
    fib (D.famImg Fam cs) u = D.chainFun (cs.map (·.at' u)) '' fib Fam u
  | Fam, [], u => by simp [famImg]
  | Fam, c :: cs, u => by
    rw [famImg, fib_famImg _ cs u, fib_famImg1, List.map_cons, image_chainFun_cons]

variable (D) in
/-- The geometric conditions of Definition 3.2, stage by stage, for a list of families. -/
@[expose] def famGeoValid : Set (α ⊕ Fin K → M) → List (FamComp M α K) → (α → M) → Prop
  | _, [], _ => True
  | Fam, c :: cs, u => D.GeoComp (fib Fam u) (c.at' u) ∧ famGeoValid (D.famImg1 Fam c) cs u

theorem famGeoValid_iff : ∀ (Fam : Set (α ⊕ Fin K → M)) (cs : List (FamComp M α K)) (u : α → M),
    D.famGeoValid Fam cs u ↔ D.GeoValid (fib Fam u) (cs.map (·.at' u))
  | _, [], _ => Iff.rfl
  | Fam, c :: cs, u => by
    rw [famGeoValid, List.map_cons, famGeoValid_iff _ cs u, fib_famImg1]
    rfl

/-- The map of a family of components is definable in the parameter and the point. -/
theorem tkFunV_famCompFun (c : FamComp M α K) (hL : D.TKDef S c.loc) (hf : D.TKFun1 S c.foc) :
    D.TKFunV S fun x : α ⊕ Fin K → M => D.compFun (c.at' (x ∘ Sum.inl)) (x ∘ Sum.inr) := by
  have hu1 : D.TKFunV S fun x : α ⊕ Fin K → M => x ∘ Sum.inl := tkFunV_comp_map _
  have hz1 : D.TKFunV S fun x : α ⊕ Fin K → M => x ∘ Sum.inr := tkFunV_comp_map _
  have hLx : D.TKDef S {x : α ⊕ Fin K → M | x ∘ Sum.inr ∈ fib c.loc (x ∘ Sum.inl)} :=
    tkDef_mem_fib hL hu1 hz1
  refine tkFunV_of_coords fun q => ?_
  simp only [compFun, FamComp.at']
  by_cases hqs : q = c.slot
  · subst hqs
    exact ((hz1.coord c.coord).lg).congr fun x => by simp
  · by_cases hqc : q = c.coord
    · subst hqc
      have hite : D.TKFun1 S fun x : α ⊕ Fin K → M =>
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

/-- The chain of a list of families is definable in the parameter and the point. -/
theorem tkFunV_famChainFun : ∀ (cs : List (FamComp M α K)),
    (∀ c ∈ cs, D.TKDef S c.loc ∧ D.TKFun1 S c.foc) →
    D.TKFunV S fun x : α ⊕ Fin K → M => D.chainFun (cs.map (·.at' (x ∘ Sum.inl))) (x ∘ Sum.inr)
  | [], _ => tkFunV_comp_map _
  | c :: cs, h => by
    have h1 := tkFunV_famCompFun c (h c (List.mem_cons_self ..)).1 (h c (List.mem_cons_self ..)).2
    have h2 := tkFunV_famChainFun cs fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    have hu1 : D.TKFunV S fun x : α ⊕ Fin K → M => x ∘ Sum.inl := tkFunV_comp_map _
    exact (tkFunV_elim hu1 h1).comp h2

theorem tkDef_famGeoValid : ∀ (Fam : Set (α ⊕ Fin K → M)) (cs : List (FamComp M α K)),
    D.TKDef S Fam → (∀ c ∈ cs, D.TKDef S c.loc ∧ D.TKFun1 S c.foc) →
    D.TKDef S {u | D.famGeoValid Fam cs u}
  | _, [], _, _ => tkDef_univ
  | Fam, c :: cs, hF, h => by
    have h1 := tkDef_famGeoComp hF c (h c (List.mem_cons_self ..)).1 (h c (List.mem_cons_self ..)).2
    have h2 := tkDef_famGeoValid (D.famImg1 Fam c) cs
      (tkDef_famImage hF c (h c (List.mem_cons_self ..)).1 (h c (List.mem_cons_self ..)).2)
      fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    exact (h1.inter h2).congr rfl

theorem tkDef_famImg : ∀ (Fam : Set (α ⊕ Fin K → M)) (cs : List (FamComp M α K)),
    D.TKDef S Fam → (∀ c ∈ cs, D.TKDef S c.loc ∧ D.TKFun1 S c.foc) →
    D.TKDef S (D.famImg Fam cs)
  | _, [], hF, _ => hF
  | Fam, c :: cs, hF, h => tkDef_famImg (D.famImg1 Fam c) cs
      (tkDef_famImage hF c (h c (List.mem_cons_self ..)).1 (h c (List.mem_cons_self ..)).2)
      fun c' hc' => h c' (List.mem_cons_of_mem _ hc')

/-! ### Options -/

theorem tkDef_optSet {γ : Type*} [Finite γ] (o : Opt (L := L) S K) {A : (γ → M) → M}
    (hA : D.TKFun1 S A) {Z : (γ → M) → (Fin K → M)} (hZ : D.TKFunV S Z)
    {Y : (γ → M) → (Fin K → M)} (hY : D.TKFunV S Y) {V : (γ → M) → M} (hV : D.TKFun1 S V) :
    D.TKDef S {x | Fin.snoc (Y x) (V x) ∈ o.set D (A x) (D.lgv (Z x))} := by
  have hpar : D.TKFunV S fun x : γ → M =>
      (Sum.elim (o.par D (A x) (D.lgv (Z x))) (Fin.snoc (Y x) (V x) : Fin (K + 1) → M) :
        Fin o.r ⊕ Fin (K + 1) → M) := by
    refine tkFunV_of_coords fun q => ?_
    rcases q with j | q
    · have hmap : D.TKFunV S fun x : γ → M =>
          (Sum.elim (fun _ : Fin 1 => A x) (D.lgv (Z x)) : Fin 1 ⊕ Fin K → M) :=
        tkFunV_elim (tkFunV_of_coords fun _ => hA) hZ.lgv
      exact (tkFun1_termS (o.e j)).comp_fun hmap
    · refine Fin.lastCases ?_ (fun j => ?_) q
      · exact hV.congr fun x => by simp
      · exact (hY.coord j).congr fun x => by simp
  exact hpar.preimage (tkDef_convexFormula o.χ S)

/-- **An option works** is a definable condition on the parameter and the point. -/
theorem tkDef_optWorks (o : Opt (L := L) S K) {Fam : Set (Fin 1 ⊕ Fin K → M)}
    (hF : D.TKDef S Fam) (c : FamComp M (Fin 1) K) (hL : D.TKDef S c.loc)
    (hf : D.TKFun1 S c.foc) :
    D.TKDef S {x : Fin 1 ⊕ Fin K → M | D.OptWorks o (x (Sum.inl 0)) (fib Fam (x ∘ Sum.inl))
      (c.at' (x ∘ Sum.inl)) (x ∘ Sum.inr)} := by
  -- variables `(x, y)` and `(x, y, v)` etc.
  have u1 : D.TKFunV S fun w : (Fin 1 ⊕ Fin K) ⊕ Fin K → M => w ∘ Sum.inl ∘ Sum.inl :=
    tkFunV_comp_map _
  have z1 : D.TKFunV S fun w : (Fin 1 ⊕ Fin K) ⊕ Fin K → M => w ∘ Sum.inl ∘ Sum.inr :=
    tkFunV_comp_map _
  have y1 : D.TKFunV S fun w : (Fin 1 ⊕ Fin K) ⊕ Fin K → M => w ∘ Sum.inr := tkFunV_comp_map _
  have hH1 := tkDef_fib_hullPolydisc hF u1 z1 y1
  -- with one or two further scalars
  have u2 : D.TKFunV S fun w : ((Fin 1 ⊕ Fin K) ⊕ Fin K) ⊕ Fin 1 → M =>
      w ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl := tkFunV_comp_map _
  have z2 : D.TKFunV S fun w : ((Fin 1 ⊕ Fin K) ⊕ Fin K) ⊕ Fin 1 → M =>
      w ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr := tkFunV_comp_map _
  have y2 : D.TKFunV S fun w : ((Fin 1 ⊕ Fin K) ⊕ Fin K) ⊕ Fin 1 → M =>
      w ∘ Sum.inl ∘ Sum.inr := tkFunV_comp_map _
  have a2 : D.TKFun1 S fun w : ((Fin 1 ⊕ Fin K) ⊕ Fin K) ⊕ Fin 1 → M =>
      w (Sum.inl (Sum.inl (Sum.inl 0))) := tkFun1_var _
  have v2 : D.TKFun1 S fun w : ((Fin 1 ⊕ Fin K) ⊕ Fin K) ⊕ Fin 1 → M => w (Sum.inr 0) :=
    tkFun1_var _
  have hG2 := tkDef_optSet o a2 z2 y2 v2
  have u3 : D.TKFunV S fun w : ((Fin 1 ⊕ Fin K) ⊕ Fin K) ⊕ Fin 2 → M =>
      w ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl := tkFunV_comp_map _
  have z3 : D.TKFunV S fun w : ((Fin 1 ⊕ Fin K) ⊕ Fin K) ⊕ Fin 2 → M =>
      w ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr := tkFunV_comp_map _
  have y3 : D.TKFunV S fun w : ((Fin 1 ⊕ Fin K) ⊕ Fin K) ⊕ Fin 2 → M =>
      w ∘ Sum.inl ∘ Sum.inr := tkFunV_comp_map _
  have a3 : D.TKFun1 S fun w : ((Fin 1 ⊕ Fin K) ⊕ Fin K) ⊕ Fin 2 → M =>
      w (Sum.inl (Sum.inl (Sum.inl 0))) := tkFun1_var _
  have va : D.TKFun1 S fun w : ((Fin 1 ⊕ Fin K) ⊕ Fin K) ⊕ Fin 2 → M => w (Sum.inr 0) :=
    tkFun1_var _
  have vb : D.TKFun1 S fun w : ((Fin 1 ⊕ Fin K) ⊕ Fin K) ⊕ Fin 2 → M => w (Sum.inr 1) :=
    tkFun1_var _
  -- the first condition
  have c1 : D.TKDef S {x : Fin 1 ⊕ Fin K → M | ∀ y, y ∈ D.hullPolydisc (fib Fam (x ∘ Sum.inl))
      (x ∘ Sum.inr) → ∃ v, Fin.snoc y v ∈ o.set D (x (Sum.inl 0)) (D.lgv (x ∘ Sum.inr))} :=
    tkDef_forall (R := fun x y => y ∈ D.hullPolydisc (fib Fam (x ∘ Sum.inl)) (x ∘ Sum.inr) →
      ∃ v, Fin.snoc y v ∈ o.set D (x (Sum.inl 0)) (D.lgv (x ∘ Sum.inr)))
      (hH1.imp (tkDef_exists1 (R := fun w v => Fin.snoc (w ∘ Sum.inr) v ∈
        o.set D (w (Sum.inl (Sum.inl 0))) (D.lgv (w ∘ Sum.inl ∘ Sum.inr))) hG2))
  -- the second condition
  have hGa := tkDef_optSet o a3 z3 y3 va
  have hGb := tkDef_optSet o a3 z3 y3 vb
  have c2 : D.TKDef S {x : Fin 1 ⊕ Fin K → M | ∀ y, y ∈ D.hullPolydisc (fib Fam (x ∘ Sum.inl))
      (x ∘ Sum.inr) → ∀ vv : Fin 2 → M,
        Fin.snoc y (vv 0) ∈ o.set D (x (Sum.inl 0)) (D.lgv (x ∘ Sum.inr)) →
        Fin.snoc y (vv 1) ∈ o.set D (x (Sum.inl 0)) (D.lgv (x ∘ Sum.inr)) → vv 0 = vv 1} :=
    tkDef_forall (R := fun x y => y ∈ D.hullPolydisc (fib Fam (x ∘ Sum.inl)) (x ∘ Sum.inr) →
      ∀ vv : Fin 2 → M,
        Fin.snoc y (vv 0) ∈ o.set D (x (Sum.inl 0)) (D.lgv (x ∘ Sum.inr)) →
        Fin.snoc y (vv 1) ∈ o.set D (x (Sum.inl 0)) (D.lgv (x ∘ Sum.inr)) → vv 0 = vv 1)
      (hH1.imp (tkDef_forall (R := fun w (vv : Fin 2 → M) =>
        Fin.snoc (w ∘ Sum.inr) (vv 0) ∈ o.set D (w (Sum.inl (Sum.inl 0)))
          (D.lgv (w ∘ Sum.inl ∘ Sum.inr)) →
        Fin.snoc (w ∘ Sum.inr) (vv 1) ∈ o.set D (w (Sum.inl (Sum.inl 0)))
          (D.lgv (w ∘ Sum.inl ∘ Sum.inr)) → vv 0 = vv 1)
        (hGa.imp (hGb.imp (tkDef_eq va vb)))))
  -- the third condition
  have hfy : D.TKFun1 S fun w : ((Fin 1 ⊕ Fin K) ⊕ Fin K) ⊕ Fin 1 → M =>
      c.foc (Sum.elim (w ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inl ∘ Sum.inr)) :=
    hf.comp_fun (tkFunV_elim u2 y2)
  have c3 : D.TKDef S {x : Fin 1 ⊕ Fin K → M | ∀ y, y ∈ D.hullPolydisc (fib Fam (x ∘ Sum.inl))
      (x ∘ Sum.inr) → y ∈ fib Fam (x ∘ Sum.inl) → ∀ v,
        Fin.snoc y v ∈ o.set D (x (Sum.inl 0)) (D.lgv (x ∘ Sum.inr)) →
        v = c.foc (Sum.elim (x ∘ Sum.inl) y)} :=
    tkDef_forall (R := fun x y => y ∈ D.hullPolydisc (fib Fam (x ∘ Sum.inl)) (x ∘ Sum.inr) →
      y ∈ fib Fam (x ∘ Sum.inl) → ∀ v,
        Fin.snoc y v ∈ o.set D (x (Sum.inl 0)) (D.lgv (x ∘ Sum.inr)) →
        v = c.foc (Sum.elim (x ∘ Sum.inl) y))
      (hH1.imp ((tkDef_mem_fib hF u1 y1).imp (tkDef_forall1 (R := fun w v =>
        Fin.snoc (w ∘ Sum.inr) v ∈ o.set D (w (Sum.inl (Sum.inl 0)))
          (D.lgv (w ∘ Sum.inl ∘ Sum.inr)) →
        v = c.foc (Sum.elim (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inr)))
        (hG2.imp (tkDef_eq v2 hfy)))))
  -- the fourth condition
  have c4 : D.TKDef S {x : Fin 1 ⊕ Fin K → M | ∀ y, y ∈ D.hullPolydisc (fib Fam (x ∘ Sum.inl))
      (x ∘ Sum.inr) → ∀ v, Fin.snoc y v ∈ o.set D (x (Sum.inl 0)) (D.lgv (x ∘ Sum.inr)) →
        D.lg v = D.lg (y c.coord)} :=
    tkDef_forall (R := fun x y => y ∈ D.hullPolydisc (fib Fam (x ∘ Sum.inl)) (x ∘ Sum.inr) →
      ∀ v, Fin.snoc y v ∈ o.set D (x (Sum.inl 0)) (D.lgv (x ∘ Sum.inr)) →
        D.lg v = D.lg (y c.coord))
      (hH1.imp (tkDef_forall1 (R := fun w v =>
        Fin.snoc (w ∘ Sum.inr) v ∈ o.set D (w (Sum.inl (Sum.inl 0)))
          (D.lgv (w ∘ Sum.inl ∘ Sum.inr)) → D.lg v = D.lg ((w ∘ Sum.inr) c.coord))
        (hG2.imp (tkDef_eq v2.lg (y2.coord _).lg))))
  -- the fifth condition
  have c5 : D.TKDef S {x : Fin 1 ⊕ Fin K → M | ∀ yy : Fin K ⊕ Fin K → M,
      yy ∘ Sum.inl ∈ D.hullPolydisc (fib Fam (x ∘ Sum.inl)) (x ∘ Sum.inr) →
      yy ∘ Sum.inr ∈ D.hullPolydisc (fib Fam (x ∘ Sum.inl)) (x ∘ Sum.inr) →
      (∀ j : {j : Fin K // j ≠ c.coord}, (yy ∘ Sum.inl) j.1 = (yy ∘ Sum.inr) j.1) →
      ∀ vv : Fin 2 → M,
        Fin.snoc (yy ∘ Sum.inl) (vv 0) ∈ o.set D (x (Sum.inl 0)) (D.lgv (x ∘ Sum.inr)) →
        Fin.snoc (yy ∘ Sum.inr) (vv 1) ∈ o.set D (x (Sum.inl 0)) (D.lgv (x ∘ Sum.inr)) →
        vv 0 = vv 1} := by
    have u4 : D.TKFunV S fun w : (Fin 1 ⊕ Fin K) ⊕ (Fin K ⊕ Fin K) → M => w ∘ Sum.inl ∘ Sum.inl :=
      tkFunV_comp_map _
    have z4 : D.TKFunV S fun w : (Fin 1 ⊕ Fin K) ⊕ (Fin K ⊕ Fin K) → M => w ∘ Sum.inl ∘ Sum.inr :=
      tkFunV_comp_map _
    have ya : D.TKFunV S fun w : (Fin 1 ⊕ Fin K) ⊕ (Fin K ⊕ Fin K) → M =>
        w ∘ Sum.inr ∘ Sum.inl := tkFunV_comp_map _
    have yb : D.TKFunV S fun w : (Fin 1 ⊕ Fin K) ⊕ (Fin K ⊕ Fin K) → M =>
        w ∘ Sum.inr ∘ Sum.inr := tkFunV_comp_map _
    have hHa := tkDef_fib_hullPolydisc hF u4 z4 ya
    have hHb := tkDef_fib_hullPolydisc hF u4 z4 yb
    have hag : D.TKDef S {w : (Fin 1 ⊕ Fin K) ⊕ (Fin K ⊕ Fin K) → M |
        ∀ j : {j : Fin K // j ≠ c.coord}, (w ∘ Sum.inr ∘ Sum.inl) j.1 = (w ∘ Sum.inr ∘ Sum.inr) j.1} :=
      (tkDef_iInter fun j : {j : Fin K // j ≠ c.coord} => tkDef_eq (ya.coord j.1)
        (yb.coord j.1)).congr (by ext w; simp only [Set.mem_iInter, Set.mem_ofPred_eq])
    -- the scalars
    have u5 : D.TKFunV S fun w : ((Fin 1 ⊕ Fin K) ⊕ (Fin K ⊕ Fin K)) ⊕ Fin 2 → M =>
        w ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl := tkFunV_comp_map _
    have z5 : D.TKFunV S fun w : ((Fin 1 ⊕ Fin K) ⊕ (Fin K ⊕ Fin K)) ⊕ Fin 2 → M =>
        w ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr := tkFunV_comp_map _
    have ya5 : D.TKFunV S fun w : ((Fin 1 ⊕ Fin K) ⊕ (Fin K ⊕ Fin K)) ⊕ Fin 2 → M =>
        w ∘ Sum.inl ∘ Sum.inr ∘ Sum.inl := tkFunV_comp_map _
    have yb5 : D.TKFunV S fun w : ((Fin 1 ⊕ Fin K) ⊕ (Fin K ⊕ Fin K)) ⊕ Fin 2 → M =>
        w ∘ Sum.inl ∘ Sum.inr ∘ Sum.inr := tkFunV_comp_map _
    have a5 : D.TKFun1 S fun w : ((Fin 1 ⊕ Fin K) ⊕ (Fin K ⊕ Fin K)) ⊕ Fin 2 → M =>
        w (Sum.inl (Sum.inl (Sum.inl 0))) := tkFun1_var _
    have va5 : D.TKFun1 S fun w : ((Fin 1 ⊕ Fin K) ⊕ (Fin K ⊕ Fin K)) ⊕ Fin 2 → M =>
        w (Sum.inr 0) := tkFun1_var _
    have vb5 : D.TKFun1 S fun w : ((Fin 1 ⊕ Fin K) ⊕ (Fin K ⊕ Fin K)) ⊕ Fin 2 → M =>
        w (Sum.inr 1) := tkFun1_var _
    have hGa5 := tkDef_optSet o a5 z5 ya5 va5
    have hGb5 := tkDef_optSet o a5 z5 yb5 vb5
    exact tkDef_forall (R := fun x (yy : Fin K ⊕ Fin K → M) =>
      yy ∘ Sum.inl ∈ D.hullPolydisc (fib Fam (x ∘ Sum.inl)) (x ∘ Sum.inr) →
      yy ∘ Sum.inr ∈ D.hullPolydisc (fib Fam (x ∘ Sum.inl)) (x ∘ Sum.inr) →
      (∀ j : {j : Fin K // j ≠ c.coord}, (yy ∘ Sum.inl) j.1 = (yy ∘ Sum.inr) j.1) →
      ∀ vv : Fin 2 → M,
        Fin.snoc (yy ∘ Sum.inl) (vv 0) ∈ o.set D (x (Sum.inl 0)) (D.lgv (x ∘ Sum.inr)) →
        Fin.snoc (yy ∘ Sum.inr) (vv 1) ∈ o.set D (x (Sum.inl 0)) (D.lgv (x ∘ Sum.inr)) →
        vv 0 = vv 1)
      (hHa.imp (hHb.imp (hag.imp (tkDef_forall (R := fun w (vv : Fin 2 → M) =>
        Fin.snoc (w ∘ Sum.inr ∘ Sum.inl) (vv 0) ∈ o.set D (w (Sum.inl (Sum.inl 0)))
          (D.lgv (w ∘ Sum.inl ∘ Sum.inr)) →
        Fin.snoc (w ∘ Sum.inr ∘ Sum.inr) (vv 1) ∈ o.set D (w (Sum.inl (Sum.inl 0)))
          (D.lgv (w ∘ Sum.inl ∘ Sum.inr)) → vv 0 = vv 1)
        (hGa5.imp (hGb5.imp (tkDef_eq va5 vb5)))))))
  refine (c1.inter (c2.inter (c3.inter (c4.inter c5)))).congr ?_
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, OptWorks, FamComp.at']
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, fun y hy v v' hv hv' => h2 y hy ![v, v'] hv hv', h3, h4,
      fun y hy y' hy' hyy v v' hv hv' => h5 (Sum.elim y y') hy hy' (fun j => hyy j.1 j.2) ![v, v']
        hv hv'⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, fun y hy vv hv hv' => h2 y hy _ _ hv hv', h3, h4,
      fun yy hy hy' hyy vv hv hv' => h5 _ hy _ hy' (fun j hj => hyy ⟨j, hj⟩) _ _ hv hv'⟩

end TKVFModel

end PseudoExp.Section2
