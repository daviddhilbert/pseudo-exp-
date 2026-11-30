module

public import PseudoExpSection3.Thm38
public import PseudoExpSection3.Remark33Inv
public import PseudoExpSection3.Lemma36Remark

/-!
# Remark 3.3 (2): a special bijection on the `RV`-hull of the domain

Remark 3.3 (2), as revised: each component `T_i` of a special bijection `T` on `A` is the
restriction of a special bijection `R_i` on `RVH(dom T_i)`, extended by the identity outside
`RVH(dom T_i)`, and the composite `R` is a special bijection `RVH(A) → R(RVH(A)) ⊇ RVH(A♯)`.

* `remark_3_3_two_counterexample`: with the identity extension this fails. In `VF²` (with two slot
  coordinates), `A = {w, b} × rv⁻¹(1)` with `lg b = w`, `b ≠ w`, `d = b - w ∈ KΔ`; `T_1` moves the
  first coordinate by the focus `w`, `T_2` moves the second by the focus `1` on the polydisc
  `{d} × rv⁻¹(1)` of `T_1(A)`. Any `R_1` valid on `RVH(A)` that agrees with `T_1` on `A` sends
  `RVH(A)` onto a set containing the polydisc `rv⁻¹(d) × rv⁻¹(1)`; an `R_2` that agrees with `T_2`
  on `RVH(T_1(A))` and is the identity outside moves exactly the points with first coordinate `d`
  there, so it is not a component valid on `R_1(RVH(A))`.
* `remark_3_3_two`: the corrected reading. On each polydisc of the current image of `RVH(A)` with
  the `lg`-data of a polydisc `𝔮` of the locus of `T_i`, `R_i` is a local focus of `T_i` on `𝔮`
  after resetting the coordinates frozen in `𝔮` to their values; it is the identity on the other
  polydiscs (`HullExt`). The local foci are chosen uniformly by compactness, with parameters given
  by recipes in the `lg`-data (`FocOpt`, as in the proof of Lemma 3.4), so that the foci of `R_i`
  are definable over `S` and, on each polydisc `𝔭`, `L_TRV`-definable over `S ∪ KΔ(𝔭)`. Each `T_i`
  is the restriction of `R_i` (`CompAgree`), the composite is a special bijection on `RVH(A)` valid
  over `S`, it agrees with `T` on `A`, and its image contains `RVH(A♯)`. The slots are assumed
  pairwise distinct and `0` on `A`, as for a special bijection in append form
  (`remark_3_3_two_appendForm`).
* `remark_3_3_four`: the first two claims of Remark 3.3 (4) for a general `A`, with `R` the special
  bijection on `RVH(A)` of the corrected (2). `RVH(A)` is an `RV`-pullback, and a polydisc of
  `RVH(A♯)` lies in a polydisc of `R(RVH(A)) ⊇ RVH(A♯)`, so the case of an `RV`-pullback
  (`GeoValid.preimage_subset_hullPolydisc`, `Valid.cDefOn_preimage`) applies to `R`.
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

variable {D : TKVFModel hT hexp M} {N : ℕ} {S : Set M}

open Classical

/-! ### Local foci with recipe parameters -/

/-- A local focus with recipe parameters: a formula of `(VF, 𝒪)` for the graph of a function on
`VF^N`, whose parameters are recipes in the `lg`-data. -/
structure FocOpt (S : Set M) (N : ℕ) : Type u where
  k : ℕ
  R : Fin k → Recipe (L := L) S N
  φ : (convexLanguage L).Formula (Fin k ⊕ Fin (N + 1))

variable (D) in
/-- The relation defined by a local focus at the `lg`-data `w`. -/
@[expose] def FocOpt.rel (o : FocOpt (L := L) S N) (w y : Fin N → M) (v : M) : Prop :=
  letI := convexStructure D.valuationSubring L
  o.φ.Realize (Sum.elim (fun j => Recipe.val D w (o.R j)) (Fin.snoc y v))

variable (D) in
/-- **A local focus works** for the component `c` on `X` at the polydisc of `RVH(X)` through `z`:
there it defines a function that agrees with the focus of `c` on `X`, lies in the `rv`-fiber of
the targeted coordinate, and depends only on the other coordinates. -/
@[expose] def FocOpt.Works (o : FocOpt (L := L) S N) (X : Set (Fin N → M)) (c : SComp M N)
    (z : Fin N → M) : Prop :=
  (∀ y ∈ D.hullPolydisc X z, ∃! v, o.rel D (D.lgv z) y v) ∧
  (∀ y ∈ D.hullPolydisc X z, y ∈ X → o.rel D (D.lgv z) y (c.focus y)) ∧
  (∀ y ∈ D.hullPolydisc X z, ∀ v, o.rel D (D.lgv z) y v → D.lg v = D.lg (y c.coord)) ∧
  (∀ y ∈ D.hullPolydisc X z, ∀ y' ∈ D.hullPolydisc X z, (∀ j, j ≠ c.coord → y j = y' j) →
    ∀ v v', o.rel D (D.lgv z) y v → o.rel D (D.lgv z) y' v' → v = v')

theorem FocOpt.works_congr (o : FocOpt (L := L) S N) (X : Set (Fin N → M)) (c : SComp M N)
    {z z' : Fin N → M} (h : D.lgv z = D.lgv z') : o.Works D X c z ↔ o.Works D X c z' := by
  simp only [FocOpt.Works, hullPolydisc_congr X h, h]

theorem tkDef_focRel (hS : TKClosed D S) (o : FocOpt (L := L) S N) {γ : Type*} [Finite γ]
    {Z Y : (γ → M) → (Fin N → M)} (hZ : D.TKFunV S Z) (hY : D.TKFunV S Y) {V : (γ → M) → M}
    (hV : D.TKFun1 S V) : D.TKDef S {x | o.rel D (D.lgv (Z x)) (Y x) (V x)} := by
  have hpar : D.TKFunV S fun x : γ → M =>
      (Sum.elim (fun j => Recipe.val D (D.lgv (Z x)) (o.R j)) (Fin.snoc (Y x) (V x) : Fin (N + 1) → M) :
        Fin o.k ⊕ Fin (N + 1) → M) := by
    refine tkFunV_of_coords fun q => ?_
    rcases q with j | q
    · exact TKFun1.comp_vecV hZ.lgv (tkFun1_recipe_val hS (o.R j))
    · refine Fin.lastCases ?_ (fun j => ?_) q
      · exact hV.congr fun x => by simp
      · exact (hY.coord j).congr fun x => by simp
  exact hpar.preimage (tkDef_convexFormula o.φ S)

/-- **A local focus works** is a definable condition on the point. -/
theorem tkDef_works (hS : TKClosed D S) (o : FocOpt (L := L) S N) {X : Set (Fin N → M)}
    (hX : D.TKDef S X) {c : SComp M N} (hfoc : D.TKFun1 S c.focus) :
    D.TKDef S {z | o.Works D X c z} := by
  -- two blocks: `z` and `y`
  have zA : D.TKFunV S fun u : Fin N ⊕ Fin N → M => u ∘ Sum.inl := tkFunV_comp_map _
  have yA : D.TKFunV S fun u : Fin N ⊕ Fin N → M => u ∘ Sum.inr := tkFunV_comp_map _
  have hH : D.TKDef S {u : Fin N ⊕ Fin N → M | u ∘ Sum.inr ∈ D.hullPolydisc X (u ∘ Sum.inl)} :=
    tkDef_mem_hullPolydisc hX zA yA
  -- with one further scalar
  have zB : D.TKFunV S fun w : (Fin N ⊕ Fin N) ⊕ Fin 1 → M => w ∘ Sum.inl ∘ Sum.inl :=
    tkFunV_comp_map _
  have yB : D.TKFunV S fun w : (Fin N ⊕ Fin N) ⊕ Fin 1 → M => w ∘ Sum.inl ∘ Sum.inr :=
    tkFunV_comp_map _
  have vB : D.TKFun1 S fun w : (Fin N ⊕ Fin N) ⊕ Fin 1 → M => w (Sum.inr 0) := tkFun1_var _
  have hRB := tkDef_focRel hS o zB yB vB
  -- with two further scalars
  have zC : D.TKFunV S fun w : (Fin N ⊕ Fin N) ⊕ Fin 2 → M => w ∘ Sum.inl ∘ Sum.inl :=
    tkFunV_comp_map _
  have yC : D.TKFunV S fun w : (Fin N ⊕ Fin N) ⊕ Fin 2 → M => w ∘ Sum.inl ∘ Sum.inr :=
    tkFunV_comp_map _
  have hRC0 := tkDef_focRel hS o zC yC (tkFun1_var (Sum.inr 0))
  have hRC1 := tkDef_focRel hS o zC yC (tkFun1_var (Sum.inr 1))
  have hEC : D.TKDef S {w : (Fin N ⊕ Fin N) ⊕ Fin 2 → M | w (Sum.inr 0) = w (Sum.inr 1)} :=
    tkDef_eq (tkFun1_var _) (tkFun1_var _)
  -- the first condition, existence and uniqueness
  have c1e : D.TKDef S {z : Fin N → M | ∀ y, y ∈ D.hullPolydisc X z →
      ∃ v, o.rel D (D.lgv z) y v} :=
    tkDef_forall (R := fun z y => y ∈ D.hullPolydisc X z → ∃ v, o.rel D (D.lgv z) y v)
      (hH.imp (tkDef_exists1 (R := fun u v => o.rel D (D.lgv (u ∘ Sum.inl)) (u ∘ Sum.inr) v) hRB))
  have c1u : D.TKDef S {z : Fin N → M | ∀ y, y ∈ D.hullPolydisc X z →
      ∀ vv : Fin 2 → M, o.rel D (D.lgv z) y (vv 0) → o.rel D (D.lgv z) y (vv 1) → vv 0 = vv 1} :=
    tkDef_forall (R := fun z y => y ∈ D.hullPolydisc X z → ∀ vv : Fin 2 → M,
        o.rel D (D.lgv z) y (vv 0) → o.rel D (D.lgv z) y (vv 1) → vv 0 = vv 1)
      (hH.imp (tkDef_forall (R := fun u (vv : Fin 2 → M) =>
        o.rel D (D.lgv (u ∘ Sum.inl)) (u ∘ Sum.inr) (vv 0) →
          o.rel D (D.lgv (u ∘ Sum.inl)) (u ∘ Sum.inr) (vv 1) → vv 0 = vv 1)
        (hRC0.imp (hRC1.imp hEC))))
  -- the second condition
  have c2 : D.TKDef S {z : Fin N → M | ∀ y, y ∈ D.hullPolydisc X z → y ∈ X →
      o.rel D (D.lgv z) y (c.focus y)} :=
    tkDef_forall (R := fun z y => y ∈ D.hullPolydisc X z → y ∈ X → o.rel D (D.lgv z) y (c.focus y))
      (hH.imp ((yA.preimage hX).imp (tkDef_focRel hS o zA yA (TKFun1.comp_vecV yA hfoc))))
  -- the third condition
  have c3 : D.TKDef S {z : Fin N → M | ∀ y, y ∈ D.hullPolydisc X z →
      ∀ v, o.rel D (D.lgv z) y v → D.lg v = D.lg (y c.coord)} :=
    tkDef_forall (R := fun z y => y ∈ D.hullPolydisc X z →
        ∀ v, o.rel D (D.lgv z) y v → D.lg v = D.lg (y c.coord))
      (hH.imp (tkDef_forall1 (R := fun u v => o.rel D (D.lgv (u ∘ Sum.inl)) (u ∘ Sum.inr) v →
          D.lg v = D.lg ((u ∘ Sum.inr) c.coord))
        (hRB.imp (tkDef_eq (tkFun1_var (Sum.inr 0)).lg (tkFun1_var _).lg))))
  -- the fourth condition: blocks `z`, `(y, y')`, and two scalars
  have zD : D.TKFunV S fun u : Fin N ⊕ (Fin N ⊕ Fin N) → M => u ∘ Sum.inl := tkFunV_comp_map _
  have yD : D.TKFunV S fun u : Fin N ⊕ (Fin N ⊕ Fin N) → M => u ∘ Sum.inr ∘ Sum.inl :=
    tkFunV_comp_map _
  have y'D : D.TKFunV S fun u : Fin N ⊕ (Fin N ⊕ Fin N) → M => u ∘ Sum.inr ∘ Sum.inr :=
    tkFunV_comp_map _
  have hHy := tkDef_mem_hullPolydisc hX zD yD
  have hHy' := tkDef_mem_hullPolydisc hX zD y'D
  have hagree : D.TKDef S {u : Fin N ⊕ (Fin N ⊕ Fin N) → M |
      ∀ j, j ≠ c.coord → (u ∘ Sum.inr ∘ Sum.inl) j = (u ∘ Sum.inr ∘ Sum.inr) j} := by
    have h : D.TKDef S (⋂ j, {u : Fin N ⊕ (Fin N ⊕ Fin N) → M |
        j ≠ c.coord → (u ∘ Sum.inr ∘ Sum.inl) j = (u ∘ Sum.inr ∘ Sum.inr) j}) := by
      refine tkDef_iInter fun j => ?_
      by_cases hj : j = c.coord
      · exact (tkDef_univ (D := D)).congr (by ext u; simp [hj])
      · exact (tkDef_eq (tkFun1_var (Sum.inr (Sum.inl j))) (tkFun1_var (Sum.inr (Sum.inr j)))).congr
          (by ext u; simp [hj])
    refine h.congr ?_
    ext u
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  have zE : D.TKFunV S fun w : (Fin N ⊕ (Fin N ⊕ Fin N)) ⊕ Fin 2 → M => w ∘ Sum.inl ∘ Sum.inl :=
    tkFunV_comp_map _
  have yE : D.TKFunV S fun w : (Fin N ⊕ (Fin N ⊕ Fin N)) ⊕ Fin 2 → M =>
      w ∘ Sum.inl ∘ Sum.inr ∘ Sum.inl := tkFunV_comp_map _
  have y'E : D.TKFunV S fun w : (Fin N ⊕ (Fin N ⊕ Fin N)) ⊕ Fin 2 → M =>
      w ∘ Sum.inl ∘ Sum.inr ∘ Sum.inr := tkFunV_comp_map _
  have hRE0 := tkDef_focRel hS o zE yE (tkFun1_var (Sum.inr 0))
  have hRE1 := tkDef_focRel hS o zE y'E (tkFun1_var (Sum.inr 1))
  have hEE : D.TKDef S {w : (Fin N ⊕ (Fin N ⊕ Fin N)) ⊕ Fin 2 → M | w (Sum.inr 0) = w (Sum.inr 1)} :=
    tkDef_eq (tkFun1_var _) (tkFun1_var _)
  have c4 : D.TKDef S {z : Fin N → M | ∀ yy : Fin N ⊕ Fin N → M,
      yy ∘ Sum.inl ∈ D.hullPolydisc X z → yy ∘ Sum.inr ∈ D.hullPolydisc X z →
      (∀ j, j ≠ c.coord → (yy ∘ Sum.inl) j = (yy ∘ Sum.inr) j) →
      ∀ vv : Fin 2 → M, o.rel D (D.lgv z) (yy ∘ Sum.inl) (vv 0) →
        o.rel D (D.lgv z) (yy ∘ Sum.inr) (vv 1) → vv 0 = vv 1} :=
    tkDef_forall (R := fun z (yy : Fin N ⊕ Fin N → M) =>
        yy ∘ Sum.inl ∈ D.hullPolydisc X z → yy ∘ Sum.inr ∈ D.hullPolydisc X z →
        (∀ j, j ≠ c.coord → (yy ∘ Sum.inl) j = (yy ∘ Sum.inr) j) →
        ∀ vv : Fin 2 → M, o.rel D (D.lgv z) (yy ∘ Sum.inl) (vv 0) →
          o.rel D (D.lgv z) (yy ∘ Sum.inr) (vv 1) → vv 0 = vv 1)
      (hHy.imp (hHy'.imp (hagree.imp (tkDef_forall (R := fun u (vv : Fin 2 → M) =>
        o.rel D (D.lgv (u ∘ Sum.inl)) (u ∘ Sum.inr ∘ Sum.inl) (vv 0) →
          o.rel D (D.lgv (u ∘ Sum.inl)) (u ∘ Sum.inr ∘ Sum.inr) (vv 1) → vv 0 = vv 1)
        (hRE0.imp (hRE1.imp hEE))))))
  refine ((((c1e.inter c1u).inter c2).inter c3).inter c4).congr ?_
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, FocOpt.Works]
  constructor
  · rintro ⟨⟨⟨⟨h1e, h1u⟩, h2⟩, h3⟩, h4⟩
    refine ⟨fun y hy => ?_, h2, h3, fun y hy y' hy' hyy v v' hv hv' => ?_⟩
    · obtain ⟨v, hv⟩ := h1e y hy
      exact ⟨v, hv, fun v' hv' => h1u y hy ![v', v] hv' hv⟩
    · exact h4 (Sum.elim y y') hy hy' hyy ![v, v'] hv hv'
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨⟨fun y hy => (h1 y hy).exists, fun y hy vv hv0 hv1 => ?_⟩, h2⟩, h3⟩,
      fun yy hy hy' hyy vv hv0 hv1 => h4 _ hy _ hy' hyy _ _ hv0 hv1⟩
    exact (h1 y hy).unique hv0 hv1

/-! ### Resetting the frozen coordinates -/

variable (D) in
/-- Reset the coordinates frozen in `X` over the `lg`-data of `y` to their values. -/
@[expose] noncomputable def resetF (X : Set (Fin N → M)) (y : Fin N → M) : Fin N → M :=
  fun i => if i ∈ D.frozen X (D.lgv y) then D.lgv y i else y i

theorem lgv_resetF (X : Set (Fin N → M)) (y : Fin N → M) : D.lgv (D.resetF X y) = D.lgv y := by
  funext i
  by_cases hi : i ∈ D.frozen X (D.lgv y)
  · simp only [lgv, resetF, hi, ite_true]
    exact D.toSignedValuedData.lg_lg _
  · simp only [lgv, resetF, hi, ite_false]

theorem resetF_mem_hullPolydisc (X : Set (Fin N → M)) (y : Fin N → M) :
    D.resetF X y ∈ D.hullPolydisc X y := by
  refine ⟨lgv_resetF X y, fun i hi => ?_⟩
  simp only [resetF, hi, ite_true]

theorem resetF_of_mem_rvHull {X : Set (Fin N → M)} {y : Fin N → M} (hy : y ∈ D.rvHull X) :
    D.resetF X y = y := by
  obtain ⟨x, -, hl, hfr⟩ := hy
  funext i
  by_cases hi : i ∈ D.frozen X (D.lgv y)
  · simp only [resetF, hi, ite_true]
    rw [hl] at hi ⊢
    exact (hfr i hi).symm
  · simp only [resetF, hi, ite_false]

theorem tkFunV_resetF {X : Set (Fin N → M)} (hX : D.TKDef S X) : D.TKFunV S (D.resetF X) := by
  refine tkFunV_of_coords fun j => ?_
  have hid : D.TKFunV S fun y : Fin N → M => y := tkFunV_of_coords fun i => tkFun1_var i
  have hF := tkDef_mem_frozen hX j hid.lgv
  have h : D.TKFun1 S fun y : Fin N → M =>
      if y ∈ {u : Fin N → M | j ∈ D.frozen X (D.lgv u)} then D.lg (y j) else y j := by
    let _ := D.toLTKStructure
    exact DefFun1.ite hF (tkFun1_var j).lg (tkFun1_var j)
  exact h.congr fun y => rfl

/-! ### The glued focus -/

theorem exists_first {m : ℕ} {p : Fin m → Prop} (h : ∃ i, p i) :
    ∃ i, p i ∧ ∀ j, j < i → ¬ p j := by
  let q : ℕ → Prop := fun n => ∃ hn : n < m, p ⟨n, hn⟩
  have hq : ∃ n, q n := let ⟨i, hi⟩ := h; ⟨i, i.2, hi⟩
  obtain ⟨hlt, hp⟩ := Nat.find_spec hq
  refine ⟨⟨Nat.find hq, hlt⟩, hp, fun j hj hpj => ?_⟩
  exact Nat.find_min hq (show (j : ℕ) < Nat.find hq from hj) ⟨j.2, hpj⟩

variable (D) in
/-- The relation of the glued focus: the value of the first local focus that works, at the point
with its frozen coordinates reset. -/
@[expose] def hullRel (X : Set (Fin N → M)) (c : SComp M N) {m : ℕ}
    (os : Fin m → FocOpt (L := L) S N) : Set (Fin N ⊕ Unit → M) :=
  {u | ∃ i, (os i).Works D X c (u ∘ Sum.inl) ∧
    (∀ j, j < i → ¬ (os j).Works D X c (u ∘ Sum.inl)) ∧
    (os i).rel D (D.lgv (u ∘ Sum.inl)) (D.resetF X (u ∘ Sum.inl)) (u (Sum.inr ()))}

variable (D) in
/-- The glued focus (`0` where no local focus works). -/
@[expose] noncomputable def hullG (X : Set (Fin N → M)) (c : SComp M N) {m : ℕ}
    (os : Fin m → FocOpt (L := L) S N) (y : Fin N → M) : M :=
  if h : ∃! v, Sum.elim y (fun _ => v) ∈ D.hullRel X c os then h.exists.choose else 0

theorem hullG_spec {X : Set (Fin N → M)} {c : SComp M N} {m : ℕ}
    {os : Fin m → FocOpt (L := L) S N} {y : Fin N → M} (h : ∃ i, (os i).Works D X c y) :
    ∃ i, (os i).Works D X c y ∧ (∀ j, j < i → ¬ (os j).Works D X c y) ∧
      (os i).rel D (D.lgv y) (D.resetF X y) (D.hullG X c os y) := by
  obtain ⟨i, hi, hmin⟩ := exists_first h
  obtain ⟨v₀, hv₀, huniq⟩ := hi.1 _ (resetF_mem_hullPolydisc X y)
  have hiff : ∀ v, Sum.elim y (fun _ => v) ∈ D.hullRel X c os ↔
      (os i).rel D (D.lgv y) (D.resetF X y) v := by
    intro v
    simp only [hullRel, Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_inr]
    constructor
    · rintro ⟨i', hw', hmin', hr⟩
      have : i' = i := by
        rcases lt_trichotomy i' i with hlt | heq | hgt
        · exact absurd hw' (hmin i' hlt)
        · exact heq
        · exact absurd hi (hmin' i hgt)
      subst this
      exact hr
    · intro hr
      exact ⟨i, hi, hmin, hr⟩
  have hex : ∃! v, Sum.elim y (fun _ => v) ∈ D.hullRel X c os :=
    ⟨v₀, (hiff v₀).mpr hv₀, fun v hv => huniq v ((hiff v).mp hv)⟩
  refine ⟨i, hi, hmin, ?_⟩
  have : D.hullG X c os y = hex.exists.choose := by
    simp only [hullG]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
  rw [this]
  exact (hiff _).mp hex.exists.choose_spec

theorem hullG_of_not {X : Set (Fin N → M)} {c : SComp M N} {m : ℕ}
    {os : Fin m → FocOpt (L := L) S N} {y : Fin N → M} (h : ¬ ∃ i, (os i).Works D X c y) :
    D.hullG X c os y = 0 := by
  have hn : ¬ ∃! v, Sum.elim y (fun _ => v) ∈ D.hullRel X c os := by
    rintro ⟨v, ⟨i, hi, -⟩, -⟩
    simp only [Sum.elim_comp_inl] at hi
    exact h ⟨i, hi⟩
  simp only [hullG]
  rw [dite_eq_right_of_eq_false (eq_false hn)]

/-- The glued focus depends only on the `lg`-data and on the point with its frozen coordinates
reset, outside the targeted coordinate. -/
theorem hullG_congr {X : Set (Fin N → M)} {c : SComp M N} {m : ℕ}
    {os : Fin m → FocOpt (L := L) S N} {y y' : Fin N → M} (hl : D.lgv y = D.lgv y')
    (hr : ∀ j, j ≠ c.coord → D.resetF X y j = D.resetF X y' j) :
    D.hullG X c os y = D.hullG X c os y' := by
  have hw : ∀ i, (os i).Works D X c y ↔ (os i).Works D X c y' := fun i =>
    (os i).works_congr X c hl
  by_cases h : ∃ i, (os i).Works D X c y
  · obtain ⟨i, hi, hmin, hr1⟩ := hullG_spec h
    obtain ⟨i', hi', hmin', hr2⟩ := hullG_spec (os := os) ((exists_congr hw).mp h)
    have hii : i' = i := by
      rcases lt_trichotomy i' i with hlt | heq | hgt
      · exact absurd ((hw i').mpr hi') (hmin i' hlt)
      · exact heq
      · exact absurd ((hw i).mp hi) (hmin' i hgt)
    subst hii
    rw [← hl] at hr2
    have hm' : D.resetF X y' ∈ D.hullPolydisc X y := by
      rw [hullPolydisc_congr X hl]; exact resetF_mem_hullPolydisc X y'
    exact hi.2.2.2 _ (resetF_mem_hullPolydisc X y) _ hm' hr _ _ hr1 hr2
  · rw [hullG_of_not h, hullG_of_not (fun h' => h ((exists_congr hw).mpr h'))]

theorem tkDef_hullRel (hS : TKClosed D S) {X : Set (Fin N → M)} (hX : D.TKDef S X)
    {c : SComp M N} (hfoc : D.TKFun1 S c.focus) {m : ℕ} (os : Fin m → FocOpt (L := L) S N) :
    D.TKDef S (D.hullRel X c os) := by
  have hz : D.TKFunV S fun u : Fin N ⊕ Unit → M => u ∘ Sum.inl := tkFunV_comp_map _
  have hW : ∀ i, D.TKDef S {u : Fin N ⊕ Unit → M | (os i).Works D X c (u ∘ Sum.inl)} :=
    fun i => hz.preimage (tkDef_works hS (os i) hX hfoc)
  have hR : ∀ i, D.TKDef S {u : Fin N ⊕ Unit → M |
      (os i).rel D (D.lgv (u ∘ Sum.inl)) (D.resetF X (u ∘ Sum.inl)) (u (Sum.inr ()))} :=
    fun i => tkDef_focRel hS (os i) hz (hz.comp (tkFunV_resetF hX)) (tkFun1_var _)
  have hmin : ∀ i : Fin m, D.TKDef S {u : Fin N ⊕ Unit → M |
      ∀ j, j < i → ¬ (os j).Works D X c (u ∘ Sum.inl)} := by
    intro i
    have h : D.TKDef S (⋂ j, {u : Fin N ⊕ Unit → M |
        j < i → ¬ (os j).Works D X c (u ∘ Sum.inl)}) := by
      refine tkDef_iInter fun j => ?_
      by_cases hj : j < i
      · exact (hW j).compl.congr (by ext u; simp [hj])
      · exact (tkDef_univ (D := D)).congr (by ext u; simp [hj])
    refine h.congr ?_
    ext u
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  have hU : D.TKDef S (⋂ i, {u : Fin N ⊕ Unit → M | ¬ ((os i).Works D X c (u ∘ Sum.inl) ∧
      (∀ j, j < i → ¬ (os j).Works D X c (u ∘ Sum.inl)) ∧
      (os i).rel D (D.lgv (u ∘ Sum.inl)) (D.resetF X (u ∘ Sum.inl)) (u (Sum.inr ())))}) :=
    tkDef_iInter fun i => (((hW i).inter ((hmin i).inter (hR i))).compl).congr
      (by ext u; simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq])
  refine hU.compl.congr ?_
  ext u
  simp only [Set.mem_compl_iff, Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_not, hullRel]

theorem tkFun1_hullG (hS : TKClosed D S) {X : Set (Fin N → M)} (hX : D.TKDef S X)
    {c : SComp M N} (hfoc : D.TKFun1 S c.focus) {m : ℕ} (os : Fin m → FocOpt (L := L) S N) :
    D.TKFun1 S (D.hullG X c os) := by
  have hR := tkDef_hullRel hS hX hfoc os
  have h0 : D.TKFun1 S fun _ : Fin N → M => (0 : M) := tkFun1_zero'
  let _ := D.toLTKStructure
  exact defFun1_uniqueOrZero hR h0

/-! ### The corrected extension of one component -/

variable (D) in
/-- **The corrected extension of a component.** Its locus is the union of the polydiscs with the
`lg`-data of the polydiscs of `RVH(X)` in the locus of `c`; its focus is the glued local focus at
the point with its slot set to `0` and its frozen coordinates reset. -/
@[expose] noncomputable def hullComp (X : Set (Fin N → M)) (c : SComp M N) {m : ℕ}
    (os : Fin m → FocOpt (L := L) S N) : SComp M N :=
  ⟨c.coord, c.slot, {z | ∃ x ∈ c.locus, x ∈ D.rvHull X ∧ D.lgv z = D.lgv x},
    fun z => D.hullG X c os (Function.update z c.slot 0)⟩


section HullComp

variable {X : Set (Fin N → M)} {c : SComp M N} {m : ℕ} {os : Fin m → FocOpt (L := L) S N}

theorem eq_zero_of_mem_rvHull {Y : Set (Fin N → M)} {s : Fin N} (hY : ∀ y ∈ Y, y s = 0)
    {z : Fin N → M} (hz : z ∈ D.rvHull Y) : z s = 0 := by
  obtain ⟨y, hy, -, hfr⟩ := hz
  have hs : s ∈ D.frozen Y (D.lgv y) := fun y' hy' _ => by
    simp only [lgv, hY y' hy', hY y hy, D.lg_zero]
  rw [hfr s hs]
  simp only [lgv, hY y hy, D.lg_zero]

theorem mem_hullPolydisc_of_mem_rvHull {z x : Fin N → M} (hz : z ∈ D.rvHull X)
    (hl : D.lgv z = D.lgv x) : z ∈ D.hullPolydisc X x := by
  obtain ⟨x₀, -, hl₀, hfr⟩ := hz
  refine ⟨hl, fun i hi => ?_⟩
  rw [← hl, hl₀] at hi ⊢
  exact hfr i hi

/-- On `RVH(X)`, the corrected locus is the locus of `c`. -/
theorem mem_hullComp_locus_iff (hc : D.GeoComp X c) {z : Fin N → M} (hz : z ∈ D.rvHull X) :
    z ∈ (D.hullComp X c os).locus ↔ z ∈ c.locus := by
  constructor
  · rintro ⟨x, hxL, hxH, hl⟩
    exact hc.locus_sat x hxL hxH (mem_hullPolydisc_of_mem_rvHull hz hl)
  · intro hzL
    exact ⟨z, hzL, hz, rfl⟩

/-- The value of the corrected focus at a point of its locus with slot `0`. -/
theorem hullComp_focus_spec (hc : D.GeoComp X c)
    (hcov : ∀ z ∈ c.locus, z ∈ D.rvHull X → ∃ i, (os i).Works D X c z) {z : Fin N → M}
    (hz : z ∈ (D.hullComp X c os).locus) (hz0 : z c.slot = 0) :
    (∃ i, (os i).Works D X c z ∧ (∀ j, j < i → ¬ (os j).Works D X c z) ∧
      (os i).rel D (D.lgv z) (D.resetF X z) ((D.hullComp X c os).focus z)) ∧
    D.lg ((D.hullComp X c os).focus z) = D.lg (z c.coord) := by
  obtain ⟨x, hxL, hxH, hl⟩ := hz
  have hupd : Function.update z c.slot 0 = z := by
    rw [← hz0]; exact Function.update_eq_self _ _
  have hfoc : (D.hullComp X c os).focus z = D.hullG X c os z := by
    show D.hullG X c os (Function.update z c.slot 0) = _
    rw [hupd]
  have hwk : ∃ i, (os i).Works D X c z :=
    (hcov x hxL hxH).imp fun i hi => ((os i).works_congr X c hl).mpr hi
  obtain ⟨i, hi, hmin, hr⟩ := hullG_spec hwk
  rw [hfoc]
  refine ⟨⟨i, hi, hmin, hr⟩, ?_⟩
  rw [hi.2.2.1 _ (resetF_mem_hullPolydisc X z) _ hr]
  have hcf : c.coord ∉ D.frozen X (D.lgv z) := by
    rw [hl]; exact hc.not_frozen x hxL hxH
  simp only [resetF, hcf, ite_false]

/-- The corrected focus ignores the slot and depends only on the other coordinates and on `lg` of
the targeted one. -/
theorem hullComp_focus_dep {z z' : Fin N → M}
    (hzz : ∀ j, j ≠ c.coord → j ≠ c.slot → z j = z' j) (hlg : D.lg (z c.coord) = D.lg (z' c.coord)) :
    (D.hullComp X c os).focus z = (D.hullComp X c os).focus z' := by
  show D.hullG X c os (Function.update z c.slot 0) = D.hullG X c os (Function.update z' c.slot 0)
  have hl : D.lgv (Function.update z c.slot 0) = D.lgv (Function.update z' c.slot 0) := by
    funext j
    by_cases hjs : j = c.slot
    · subst hjs; simp [lgv]
    · by_cases hjc : j = c.coord
      · subst hjc; simp [lgv, Function.update_of_ne hjs, hlg]
      · simp [lgv, Function.update_of_ne hjs, hzz j hjc hjs]
  refine hullG_congr hl fun j hjc => ?_
  simp only [resetF, hl]
  split_ifs
  · rfl
  · by_cases hjs : j = c.slot
    · subst hjs; simp
    · simp [Function.update_of_ne hjs, hzz j hjc hjs]

/-- **The corrected focus is the focus after resetting the frozen coordinates**: on points with
slot `0`, it depends only on the `lg`-data and the coordinates that are not frozen in `X`. -/
theorem hullComp_focus_congr {z z' : Fin N → M} (hz : z c.slot = 0) (hz' : z' c.slot = 0)
    (hl : D.lgv z = D.lgv z') (h : ∀ j, j ∉ D.frozen X (D.lgv z) → z j = z' j) :
    (D.hullComp X c os).focus z = (D.hullComp X c os).focus z' := by
  show D.hullG X c os (Function.update z c.slot 0) = D.hullG X c os (Function.update z' c.slot 0)
  have e : Function.update z c.slot 0 = z := by rw [← hz]; exact Function.update_eq_self _ _
  have e' : Function.update z' c.slot 0 = z' := by rw [← hz']; exact Function.update_eq_self _ _
  rw [e, e']
  refine hullG_congr hl fun j _ => ?_
  simp only [resetF, ← hl]
  split_ifs with hj
  · rfl
  · exact h j hj

/-- **The corrected extension agrees with `c` on `X`.** -/
theorem hullComp_eq (hc : D.GeoComp X c)
    (hcov : ∀ z ∈ c.locus, z ∈ D.rvHull X → ∃ i, (os i).Works D X c z) {x : Fin N → M}
    (hx : x ∈ X) : D.compFun (D.hullComp X c os) x = D.compFun c x := by
  have hxH : x ∈ D.rvHull X := D.subset_rvHull X hx
  have hiff := mem_hullComp_locus_iff (os := os) hc hxH
  by_cases hxL : x ∈ c.locus
  · have hx' : x ∈ (D.hullComp X c os).locus := hiff.mpr hxL
    obtain ⟨⟨i, hi, -, hr⟩, -⟩ := hullComp_focus_spec hc hcov hx' (hc.slot_zero x hx)
    rw [resetF_of_mem_rvHull hxH] at hr
    have hf : (D.hullComp X c os).focus x = c.focus x :=
      (hi.1 x (mem_hullPolydisc_self hx)).unique hr (hi.2.1 x (mem_hullPolydisc_self hx) hx)
    simp only [compFun, hx', hxL, hf, ite_true]
    rfl
  · have hx' : x ∉ (D.hullComp X c os).locus := fun h => hxL (hiff.mp h)
    simp only [compFun, hx', hxL, ite_false]
    rfl

/-- The corrected extension does not change a coordinate that is `0` on `X`, other than its slot. -/
theorem hullComp_apply_of_zero (hc : D.GeoComp X c) {s : Fin N} (hs : s ≠ c.slot)
    (hX0 : ∀ x ∈ X, x s = 0) (y : Fin N → M) : D.compFun (D.hullComp X c os) y s = y s := by
  by_cases hsc : s = c.coord
  · subst hsc
    have hy : y ∉ (D.hullComp X c os).locus := by
      rintro ⟨x, hxL, hxH, -⟩
      apply hc.not_frozen x hxL hxH
      intro x' hx' _
      simp only [lgv, hX0 x' hx', eq_zero_of_mem_rvHull hX0 hxH, D.lg_zero]
    exact compFun_coord_of_not_mem (D.hullComp X c os) hc.slot_ne hy
  · exact compFun_of_ne (D.hullComp X c os) y hsc hs

/-- **The image of the `RV`-hull contains the `RV`-hull of the image.** -/
theorem rvHull_image_subset (hc : D.GeoComp X c)
    (hcov : ∀ z ∈ c.locus, z ∈ D.rvHull X → ∃ i, (os i).Works D X c z) :
    D.rvHull (D.compFun c '' X) ⊆ D.compFun (D.hullComp X c os) '' D.rvHull X := by
  rintro z ⟨_, ⟨x, hx, rfl⟩, hl, hfr⟩
  set c' := D.hullComp X c os with hc'def
  have hsc := hc.slot_ne
  have hx0 : x c.slot = 0 := hc.slot_zero x hx
  -- the coordinates of `z`
  have f1 : ∀ i, i ≠ c.coord → i ≠ c.slot → D.lg (z i) = D.lg (x i) := by
    intro i hic his
    have := congrFun hl i
    simp only [lgv, compFun_of_ne c x hic his] at this
    exact this
  have hsfr : c.slot ∈ D.frozen (D.compFun c '' X) (D.lgv (D.compFun c x)) := by
    rintro _ ⟨x', -, rfl⟩ hl'
    have := congrFun hl' c.slot
    simp only [lgv, compFun_slot, D.toSignedValuedData.lg_lg] at this
    simp only [lgv, compFun_slot, D.toSignedValuedData.lg_lg, this]
  have f2 : z c.slot = D.lg (x c.coord) := by
    rw [hfr c.slot hsfr]
    simp only [lgv, compFun_slot, D.toSignedValuedData.lg_lg]
  have f3 : D.lg (z c.coord) = D.lg (D.compFun c x c.coord) := congrFun hl c.coord
  have f4 : ∀ i ∈ D.frozen X (D.lgv x), i ≠ c.slot → z i = D.lgv x i := by
    intro i hi his
    rw [hfr i (hc.frozen_image hx hi)]
    by_cases hic : i = c.coord
    · subst hic
      have hxL : x ∉ c.locus := fun hxL => hc.not_frozen x hxL (D.subset_rvHull X hx) hi
      simp only [lgv, compFun_coord_of_not_mem c hsc hxL]
    · simp only [lgv, compFun_of_ne c x hic his]
  by_cases hxL : x ∈ c.locus
  · have hxH : x ∈ D.rvHull X := D.subset_rvHull X hx
    have hcf : c.coord ∉ D.frozen X (D.lgv x) := hc.not_frozen x hxL hxH
    have hx0' : x c.coord ≠ 0 := by
      intro h0
      apply hcf
      intro x' _ hl'
      have := congrFun hl' c.coord
      simp only [lgv, h0, D.lg_zero] at this ⊢
      rw [D.toSignedValuedData.lg_eq_zero_iff.mp this]
    -- a point with the right `lg`-data, and the value of the focus there
    set y₁ := Function.update (Function.update z c.slot 0) c.coord (x c.coord) with hy₁def
    have hy₁l : D.lgv y₁ = D.lgv x := by
      funext i
      by_cases hic : i = c.coord
      · subst hic; simp [y₁, lgv]
      · by_cases his : i = c.slot
        · subst his; simp [y₁, lgv, Function.update_of_ne hic, hx0, D.lg_zero]
        · simp [y₁, lgv, Function.update_of_ne hic, Function.update_of_ne his, f1 i hic his]
    have hy₁0 : y₁ c.slot = 0 := by simp [y₁, Function.update_of_ne hsc]
    have hy₁L : y₁ ∈ c'.locus := ⟨x, hxL, hxH, hy₁l⟩
    set φ := c'.focus y₁ with hφdef
    have hφ : D.lg φ = D.lg (x c.coord) := by
      rw [(hullComp_focus_spec hc hcov hy₁L hy₁0).2]
      simp [y₁]
    have hφ0 : φ ≠ 0 := by
      intro h0
      rw [h0, D.lg_zero] at hφ
      exact hx0' (D.toSignedValuedData.lg_eq_zero_iff.mp hφ.symm)
    have hzc : |D.vv (z c.coord)| < |D.vv φ| := by
      rw [abs_vv_eq_of_lg_eq f3, abs_vv_eq_of_lg_eq hφ, compFun_coord_of_mem c hsc hxL]
      exact abs_vv_sub_focus_lt hx0' (hc.focus_mem x hxL hxH)
    have hlgy : D.lg (z c.coord + φ) = D.lg (x c.coord) :=
      ((D.toSignedValuedData.lg_add_eq_iff hφ0).mpr hzc).trans hφ
    set y := Function.update y₁ c.coord (z c.coord + φ) with hydef
    have hyl : D.lgv y = D.lgv x := by
      funext i
      by_cases hic : i = c.coord
      · subst hic; simp [y, lgv, hlgy]
      · have := congrFun hy₁l i
        simp only [lgv] at this
        simp [y, lgv, Function.update_of_ne hic, this]
    have hyH : y ∈ D.rvHull X := by
      refine ⟨x, hx, hyl, fun i hi => ?_⟩
      have hic : i ≠ c.coord := fun h => hcf (h ▸ hi)
      by_cases his : i = c.slot
      · subst his; simp [y, y₁, Function.update_of_ne hsc, lgv, hx0, D.lg_zero]
      · simp only [y, y₁, Function.update_of_ne hic, Function.update_of_ne his]
        exact f4 i hi his
    have hyL : y ∈ c'.locus := ⟨x, hxL, hxH, hyl⟩
    have hfy : c'.focus y = φ := by
      refine hullComp_focus_dep (fun j hjc _ => ?_) ?_
      · simp [y, Function.update_of_ne hjc]
      · simp [y, y₁, hlgy]
    refine ⟨y, hyH, funext fun i => ?_⟩
    by_cases his : i = c.slot
    · subst his
      have hs : D.compFun c' y c.slot = D.lg (y c.coord) := compFun_slot c' y
      rw [hs, f2]
      simp [y, hlgy]
    · by_cases hic : i = c.coord
      · subst hic
        have hcc : D.compFun c' y c.coord = y c.coord - c'.focus y :=
          compFun_coord_of_mem c' hsc hyL
        rw [hcc, hfy]
        simp [y]
      · rw [compFun_of_ne c' y hic his]
        simp [y, y₁, Function.update_of_ne hic, Function.update_of_ne his]
  · -- `x` is not in the locus
    set y := Function.update z c.slot 0 with hydef
    have hcx : D.compFun c x c.coord = x c.coord := compFun_coord_of_not_mem c hsc hxL
    have hyl : D.lgv y = D.lgv x := by
      funext i
      by_cases his : i = c.slot
      · subst his; simp [y, lgv, hx0, D.lg_zero]
      · by_cases hic : i = c.coord
        · subst hic; simp [y, lgv, Function.update_of_ne his, f3, hcx]
        · simp [y, lgv, Function.update_of_ne his, f1 i hic his]
    have hyH : y ∈ D.rvHull X := by
      refine ⟨x, hx, hyl, fun i hi => ?_⟩
      by_cases his : i = c.slot
      · subst his; simp [y, lgv, hx0, D.lg_zero]
      · simp only [y, Function.update_of_ne his]
        exact f4 i hi his
    have hyL : y ∉ c'.locus := by
      rintro ⟨x'', hL, hH, hl''⟩
      exact hxL (hc.locus_sat x'' hL hH
        (mem_hullPolydisc_of_mem_rvHull (D.subset_rvHull X hx) (hyl.symm.trans hl'')))
    refine ⟨y, hyH, funext fun i => ?_⟩
    by_cases his : i = c.slot
    · subst his
      have hs : D.compFun c' y c.slot = D.lg (y c.coord) := compFun_slot c' y
      rw [hs, f2]
      simp only [y, Function.update_of_ne hsc.symm]
      rw [f3, hcx]
    · by_cases hic : i = c.coord
      · subst hic
        have hcc : D.compFun c' y c.coord = y c.coord := compFun_coord_of_not_mem c' hsc hyL
        rw [hcc]
        simp [y, Function.update_of_ne his]
      · rw [compFun_of_ne c' y hic his]
        simp [y, Function.update_of_ne his]

/-- **The corrected extension is a component valid on any `Y ⊇ X` on which its slot is `0`.** -/
theorem isComp_hullComp (hS : TKClosed D S) (hc : D.IsComp S X c) (hX : D.TKDef S X)
    (hcov : ∀ z ∈ c.locus, z ∈ D.rvHull X → ∃ i, (os i).Works D X c z) {Y : Set (Fin N → M)}
    (hY0 : ∀ y ∈ Y, y c.slot = 0) (hXY : X ⊆ Y) : D.IsComp S Y (D.hullComp X c os) := by
  have hg := hc.toGeoComp
  have hfoc : D.TKFun1 S c.focus := tkFun1_of_graph hc.def_focus
  have hmem : ∀ z ∈ (D.hullComp X c os).locus, z ∈ D.rvHull Y →
      D.lg ((D.hullComp X c os).focus z) = D.lg (z c.coord) := fun z hz hzY =>
    (hullComp_focus_spec hg hcov hz (eq_zero_of_mem_rvHull hY0 hzY)).2
  refine ⟨⟨hg.slot_ne, hY0, fun z hz _ y hy => ?_, fun z hz _ hfr => ?_,
    fun z z' hzz hlg => hullComp_focus_dep hzz hlg, hmem⟩, ?_, ?_, ?_⟩
  · obtain ⟨x, hxL, hxH, hl⟩ := hz
    exact ⟨x, hxL, hxH, hy.1.trans hl⟩
  · obtain ⟨x, hxL, hxH, hl⟩ := hz
    apply hg.not_frozen x hxL hxH
    rw [← hl]
    exact frozen_subset_of_fiber (fun y hy _ => hXY hy) hfr
  · -- the locus is definable
    have h1 : D.TKDef S {v : Fin N ⊕ Fin N → M | v ∘ Sum.inr ∈ c.locus} :=
      (tkFunV_comp_map Sum.inr).preimage hc.def_locus
    have h2 : D.TKDef S {v : Fin N ⊕ Fin N → M | v ∘ Sum.inr ∈ D.rvHull X} :=
      (tkFunV_comp_map Sum.inr).preimage (tkDef_rvHull hX)
    have h3 := tkDef_lgv_eq (D := D) (P := S) (tkFunV_comp_map (Sum.inl : Fin N → Fin N ⊕ Fin N))
      (tkFunV_comp_map (Sum.inr : Fin N → Fin N ⊕ Fin N))
    refine (tkDef_exists (R := fun z x => x ∈ c.locus ∧ x ∈ D.rvHull X ∧ D.lgv z = D.lgv x)
      (h1.inter (h2.inter h3))).congr ?_
    ext z
    simp only [Set.mem_ofPred_eq]
    rfl
  · -- the focus is definable
    have hupd : D.TKFunV S fun z : Fin N → M => Function.update z c.slot 0 := by
      refine tkFunV_of_coords fun j => ?_
      by_cases hj : j = c.slot
      · subst hj; exact (tkFun1_zero' (D := D)).congr fun z => by simp
      · exact (tkFun1_var j).congr fun z => by simp [Function.update_of_ne hj]
    exact tkDef_graph (TKFun1.comp_vecV hupd (tkFun1_hullG hS hX hfoc os))
  · -- the local condition
    intro z hz hzY
    set w := D.lgv z with hwdef
    obtain ⟨x, hxL, hxH, hl⟩ := hz
    have hz' : z ∈ (D.hullComp X c os).locus := ⟨x, hxL, hxH, hl⟩
    obtain ⟨⟨i₀, hi₀, hmin₀, -⟩, -⟩ := hullComp_focus_spec hg hcov hz' (eq_zero_of_mem_rvHull hY0 hzY)
    -- on the polydisc, the focus is the function given by `os i₀` at the reset point
    have hval : ∀ y ∈ D.hullPolydisc Y z, ∀ v, (D.hullComp X c os).focus y = v ↔
        (os i₀).rel D w (fun j => if j ∈ D.frozen X w then w j else y j) v := by
      intro y hy v
      have hyY : y ∈ D.rvHull Y := mem_rvHull_of_mem_hullPolydisc hzY hy
      have hyL : y ∈ (D.hullComp X c os).locus := ⟨x, hxL, hxH, hy.1.trans hl⟩
      obtain ⟨⟨i, hi, hmin, hr⟩, -⟩ := hullComp_focus_spec hg hcov hyL (eq_zero_of_mem_rvHull hY0 hyY)
      have hw : ∀ j, (os j).Works D X c y ↔ (os j).Works D X c z := fun j =>
        (os j).works_congr X c hy.1
      have hii : i = i₀ := by
        rcases lt_trichotomy i i₀ with hlt | heq | hgt
        · exact absurd ((hw i).mp hi) (hmin₀ i hlt)
        · exact heq
        · exact absurd ((hw i₀).mpr hi₀) (hmin i₀ hgt)
      subst hii
      have hreset : D.resetF X y = fun j => if j ∈ D.frozen X w then w j else y j := by
        funext j; simp only [resetF, hy.1, w]
      rw [hreset, hy.1] at hr
      have hmemP : (fun j => if j ∈ D.frozen X w then w j else y j) ∈ D.hullPolydisc X z := by
        rw [← hreset, hullPolydisc_congr X hy.1.symm]
        exact resetF_mem_hullPolydisc X y
      obtain ⟨v₀, -, huniq⟩ := hi₀.1 _ hmemP
      constructor
      · rintro rfl; exact hr
      · intro hv
        exact (huniq _ hr).trans (huniq _ hv).symm
    refine ⟨(D.hullComp X c os).focus, fun _ _ => rfl, fun y hy => hmem y ⟨x, hxL, hxH, hy.1.trans hl⟩
      (mem_rvHull_of_mem_hullPolydisc hzY hy),
      fun y hy y' hy' hyy => hullComp_focus_dep (fun j hjc _ => hyy j hjc) (by
        have := congrFun (hy.1.trans hy'.1.symm) c.coord
        simpa [lgv] using this), ?_⟩
    have hp : ∀ j, Recipe.val D w ((os i₀).R j) ∈ S ∪ D.KΔof S w := fun j => Recipe.val_mem w _
    have hΦ := cdefOn_formula (D := D) (os i₀).φ (fun j => Recipe.val D w ((os i₀).R j)) hp
    have hKw : ∀ j, w j ∈ S ∪ D.KΔof S w := fun j => Or.inr (mem_KΔof (D.lgv_mem_KΔ z) j)
    have hH : D.CFunV (S ∪ D.KΔof S w) fun v : Fin (N + 1) → M =>
        (Fin.snoc (fun j => if j ∈ D.frozen X w then w j else Fin.init v j) (v (Fin.last N)) :
          Fin (N + 1) → M) := by
      refine cFunV_of_coords fun q => ?_
      refine Fin.lastCases ?_ (fun j => ?_) q
      · exact (cFun1_var (Fin.last N)).congr fun v => by simp
      · by_cases hj : j ∈ D.frozen X w
        · exact (cFun1_const (hKw j)).congr fun v => by simp [hj]
        · exact (cFun1_var (Fin.castSucc j)).congr fun v => by simp [hj, Fin.init]
    have hP := cDefOn_hullPolydisc (A := Y) hKw Fin.castSucc
    refine (hP.inter (CFunV.preimage' hH hΦ)).congr ?_
    ext v
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, ((hval _ h1 _).mpr h2).symm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (hval _ h1 _).mp h2.symm⟩

end HullComp

/-! ### Compactness: finitely many local foci -/

/-- By compactness, finitely many local foci with recipe parameters cover the polydiscs of
`RVH(X)` in the locus of a component valid on `X`. -/
theorem exists_focOpts (hS : TKClosed D S) {κ : Cardinal.{u}}
    (hsat : letI := D.toLTKStructure; SaturatedExtension.IsSat (L := LTK L) M κ)
    (hSκ : Cardinal.mk S < κ) {X : Set (Fin N → M)} (hX : D.TKDef S X) {c : SComp M N}
    (hc : D.IsComp S X c) :
    ∃ (m : ℕ) (os : Fin m → FocOpt (L := L) S N),
      ∀ z ∈ c.locus, z ∈ D.rvHull X → ∃ i, (os i).Works D X c z := by
  have hfoc : D.TKFun1 S c.focus := tkFun1_of_graph hc.def_focus
  have hC : D.TKDef S {z | z ∈ c.locus ∧ z ∈ D.rvHull X} := hc.def_locus.inter (tkDef_rvHull hX)
  have hV : ∀ o : FocOpt (L := L) S N, D.TKDef S {z | o.Works D X c z} := fun o =>
    tkDef_works hS o hX hfoc
  have hcov : {z | z ∈ c.locus ∧ z ∈ D.rvHull X} ⊆ ⋃ o : FocOpt (L := L) S N,
      {z | o.Works D X c z} := by
    rintro z ⟨hzL, hzH⟩
    obtain ⟨μ, h1, h2, h3, hdef⟩ := hc.local_def z hzL hzH
    obtain ⟨K, p, hp, φ, hG⟩ := cdefOn_iff_exists_params.mp hdef
    choose R hR using fun j => exists_recipe (L := L) (D := D) (D.lgv z) (hp j)
    let o : FocOpt (L := L) S N := ⟨K, R, φ⟩
    have hrel : ∀ y v, o.rel D (D.lgv z) y v ↔ y ∈ D.hullPolydisc X z ∧ v = μ y := by
      intro y v
      have hpar : (fun j => Recipe.val D (D.lgv z) (R j)) = p := funext fun j => (hR j).symm
      have := Set.ext_iff.mp hG (Fin.snoc y v)
      simp only [Set.mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] at this
      show (letI := convexStructure D.valuationSubring L;
        φ.Realize (Sum.elim (fun j => Recipe.val D (D.lgv z) (R j)) (Fin.snoc y v))) ↔ _
      rw [hpar]
      exact this.symm
    refine Set.mem_iUnion.mpr ⟨o, fun y hy => ⟨μ y, (hrel y _).mpr ⟨hy, rfl⟩,
      fun v hv => ((hrel y v).mp hv).2⟩, fun y hy hyX => (hrel y _).mpr ⟨hy, (h1 y ⟨hy, hyX⟩).symm⟩,
      fun y hy v hv => ?_, fun y hy y' hy' hyy v v' hv hv' => ?_⟩
    · rw [((hrel y v).mp hv).2]; exact h2 y hy
    · rw [((hrel y v).mp hv).2, ((hrel y' v').mp hv').2]; exact h3 y hy y' hy' hyy
  obtain ⟨s, hs⟩ := (letI := D.toLTKStructure; exists_finite_subcover hsat hSκ hC hV hcov)
  let e := s.equivFin
  refine ⟨s.card, fun j => (e.symm j).1, fun z hzL hzH => ?_⟩
  have := hs ⟨hzL, hzH⟩
  simp only [Set.mem_iUnion] at this
  obtain ⟨o, ho, hw⟩ := this
  refine ⟨e ⟨o, ho⟩, ?_⟩
  show ((e.symm (e ⟨o, ho⟩)).1).Works D X c z
  rw [_root_.Equiv.symm_apply_apply]
  exact hw

/-! ### The chain -/

variable (D) in
/-- `cs'` is a corrected extension of `cs` on `X` (Remark 3.3 (2), corrected): component by
component, the same targeted coordinate and slot; the locus is the union of the polydiscs with the
`lg`-data of the polydiscs of `RVH(X_k)` in the locus of the `k`-th component, `X_k` the image of
`X` under the earlier components; and the focus, on points with slot `0`, depends only on the
`lg`-data and the coordinates not frozen in `X_k`, that is, it is a focus on the polydisc of
`RVH(X_k)` after resetting the frozen coordinates. -/
@[expose] def HullExt : Set (Fin N → M) → List (SComp M N) → List (SComp M N) → Prop
  | _, [], [] => True
  | X, c :: cs, c' :: cs' => c'.coord = c.coord ∧ c'.slot = c.slot ∧
      c'.locus = {z | ∃ x ∈ c.locus, x ∈ D.rvHull X ∧ D.lgv z = D.lgv x} ∧
      (∀ z z', z c.slot = 0 → z' c.slot = 0 → D.lgv z = D.lgv z' →
        (∀ j, j ∉ D.frozen X (D.lgv z) → z j = z' j) → c'.focus z = c'.focus z') ∧
      HullExt (D.compFun c '' X) cs cs'
  | _, _, _ => False

theorem HullExt.length_eq : ∀ {X : Set (Fin N → M)} {cs cs' : List (SComp M N)},
    D.HullExt X cs cs' → cs'.length = cs.length
  | _, [], [], _ => rfl
  | _, _ :: _, _ :: _, ⟨_, _, _, _, h⟩ => by simp [h.length_eq]

theorem HullExt.slot_eq : ∀ {X : Set (Fin N → M)} {cs cs' : List (SComp M N)},
    D.HullExt X cs cs' → ∀ (k : ℕ) (h : k < cs.length) (h' : k < cs'.length),
      cs'[k].slot = cs[k].slot
  | _, [], [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _, _ :: _, _ :: _, ⟨_, hs, _, _, _⟩, 0, _, _ => hs
  | _, _ :: _, _ :: _, ⟨_, _, _, _, h⟩, k + 1, hk, hk' =>
    h.slot_eq k (by simpa using hk) (by simpa using hk')

variable (D) in
/-- Each component of `cs` is the restriction of the corresponding component of `cs'`: component
by component, `cs'` agrees with `cs` on `X_k`, the image of `X` under the earlier components of
`cs`. -/
@[expose] def CompAgree : Set (Fin N → M) → List (SComp M N) → List (SComp M N) → Prop
  | _, [], [] => True
  | X, c :: cs, c' :: cs' => (∀ x ∈ X, D.compFun c' x = D.compFun c x) ∧
      CompAgree (D.compFun c '' X) cs cs'
  | _, _, _ => False

/-- The induction behind Remark 3.3 (2), corrected: from a chain valid on `X`, a corrected
extension valid on any `Y ⊇ RVH(X)` on which the slots are `0`, each component of which restricts
to the corresponding component of the given chain. -/
theorem exists_hullChain (hS : TKClosed D S) {κ : Cardinal.{u}}
    (hsat : letI := D.toLTKStructure; SaturatedExtension.IsSat (L := LTK L) M κ)
    (hSκ : Cardinal.mk S < κ) :
    ∀ (cs : List (SComp M N)) (X Y : Set (Fin N → M)), D.Valid S X cs →
      cs.Pairwise (fun c c' => c.slot ≠ c'.slot) → (∀ c ∈ cs, ∀ y ∈ Y, y c.slot = 0) →
      D.rvHull X ⊆ Y → D.TKDef S X →
      ∃ cs', D.HullExt X cs cs' ∧ D.CompAgree X cs cs' ∧ D.Valid S Y cs' ∧
        (∀ x ∈ X, D.chainFun cs' x = D.chainFun cs x) ∧
        D.rvHull (D.chainFun cs '' X) ⊆ D.chainFun cs' '' Y
  | [], X, Y, _, _, _, hXY, _ =>
    ⟨[], trivial, trivial, trivial, fun _ _ => rfl, by simpa only [image_chainFun_nil] using hXY⟩
  | c :: cs, X, Y, ⟨hc, hcs⟩, hpw, h0, hXY, hX => by
    obtain ⟨m, os, hcov⟩ := exists_focOpts hS hsat hSκ hX hc
    have hXY' : X ⊆ Y := (D.subset_rvHull X).trans hXY
    have hY0 : ∀ y ∈ Y, y c.slot = 0 := h0 c List.mem_cons_self
    have hc' : D.IsComp S Y (D.hullComp X c os) := isComp_hullComp hS hc hX hcov hY0 hXY'
    have hX₁ : D.TKDef S (D.compFun c '' X) :=
      (tkFunV_compFun hc.def_locus (tkFun1_of_graph hc.def_focus)).image hX
    obtain ⟨hpw₁, hpw₂⟩ := List.pairwise_cons.mp hpw
    have h0' : ∀ c₂ ∈ cs, ∀ y ∈ D.compFun (D.hullComp X c os) '' Y, y c₂.slot = 0 := by
      rintro c₂ hc₂ _ ⟨y, hy, rfl⟩
      have hX0 : ∀ x ∈ X, x c₂.slot = 0 := fun x hx =>
        h0 c₂ (List.mem_cons_of_mem _ hc₂) x (hXY' hx)
      rw [hullComp_apply_of_zero hc.toGeoComp (Ne.symm (hpw₁ c₂ hc₂)) hX0 y]
      exact h0 c₂ (List.mem_cons_of_mem _ hc₂) y hy
    have hXY₁ : D.rvHull (D.compFun c '' X) ⊆ D.compFun (D.hullComp X c os) '' Y :=
      (rvHull_image_subset hc.toGeoComp hcov).trans (Set.image_mono hXY)
    obtain ⟨cs', hext, hagr, hval, heq, himg⟩ :=
      exists_hullChain hS hsat hSκ cs _ _ hcs hpw₂ h0' hXY₁ hX₁
    refine ⟨D.hullComp X c os :: cs',
      ⟨rfl, rfl, rfl, fun z z' hz hz' hl h => hullComp_focus_congr hz hz' hl h, hext⟩,
      ⟨fun x hx => hullComp_eq hc.toGeoComp hcov hx, hagr⟩, ⟨hc', hval⟩, fun x hx => ?_, ?_⟩
    · rw [chainFun_cons, chainFun_cons, hullComp_eq hc.toGeoComp hcov hx]
      exact heq _ ⟨x, hx, rfl⟩
    · rw [image_chainFun_cons, image_chainFun_cons]
      exact himg

/-- **Remark 3.3 (2), corrected.** Let `cs` be a special bijection valid over `S` on an
`S`-definable set `A`, with pairwise distinct slots that are `0` on `A`. There is a chain `cs'`,
a corrected extension of `cs` (`HullExt`: on each polydisc of the current image of `RVH(A)` with
the `lg`-data of a polydisc `𝔮` of the locus of a component, a focus on `𝔮` after resetting the
coordinates frozen in `𝔮`; the identity on the other polydiscs), such that each component of `cs`
is the restriction of the corresponding component of `cs'` (`CompAgree`), `cs'` is a special
bijection valid over `S` on `RVH(A)`, agrees with `cs` on `A`, and its image contains
`RVH(cs(A))`. Assumes the base `S` closed under `L_TK` and `κ`-saturation with `#S < κ`. -/
theorem remark_3_3_two (hS : TKClosed D S) {κ : Cardinal.{u}}
    (hsat : letI := D.toLTKStructure; SaturatedExtension.IsSat (L := LTK L) M κ)
    (hSκ : Cardinal.mk S < κ) {A : Set (Fin N → M)} (hA : D.TKDef S A) {cs : List (SComp M N)}
    (hcs : D.Valid S A cs) (hslot : cs.Pairwise fun c c' => c.slot ≠ c'.slot)
    (h0 : ∀ c ∈ cs, ∀ x ∈ A, x c.slot = 0) :
    ∃ cs', D.HullExt A cs cs' ∧ D.CompAgree A cs cs' ∧ D.Valid S (D.rvHull A) cs' ∧
      (∀ x ∈ A, D.chainFun cs' x = D.chainFun cs x) ∧
      D.rvHull (D.chainFun cs '' A) ⊆ D.chainFun cs' '' D.rvHull A :=
  exists_hullChain hS hsat hSκ cs A (D.rvHull A) hcs hslot
    (fun c hc _ hy => eq_zero_of_mem_rvHull (h0 c hc) hy) subset_rfl hA

/-- **Remark 3.3 (2), corrected, for a special bijection in append form** on `A × {0}^ℓ`: the
corrected extension is again in append form. -/
theorem remark_3_3_two_appendForm (hS : TKClosed D S) {κ : Cardinal.{u}}
    (hsat : letI := D.toLTKStructure; SaturatedExtension.IsSat (L := LTK L) M κ)
    (hSκ : Cardinal.mk S < κ) {n ℓ : ℕ} {A : Set (Fin n → M)} (hA : D.TKDef S A)
    {cs : List (SComp M (n + ℓ))} (hAF : AppendForm cs) (hcs : D.Valid S (padTo ℓ A) cs) :
    ∃ cs', AppendForm cs' ∧ D.HullExt (padTo ℓ A) cs cs' ∧ D.CompAgree (padTo ℓ A) cs cs' ∧
      D.Valid S (D.rvHull (padTo ℓ A)) cs' ∧
      (∀ x ∈ padTo ℓ A, D.chainFun cs' x = D.chainFun cs x) ∧
      D.rvHull (D.chainFun cs '' padTo ℓ A) ⊆ D.chainFun cs' '' D.rvHull (padTo ℓ A) := by
  have h0 : ∀ c ∈ cs, ∀ x ∈ padTo ℓ A, x c.slot = 0 := by
    intro c hc x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨a, -, rfl⟩ := hx
    rw [hAF.2 k hk]
    exact padPt_natAdd ℓ a _
  obtain ⟨cs', hext, hagr, hval, heq, himg⟩ :=
    remark_3_3_two hS hsat hSκ (tkDef_padTo hA ℓ) hcs hAF.pairwise_slot h0
  refine ⟨cs', ⟨hext.length_eq.trans hAF.1, fun k hk => ?_⟩, hext, hagr, hval, heq, himg⟩
  rw [hext.slot_eq k (by rw [← hext.length_eq]; exact hk) hk]
  exact hAF.2 k _

/-- **Remark 3.3 (4), first two claims, for a general `A`.** Let `cs` be a special bijection
valid over `S` on an `S`-definable set `A`, with pairwise distinct slots that are `0` on `A`, and let
`R = cs'` be the special bijection on `RVH(A)` of the corrected Remark 3.3 (2) (the first five
conjuncts are those of `remark_3_3_two`). For every point `y` of `RVH(A♯)` and every set `B` inside
the polydisc `𝔭` of `RVH(A♯)` through `y` that is `L_TRV`-definable over `S ∪ KΔ(𝔭)`, the set
`R⁻¹(B) ∩ RVH(A)` lies in one polydisc of `RVH(A)` and is `L_TRV`-definable over `S ∪ KΔ(𝔭)`.
Assumes the base `S` closed under `L_TK` and `κ`-saturation with `#S < κ`. -/
theorem remark_3_3_four (hS : TKClosed D S) {κ : Cardinal.{u}}
    (hsat : letI := D.toLTKStructure; SaturatedExtension.IsSat (L := LTK L) M κ)
    (hSκ : Cardinal.mk S < κ) {A : Set (Fin N → M)} (hA : D.TKDef S A) {cs : List (SComp M N)}
    (hcs : D.Valid S A cs) (hslot : cs.Pairwise fun c c' => c.slot ≠ c'.slot)
    (h0 : ∀ c ∈ cs, ∀ x ∈ A, x c.slot = 0) :
    ∃ cs', D.HullExt A cs cs' ∧ D.CompAgree A cs cs' ∧ D.Valid S (D.rvHull A) cs' ∧
      (∀ x ∈ A, D.chainFun cs' x = D.chainFun cs x) ∧
      D.rvHull (D.chainFun cs '' A) ⊆ D.chainFun cs' '' D.rvHull A ∧
      ∀ y ∈ D.rvHull (D.chainFun cs '' A), ∀ B ⊆ D.hullPolydisc (D.chainFun cs '' A) y,
        D.CDefOn (S ∪ D.KΔof S (D.lgv y)) B →
        (∃ x₀ ∈ D.rvHull A,
          {x ∈ D.rvHull A | D.chainFun cs' x ∈ B} ⊆ D.hullPolydisc (D.rvHull A) x₀) ∧
        D.CDefOn (S ∪ D.KΔof S (D.lgv y)) {x ∈ D.rvHull A | D.chainFun cs' x ∈ B} := by
  obtain ⟨cs', hext, hagr, hval, heq, himg⟩ := remark_3_3_two hS hsat hSκ hA hcs hslot h0
  refine ⟨cs', hext, hagr, hval, heq, himg, fun y hy B hB hBdef => ?_⟩
  have hX : D.IsRVPullback (D.rvHull A) := isRVPullback_rvHull A
  have hsub : D.chainFun cs '' A ⊆ D.chainFun cs' '' D.rvHull A :=
    (D.subset_rvHull _).trans himg
  obtain ⟨x₀, hx₀, rfl⟩ := himg hy
  -- the polydisc of `RVH(A♯)` through `y` lies in the polydisc of `R(RVH(A))` through `y`
  have hB' : B ⊆ D.hullPolydisc (D.chainFun cs' '' D.rvHull A) (D.chainFun cs' x₀) := by
    intro z hz
    obtain ⟨hzl, hzF⟩ := hB hz
    exact ⟨hzl, fun i hi => hzF i fun y' hy' hl => hi y' (hsub hy') hl⟩
  refine ⟨⟨x₀, hx₀, fun x hx => ?_⟩, hval.cDefOn_preimage hX hx₀ hB' hBdef⟩
  exact hval.geoValid.preimage_subset_hullPolydisc hX hx₀ ⟨hx.1, hB' hx.2⟩

/-! ### The revised statement fails -/

/-- **Remark 3.3 (2), as revised, fails.** Coordinates `0, 1` of `VF⁴` are the field coordinates,
`2, 3` the slots. `A = {w, b} × rv⁻¹(1) × {0}²` with `w = 1`, `b = 1 + d`, `d ∈ KΔ`, `0 < |vv d| < 1`;
`T_1` moves coordinate `0` by the focus `1` into the slot `2`; `T_2` moves coordinate `1` by the
focus `1` into the slot `3`, on the points with coordinate `0` equal to `d`. `[T_1, T_2]` is valid
on `A`. Let `R_1` be any component valid on `RVH(A)` that agrees with `T_1` on `A`, and `R_2` any
component that agrees with `T_2` on `RVH(T_1(A))` and does not move its targeted coordinate outside
`RVH(T_1(A))` (the identity extension). Then `R_2` is not a component valid on `R_1(RVH(A))`: there
it moves the points `(d, y, 1, 0)` but not the points `(u, y, 1, 0)` with `rv u = rv d`, `u ≠ d`, which
lie in the same polydisc. -/
theorem remark_3_3_two_counterexample :
    ∃ (A : Set (Fin 4 → M)) (c₁ c₂ : SComp M 4), D.Valid Set.univ A [c₁, c₂] ∧
      ∀ c₁' c₂' : SComp M 4, D.GeoComp (D.rvHull A) c₁' →
        (∀ z ∈ A, D.compFun c₁' z = D.compFun c₁ z) →
        (∀ z ∈ D.rvHull (D.compFun c₁ '' A), D.compFun c₂' z = D.compFun c₂ z) →
        (∀ z, z ∉ D.rvHull (D.compFun c₁ '' A) → D.compFun c₂' z c₂'.coord = z c₂'.coord) →
        ¬ D.GeoComp (D.compFun c₁' '' D.rvHull A) c₂' := by
  -- the elements
  obtain ⟨e, he0, he1⟩ := exists_ne_zero_abs_vv_lt_one (D := D.toSignedValuedData)
  obtain ⟨d, hdK, hd0, hd1⟩ : ∃ d : M, d ∈ D.KΔ ∧ d ≠ 0 ∧ |D.vv d| < 1 :=
    ⟨D.lg e, D.lg_mem_KΔ e, fun h => he0 (D.toSignedValuedData.lg_eq_zero_iff.mp h),
      by rw [abs_vv_lg]; exact he1⟩
  have hl1 : D.lg (1 : M) = 1 := lg_one'
  have hl1d : D.lg (1 + d) = 1 := lg_one_add hd1
  have hl1e : D.lg (1 + e) = 1 := lg_one_add he1
  have hld : D.lg d = d := D.lg_of_mem_KΔ hdK
  have hdd : (1 : M) + d ≠ 1 := fun h => hd0 (by linear_combination h)
  have hee : (1 : M) + e ≠ 1 := fun h => he0 (by linear_combination h)
  -- the set and the components
  set A : Set (Fin 4 → M) := {x | (x 0 = 1 ∨ x 0 = 1 + d) ∧ D.lg (x 1) = 1 ∧ x 2 = 0 ∧ x 3 = 0}
    with hAdef
  let c₁ : SComp M 4 := ⟨0, 2, Set.univ, fun _ => 1⟩
  let c₂ : SComp M 4 := ⟨1, 3, {z | z 0 = d}, fun _ => 1⟩
  have hs₁ : c₁.slot ≠ c₁.coord := (by decide : (2 : Fin 4) ≠ 0)
  have hs₂ : c₂.slot ≠ c₂.coord := (by decide : (3 : Fin 4) ≠ 1)
  have hT0 : ∀ x, D.compFun c₁ x 0 = x 0 - 1 := fun x => compFun_coord_of_mem c₁ hs₁ (Set.mem_univ x)
  have hT1 : ∀ x, D.compFun c₁ x 1 = x 1 := fun x =>
    compFun_of_ne c₁ x (by decide : (1 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 2)
  have hT2 : ∀ x, D.compFun c₁ x 2 = D.lg (x 0) := fun x => compFun_slot c₁ x
  have hT3 : ∀ x, D.compFun c₁ x 3 = x 3 := fun x =>
    compFun_of_ne c₁ x (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 2)
  -- the `lg`-data of `A`
  have hlgA : ∀ a ∈ A, D.lgv a = ![1, 1, 0, 0] := by
    rintro a ⟨h0, h1, h2, h3⟩
    funext i
    fin_cases i
    · rcases h0 with h0 | h0 <;> simp [lgv, h0, hl1, hl1d]
    · simpa [lgv] using h1
    · simp [lgv, h2, D.lg_zero]
    · simp [lgv, h3, D.lg_zero]
  have hz₀A : (![1, 1, 0, 0] : Fin 4 → M) ∈ A := ⟨Or.inl (by simp), by simp [hl1], by simp, by simp⟩
  have hzbA : (![1 + d, 1, 0, 0] : Fin 4 → M) ∈ A :=
    ⟨Or.inr (by simp), by simp [hl1], by simp, by simp⟩
  have hzeA : (![1, 1 + e, 0, 0] : Fin 4 → M) ∈ A :=
    ⟨Or.inl (by simp), by simp [hl1e], by simp, by simp⟩
  -- the frozen coordinates of `A`
  have hfrA : ∀ i ∈ D.frozen A ![1, 1, 0, 0], i = 2 ∨ i = 3 := by
    intro i hi
    fin_cases i
    · exact absurd (hi _ hzbA (hlgA _ hzbA)) (by simpa using hdd)
    · exact absurd (hi _ hzeA (hlgA _ hzeA)) (by simpa using hee)
    · exact Or.inl rfl
    · exact Or.inr rfl
  -- the image `X₁ = T_1(A)`
  have hX₁ : ∀ x ∈ D.compFun c₁ '' A, (x 0 = 0 ∨ x 0 = d) ∧ D.lg (x 1) = 1 ∧ x 2 = 1 ∧ x 3 = 0 := by
    rintro _ ⟨a, ⟨h0, h1, h2, h3⟩, rfl⟩
    refine ⟨?_, by rw [hT1]; exact h1, ?_, by rw [hT3]; exact h3⟩
    · rcases h0 with h0 | h0 <;> simp [hT0, h0]
    · rcases h0 with h0 | h0 <;> simp [hT2, h0, hl1, hl1d]
  have hpd : ∀ x ∈ D.compFun c₁ '' A, D.lg (x 0) = d → x 0 = d := by
    intro x hx hlx
    rcases (hX₁ x hx).1 with h | h
    · rw [h, D.lg_zero] at hlx; exact absurd hlx.symm hd0
    · exact h
  refine ⟨A, c₁, c₂, ⟨?_, ?_, trivial⟩, ?_⟩
  · -- `T_1` is valid on `A`
    have hhull : ∀ z ∈ D.rvHull A, D.lgv z = ![1, 1, 0, 0] := by
      rintro z ⟨x, hx, hl, -⟩; rw [hl, hlgA x hx]
    refine ⟨⟨hs₁, fun z hz => hz.2.2.1, fun _ _ _ => Set.subset_univ _, fun z _ hz hfr => ?_,
      fun _ _ _ _ => rfl, fun z _ hz => ?_⟩, tkDef_univ, ?_, ?_⟩
    · rw [hhull z hz] at hfr
      exact absurd (hfrA _ hfr) (show ¬ ((0 : Fin 4) = 2 ∨ (0 : Fin 4) = 3) by decide)
    · show D.lg 1 = D.lg (z 0)
      have := congrFun (hhull z hz) 0
      simp only [lgv] at this
      rw [this, hl1]; simp
    · exact tkDef_eq (tkFun1_var (Fin.last 4)) (tkFun1_const (Set.mem_univ (1 : M)))
    · intro z _ hz
      refine ⟨fun _ => 1, fun _ _ => rfl, fun y hy => ?_, fun _ _ _ _ _ => rfl, ?_⟩
      · show D.lg 1 = D.lg (y 0)
        have := congrFun (hy.1.trans (hhull z hz)) 0
        simp only [lgv] at this
        rw [this, hl1]; simp
      · have hP : ∀ i, D.lgv z i ∈ Set.univ ∪ D.KΔof Set.univ (D.lgv z) :=
          fun i => Or.inl (Set.mem_univ _)
        have hK : D.CDefOn (Set.univ ∪ D.KΔof Set.univ (D.lgv z))
            {v : Fin (4 + 1) → M | v (Fin.last 4) = 1} := by
          let _ := convexStructure D.valuationSubring L
          exact definable_eq_const (L' := convexLanguage L)
            (P := Set.univ ∪ D.KΔof Set.univ (D.lgv z)) (Fin.last 4) (Or.inl (Set.mem_univ (1 : M)))
        exact ((cDefOn_hullPolydisc (A := A) hP Fin.castSucc).inter hK).congr rfl
  · -- `T_2` is valid on `T_1(A)`
    have hhull : ∀ z ∈ D.rvHull (D.compFun c₁ '' A), z 0 = d →
        D.lgv z = ![d, 1, 1, 0] ∧ 0 ∈ D.frozen (D.compFun c₁ '' A) ![d, 1, 1, 0] := by
      rintro z ⟨x, hx, hl, hfr⟩ hz0
      obtain ⟨h0, h1, h2, h3⟩ := hX₁ x hx
      have hx0 : x 0 = d := by
        rcases h0 with h0 | h0
        · have := congrFun hl 0
          simp only [lgv, hz0, h0, hld, D.lg_zero] at this
          exact absurd this hd0
        · exact h0
      have hlx : D.lgv x = ![d, 1, 1, 0] := by
        funext i
        fin_cases i
        · simp [lgv, hx0, hld]
        · simpa [lgv] using h1
        · simp [lgv, h2, hl1]
        · simp [lgv, h3, D.lg_zero]
      refine ⟨hl.trans hlx, fun x' hx' hl' => ?_⟩
      have := congrFun hl' 0
      simp only [lgv, Matrix.cons_val_zero] at this
      rw [hpd x' hx' this]
      simp
    refine ⟨⟨hs₂, fun z hz => (hX₁ z hz).2.2.2, fun z hz hzH y hy => ?_, fun z hz hzH hfr => ?_,
      fun _ _ _ _ => rfl, fun z hz hzH => ?_⟩, ?_, ?_, ?_⟩
    · obtain ⟨hl, hfr0⟩ := hhull z hzH hz
      show y 0 = d
      rw [hy.2 0 (by rw [hl]; exact hfr0), hl]
      simp
    · obtain ⟨hl, -⟩ := hhull z hzH hz
      rw [hl] at hfr
      have hp : (![d, 1 + e, 1, 0] : Fin 4 → M) ∈ D.compFun c₁ '' A := by
        refine ⟨![1 + d, 1 + e, 0, 0], ⟨Or.inr (by simp), by simp [hl1e], by simp, by simp⟩, ?_⟩
        funext i
        fin_cases i
        · simp [hT0]
        · simp [hT1]
        · simp [hT2, hl1d]
        · simp [hT3]
      have := hfr _ hp (by
        funext i
        fin_cases i
        · simp [lgv, hld]
        · simp [lgv, hl1e]
        · simp [lgv, hl1]
        · simp [lgv, D.lg_zero])
      exact he0 (by simpa [c₂] using this)
    · show D.lg 1 = D.lg (z 1)
      have := congrFun (hhull z hzH hz).1 1
      simp only [lgv] at this
      rw [this, hl1]; simp
    · exact tkDef_eq (tkFun1_var 0) (tkFun1_const (Set.mem_univ d))
    · exact tkDef_eq (tkFun1_var (Fin.last 4)) (tkFun1_const (Set.mem_univ (1 : M)))
    · intro z hz hzH
      refine ⟨fun _ => 1, fun _ _ => rfl, fun y hy => ?_, fun _ _ _ _ _ => rfl, ?_⟩
      · show D.lg 1 = D.lg (y 1)
        have := congrFun (hy.1.trans (hhull z hzH hz).1) 1
        simp only [lgv] at this
        rw [this, hl1]; simp
      · have hP : ∀ i, D.lgv z i ∈ Set.univ ∪ D.KΔof Set.univ (D.lgv z) :=
          fun i => Or.inl (Set.mem_univ _)
        have hK : D.CDefOn (Set.univ ∪ D.KΔof Set.univ (D.lgv z))
            {v : Fin (4 + 1) → M | v (Fin.last 4) = 1} := by
          let _ := convexStructure D.valuationSubring L
          exact definable_eq_const (L' := convexLanguage L)
            (P := Set.univ ∪ D.KΔof Set.univ (D.lgv z)) (Fin.last 4) (Or.inl (Set.mem_univ (1 : M)))
        exact ((cDefOn_hullPolydisc (A := D.compFun c₁ '' A) hP Fin.castSucc).inter hK).congr rfl
  · -- the extensions
    intro c₁' c₂' hc₁' hag₁ hag₂ hid hG
    set z₀ : Fin 4 → M := ![1, 1, 0, 0] with hz₀def
    have hz₀H : z₀ ∈ D.rvHull A := D.subset_rvHull A hz₀A
    have hTz₀ : D.compFun c₁' z₀ = ![0, 1, 1, 0] := by
      rw [hag₁ z₀ hz₀A]
      funext i
      fin_cases i
      · simp [z₀, hT0]
      · simp [z₀, hT1]
      · simp [z₀, hT2, hl1]
      · simp [z₀, hT3]
    -- `R_1` targets coordinate `0`, writes into `2`, and has focus `1` at `z₀`
    have hsl0 : c₁'.slot ≠ 0 := by
      intro h
      have := hc₁'.slot_zero z₀ hz₀H
      rw [h] at this
      simp [z₀] at this
    have hco : c₁'.coord = 0 := by
      by_contra h
      have := compFun_of_ne (D := D.toSignedValuedData) c₁' z₀ (Ne.symm h) (Ne.symm hsl0)
      rw [hTz₀] at this
      simp [z₀] at this
    have hsl : c₁'.slot = 2 := by
      by_contra h
      have := compFun_of_ne (D := D.toSignedValuedData) c₁' z₀
        (by rw [hco]; decide : (2 : Fin 4) ≠ c₁'.coord) (Ne.symm h)
      rw [hTz₀] at this
      simp [z₀] at this
    have hz₀L : z₀ ∈ c₁'.locus := by
      by_contra h
      have := compFun_coord_of_not_mem (D := D.toSignedValuedData) c₁' hc₁'.slot_ne h
      rw [hTz₀, hco] at this
      simp [z₀] at this
    have hfz₀ : c₁'.focus z₀ = 1 := by
      have := compFun_coord_of_mem (D := D.toSignedValuedData) c₁' hc₁'.slot_ne hz₀L
      rw [hTz₀, hco] at this
      simp [z₀] at this
      linear_combination this
    -- a point `u` in the `rv`-fiber of `d`, other than `d`
    obtain ⟨u, hul, hud, -⟩ := exists_lg_eq_ne_of_finite (D := D.toSignedValuedData) hdK hd0
      (Set.finite_empty (α := M))
    have hu1 : |D.vv u| < 1 := by rw [abs_vv_eq_of_lg_eq (hul.trans hld.symm)]; exact hd1
    set q : Fin 4 → M := ![1 + u, 1, 0, 0] with hqdef
    have hql : D.lgv q = ![1, 1, 0, 0] := by
      funext i
      fin_cases i
      · simp [q, lgv, lg_one_add hu1]
      · simp [q, lgv, hl1]
      · simp [q, lgv, D.lg_zero]
      · simp [q, lgv, D.lg_zero]
    have hqH : q ∈ D.rvHull A := by
      refine ⟨z₀, hz₀A, hql.trans (hlgA z₀ hz₀A).symm, fun i hi => ?_⟩
      rw [hlgA z₀ hz₀A] at hi ⊢
      rcases hfrA i hi with rfl | rfl <;> simp [q, z₀]
    have hqL : q ∈ c₁'.locus := by
      refine hc₁'.locus_sat z₀ hz₀L (by rw [D.rvHull_rvHull]; exact hz₀H) ?_
      exact mem_hullPolydisc_of_mem_rvHull (by rw [D.rvHull_rvHull]; exact hqH)
        (hql.trans (hlgA z₀ hz₀A).symm)
    have hfq : c₁'.focus q = 1 := by
      rw [← hfz₀]
      refine hc₁'.focus_dep q z₀ (fun j hjc hjs => ?_) ?_
      · rw [hco] at hjc; rw [hsl] at hjs
        fin_cases j
        · exact absurd rfl hjc
        · simp [q, z₀]
        · exact absurd rfl hjs
        · simp [q, z₀]
      · rw [hco]; simp [q, z₀, lg_one_add hu1, hl1]
    have hTq : D.compFun c₁' q = ![u, 1, 1, 0] := by
      have e0 : D.compFun c₁' q c₁'.coord = q c₁'.coord - c₁'.focus q :=
        compFun_coord_of_mem c₁' hc₁'.slot_ne hqL
      have e1 : D.compFun c₁' q 1 = q 1 :=
        compFun_of_ne c₁' q (by rw [hco]; decide) (by rw [hsl]; decide)
      have e2 : D.compFun c₁' q c₁'.slot = D.lg (q c₁'.coord) := compFun_slot c₁' q
      have e3 : D.compFun c₁' q 3 = q 3 :=
        compFun_of_ne c₁' q (by rw [hco]; decide) (by rw [hsl]; decide)
      rw [hco] at e0 e2
      rw [hsl] at e2
      funext i
      fin_cases i <;> simp [e0, e1, e2, e3, hfq, q, lg_one_add hu1]
    -- the two points of `R_1(RVH(A))`
    set p₁ : Fin 4 → M := ![d, 1, 1, 0] with hp₁def
    set p₂ : Fin 4 → M := ![u, 1, 1, 0] with hp₂def
    have hp₁T : D.compFun c₁ ![1 + d, 1, 0, 0] = p₁ := by
      funext i
      fin_cases i
      · simp [p₁, hT0]
      · simp [p₁, hT1]
      · simp [p₁, hT2, hl1d]
      · simp [p₁, hT3]
    have hp₁X : p₁ ∈ D.compFun c₁ '' A := ⟨_, hzbA, hp₁T⟩
    have hp₁Y : p₁ ∈ D.compFun c₁' '' D.rvHull A :=
      ⟨_, D.subset_rvHull A hzbA, (hag₁ _ hzbA).trans hp₁T⟩
    have hp₂Y : p₂ ∈ D.compFun c₁' '' D.rvHull A := ⟨q, hqH, hTq⟩
    -- `R_2` targets coordinate `1` and moves `p₁`
    have hTp₁ : D.compFun c₂' p₁ = ![d, 0, 1, 1] := by
      rw [hag₂ p₁ (D.subset_rvHull _ hp₁X)]
      have hp₁L₂ : p₁ ∈ c₂.locus := by show p₁ 0 = d; simp [p₁]
      have e0 : D.compFun c₂ p₁ 0 = p₁ 0 :=
        compFun_of_ne c₂ p₁ (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 3)
      have e1 : D.compFun c₂ p₁ 1 = p₁ 1 - 1 := compFun_coord_of_mem c₂ hs₂ hp₁L₂
      have e2 : D.compFun c₂ p₁ 2 = p₁ 2 :=
        compFun_of_ne c₂ p₁ (by decide : (2 : Fin 4) ≠ 1) (by decide : (2 : Fin 4) ≠ 3)
      have e3 : D.compFun c₂ p₁ 3 = D.lg (p₁ 1) := compFun_slot c₂ p₁
      funext i
      fin_cases i <;> simp [e0, e1, e2, e3, p₁, hl1]
    have hsl₂ : c₂'.slot ≠ 1 := by
      intro h
      have := hG.slot_zero p₁ hp₁Y
      rw [h] at this
      simp [p₁] at this
    have hco₂ : c₂'.coord = 1 := by
      by_contra h
      have := compFun_of_ne (D := D.toSignedValuedData) c₂' p₁ (Ne.symm h) (Ne.symm hsl₂)
      rw [hTp₁] at this
      simp [p₁] at this
    have hp₁L : p₁ ∈ c₂'.locus := by
      by_contra h
      have := compFun_coord_of_not_mem (D := D.toSignedValuedData) c₂' hG.slot_ne h
      rw [hTp₁, hco₂] at this
      simp [p₁] at this
    -- `p₂` is not in `RVH(T_1(A))`, so `R_2` does not move its coordinate `1`
    have hp₂H : p₂ ∉ D.rvHull (D.compFun c₁ '' A) := by
      rintro ⟨x, hx, hl, hfr⟩
      have hlx0 : D.lg (x 0) = d := by
        have := congrFun hl 0
        simp only [lgv, p₂, Matrix.cons_val_zero, hul] at this
        exact this.symm
      have hx0 := hpd x hx hlx0
      have h0fr : (0 : Fin 4) ∈ D.frozen (D.compFun c₁ '' A) (D.lgv x) := by
        intro x' hx' hl'
        have := congrFun hl' 0
        simp only [lgv] at this
        rw [hpd x' hx' (this.trans hlx0), lgv, hx0, hld]
      have := hfr 0 h0fr
      simp only [lgv, p₂, Matrix.cons_val_zero, hx0, hld] at this
      exact hud this
    have hp₂L : p₂ ∉ c₂'.locus := by
      intro h
      have h1 := compFun_coord_of_mem (D := D.toSignedValuedData) c₂' hG.slot_ne h
      have h2 := hid p₂ hp₂H
      rw [h2] at h1
      have hf0 : c₂'.focus p₂ = 0 := by linear_combination h1
      have := hG.focus_mem p₂ h (D.subset_rvHull _ hp₂Y)
      rw [hf0, D.lg_zero, hco₂] at this
      simp [p₂, hl1] at this
    -- but `p₂` lies in the polydisc of `p₁` in `R_1(RVH(A))`
    apply hp₂L
    refine hG.locus_sat p₁ hp₁L (D.subset_rvHull _ hp₁Y) ⟨?_, fun i hi => ?_⟩
    · funext i
      fin_cases i
      · simp [p₁, p₂, lgv, hul, hld]
      · simp [p₁, p₂, lgv]
      · simp [p₁, p₂, lgv]
      · simp [p₁, p₂, lgv]
    · have hl₂ : D.lgv p₂ = D.lgv p₁ := by
        funext j
        fin_cases j
        · simp [p₁, p₂, lgv, hul, hld]
        · simp [p₁, p₂, lgv]
        · simp [p₁, p₂, lgv]
        · simp [p₁, p₂, lgv]
      have := hi p₂ hp₂Y hl₂
      fin_cases i
      · exfalso
        simp [p₁, p₂, lgv, hld] at this
        exact hud this
      · simpa using this
      · simpa using this
      · simpa using this

end TKVFModel

end PseudoExp.Section2
