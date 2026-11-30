module

public import PseudoExpSection4.DefK

/-!
# `Def^C_K`, the cited Euler characteristic, and Theorem 4.2

* `KObj S`: an object of `Def^C_K`, read inside `𝕌` (decision U1): an `S`-definable subset of a
  power of `K`. `KObj.Iso U V`: there is an `S`-definable bijection `U → V`.
* `VdDEuler D` (**cited**, decision U2): the dimension and Euler characteristic of the o-minimal
  field `K` (van den Dries, *Tame topology*, Chapter 4, §§1–2, and Chapter 8, (2.11)), for the
  sets definable in `K` with parameters, packaged as one invariant `cls` with values in
  `𝒪 = DimEuler` (dimension and Euler characteristic).
* `theorem_4_2`: two objects of `Def^C_K` are isomorphic iff they have the same o-minimal dimension
  and the same Euler characteristic.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 PseudoExp.Section4

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

/-! ### Sets in powers of `K` -/

section KSets

variable (D : TKVFModel hT hexp M)

/-- The product `A × B ⊆ K^(m + m')`. -/
@[expose] def prodKs {m m' : ℕ} (A : Set (Fin m → D.kSubstructure))
    (B : Set (Fin m' → D.kSubstructure)) : Set (Fin (m + m') → D.kSubstructure) :=
  {z | (fun i => z (Fin.castAdd m' i)) ∈ A ∧ (fun j => z (Fin.natAdd m j)) ∈ B}

/-- The projection of `A ⊆ K^(m + m')` to `K^m`. -/
@[expose] def projK {m m' : ℕ} (A : Set (Fin (m + m') → D.kSubstructure)) :
    Set (Fin m → D.kSubstructure) :=
  {a | ∃ b : Fin m' → D.kSubstructure, Fin.append a b ∈ A}

/-- The fiber of `A ⊆ K^(m + m')` over `a ∈ K^m`. -/
@[expose] def fiberK {m m' : ℕ} (A : Set (Fin (m + m') → D.kSubstructure))
    (a : Fin m → D.kSubstructure) : Set (Fin m' → D.kSubstructure) :=
  {b | Fin.append a b ∈ A}

end KSets

/-- **Cited: van den Dries, *Tame topology*, Chapter 4, §§1–2, and Chapter 8, (2.11)** (decision
U2). In the o-minimal `T_exp`-model `K`, the sets definable with parameters carry a dimension and an
Euler characteristic, here packaged as one invariant `cls` with values in `𝒪`
(`(cls A).dim`, `DimEuler.euler (cls A)`), such that:

* `invariant`: definable bijections preserve them;
* `classify`: equal invariants give a definable bijection (Chapter 8, (2.11));
* `union`: on disjoint sets, dimensions take the maximum and Euler characteristics add;
* `singleton`, `interval`: a point has `(0, 1)`, an open interval has `(1, −1)`;
* `fiber`: if all fibers of `A` over its projection have the invariant `c`, then `A` has the
  invariant of its projection times `c` (dimension and Euler characteristic of definable
  families);
* `dim_eq`: the dimension of a nonempty set is the topological (projection) dimension.

These properties determine `cls` on the definable sets, by cell decomposition. -/
structure VdDEuler (D : TKVFModel hT hexp M) where
  cls : ∀ {m : ℕ}, Set (Fin m → D.kSubstructure) → DimEuler
  invariant : ∀ {m m' : ℕ} {A : Set (Fin m → D.kSubstructure)}
    {B : Set (Fin m' → D.kSubstructure)} (f : (Fin m → D.kSubstructure) → Fin m' → D.kSubstructure),
    D.EDef A → D.EDef B → D.EDef (D.graphOf f) → Set.BijOn f A B → cls A = cls B
  classify : ∀ {m m' : ℕ} {A : Set (Fin m → D.kSubstructure)}
    {B : Set (Fin m' → D.kSubstructure)}, D.EDef A → D.EDef B → cls A = cls B →
    ∃ f : (Fin m → D.kSubstructure) → Fin m' → D.kSubstructure,
      D.EDef (D.graphOf f) ∧ Set.BijOn f A B
  union : ∀ {m : ℕ} {A B : Set (Fin m → D.kSubstructure)}, D.EDef A → D.EDef B → Disjoint A B →
    cls (A ∪ B) = cls A + cls B
  singleton : ∀ {m : ℕ} (x : Fin m → D.kSubstructure), cls {x} = 1
  interval : ∀ a b : D.kSubstructure, a < b →
    cls {x : Fin 1 → D.kSubstructure | a < x 0 ∧ x 0 < b} = DimEuler.pos 0 (-1)
  fiber : ∀ {m m' : ℕ} {A : Set (Fin (m + m') → D.kSubstructure)} (c : DimEuler), D.EDef A →
    (∀ a ∈ D.projK A, cls (D.fiberK A a) = c) → cls A = cls (D.projK A) * c
  dim_eq : ∀ {m : ℕ} {A : Set (Fin m → D.kSubstructure)}, D.EDef A → A.Nonempty →
    letI : TopologicalSpace D.kSubstructure := Preorder.topology _
    (cls A).dim = WithBot.some (projectionDimension A)

variable {D : TKVFModel hT hexp M} {S : Set M}

/-- The cited hypotheses used for `Def^C_K`: those of Theorem 2.13 (quantifier elimination),
those of Remark 2.14, and `VdDEuler`; and the base `S`, closed under `L_TK`. -/
structure Hyp4K (D : TKVFModel hT hexp M) (S : Set M) where
  Tconvex : (convexLanguage L).Theory
  tconvex : TConvexQE hT Tconvex
  res : ResidualStep hT hexp
  val : ValuationalStep hT hexp
  ms : MarkerSteinhornTame.{u, u, u} T hT.terms
  thmA : TheoremA hT hexp
  p58 : Prop58b hT hexp
  l328 : Lemma328 hT hexp
  cell : CellCover T hT.terms
  closed : TKClosed D S
  vdd : VdDEuler D

theorem Hyp4K.zero_mem (H : D.Hyp4K S) : (0 : M) ∈ S :=
  LClosed.zero_mem D.interprets_terms H.closed.closed

theorem Hyp4K.edef (H : D.Hyp4K S) {P : Set M} {m : ℕ} {U : Set (Fin m → M)}
    (hU : D.TKDef P U) : D.EDef (D.toK U) :=
  edef_toK H.ms H.thmA H.p58 H.l328 H.cell H.tconvex H.res H.val hU

/-! ### The category `Def^C_K` -/

variable (D) in
/-- An object of `Def^C_K` (and of each `Λ[n]`): an `S`-definable subset of `K^m`. -/
structure KObj (S : Set M) where
  m : ℕ
  carrier : Set (Fin m → M)
  tkDef : D.TKDef S carrier
  subK : ∀ x ∈ carrier, ∀ i, x i ∈ D.K

/-- Isomorphism in `Def^C_K`: an `S`-definable bijection. -/
@[expose] def KObj.Iso (U V : D.KObj S) : Prop :=
  ∃ f : (Fin U.m → M) → (Fin V.m → M), D.TKFunV S f ∧ Set.BijOn f U.carrier V.carrier

/-- The invariant (dimension, Euler characteristic) of an object of `Def^C_K`. -/
@[expose] noncomputable def Hyp4K.kcls (H : D.Hyp4K S) (U : D.KObj S) : DimEuler :=
  H.vdd.cls (D.toK U.carrier)

/-- The o-minimal dimension `dim_K`. -/
@[expose] noncomputable def Hyp4K.dimK (H : D.Hyp4K S) (U : D.KObj S) : WithBot ℕ :=
  (H.kcls U).dim

/-- The o-minimal Euler characteristic `χ`. -/
@[expose] noncomputable def Hyp4K.chi (H : D.Hyp4K S) (U : D.KObj S) : ℤ :=
  DimEuler.euler (H.kcls U)

/-- The dimension is the topological dimension of the set in `K^m`. -/
theorem Hyp4K.dimK_eq (H : D.Hyp4K S) (U : D.KObj S) (hU : U.carrier.Nonempty) :
    letI : TopologicalSpace D.kSubstructure := Preorder.topology _
    H.dimK U = WithBot.some (projectionDimension (D.toK U.carrier)) := by
  obtain ⟨x, hx⟩ := hU
  exact H.vdd.dim_eq (H.edef U.tkDef) ⟨fun i => ⟨x i, U.subK x hx i⟩, hx⟩

/-! ### Theorem 4.2 -/

/-- The coordinatewise reading in `K` of a map, with `0` off `K`. -/
@[expose] noncomputable def kRead {m m' : ℕ} (f : (Fin m → M) → (Fin m' → M))
    (y : Fin m → D.kSubstructure) : Fin m' → D.kSubstructure := fun j =>
  haveI := Classical.dec
  if h : f (fun i => (y i : M)) j ∈ D.K then ⟨_, h⟩ else 0

theorem coe_kRead {m m' : ℕ} (f : (Fin m → M) → (Fin m' → M)) (y : Fin m → D.kSubstructure)
    (h : ∀ j, f (fun i => (y i : M)) j ∈ D.K) :
    (fun j => (kRead (D := D) f y j : M)) = f (fun i => (y i : M)) := by
  funext j
  simp [kRead, h j]

/-- The graph of the reading in `K` of an `S`-definable map is the trace on `K` of an
`S`-definable set. -/
theorem Hyp4K.exists_tkDef_graph_kRead (H : D.Hyp4K S) {m m' : ℕ}
    {f : (Fin m → M) → (Fin m' → M)} (hf : D.TKFunV S f) :
    ∃ W : Set (Fin (m + m') → M), D.TKDef S W ∧ D.graphOf (kRead (D := D) f) = D.toK W := by
  classical
  let _ := D.toLTKStructure
  -- the graph in `VF`
  let W : Set (Fin (m + m') → M) := ⋂ j : Fin m', {z | (if f (fun i => z (Fin.castAdd m' i)) j ∈
    D.K then f (fun i => z (Fin.castAdd m' i)) j else 0) = z (Fin.natAdd m j)}
  have hW : D.TKDef S W := by
    refine Set.definable_iInter_of_finite fun j => ?_
    have hfj : D.TKFun1 S fun z : Fin (m + m') → M => f (fun i => z (Fin.castAdd m' i)) j :=
      FirstOrder.Language.Calc.DefFun1.comp_vec (hf.coord j)
        fun i => FirstOrder.Language.Calc.defFun1_var _
    have hX : D.TKDef S {z : Fin (m + m') → M | f (fun i => z (Fin.castAdd m' i)) j ∈ D.K} :=
      (tkDef_eq hfj.ac hfj).congr (by ext z; simp [D.toSignedValuedData.mem_K_iff_ac_eq])
    have hite : D.TKFun1 S fun z : Fin (m + m') → M =>
        if z ∈ {z : Fin (m + m') → M | f (fun i => z (Fin.castAdd m' i)) j ∈ D.K}
        then f (fun i => z (Fin.castAdd m' i)) j else 0 :=
      FirstOrder.Language.Calc.DefFun1.ite hX hfj
        (FirstOrder.Language.Calc.defFun1_const H.zero_mem)
    exact (tkDef_eq hite (tkFun1_var (Fin.natAdd m j))).congr (by ext z; simp)
  refine ⟨W, hW, ?_⟩
  ext z
  simp only [graphOf, toK, W, Set.mem_iInter, Set.mem_ofPred_eq, funext_iff, kRead]
  refine forall_congr' fun j => ?_
  split_ifs with h <;> simp [Subtype.ext_iff]

/-- The graph of the reading in `K` of an `S`-definable map is `L_exp(K)`-definable. -/
theorem Hyp4K.edef_graph_kRead (H : D.Hyp4K S) {m m' : ℕ} {f : (Fin m → M) → (Fin m' → M)}
    (hf : D.TKFunV S f) : D.EDef (D.graphOf (kRead (D := D) f)) := by
  obtain ⟨W, hW, e⟩ := H.exists_tkDef_graph_kRead hf
  rw [e]
  exact H.edef hW

/-- **Theorem 4.2.** Two objects of `Def^C_K` are isomorphic if and only if they have the same
o-minimal dimension and the same Euler characteristic. Assumes `Hyp4K`: the cited hypotheses of
Theorem 2.13 and of Remark 2.14, and the cited `VdDEuler`. -/
theorem theorem_4_2 (H : D.Hyp4K S) (U V : D.KObj S) :
    U.Iso V ↔ H.dimK U = H.dimK V ∧ H.chi U = H.chi V := by
  classical
  rw [← (show H.kcls U = H.kcls V ↔ H.dimK U = H.dimK V ∧ H.chi U = H.chi V from
    ⟨fun h => ⟨congrArg DimEuler.dim h, congrArg DimEuler.euler h⟩,
      fun h => DimEuler.ext_dim_euler h.1 h.2⟩)]
  constructor
  · -- an `S`-definable bijection is read in `K`
    rintro ⟨f, hf, hbij⟩
    have hKf : ∀ y ∈ D.toK U.carrier, ∀ j, f (fun i => (y i : M)) j ∈ D.K :=
      fun y hy j => V.subK _ (hbij.mapsTo hy) j
    refine H.vdd.invariant (kRead (D := D) f) (H.edef U.tkDef) (H.edef V.tkDef)
      (H.edef_graph_kRead hf) ⟨fun y hy => ?_, fun y hy y' hy' e => ?_, fun z hz => ?_⟩
    · show (fun j => (kRead (D := D) f y j : M)) ∈ V.carrier
      rw [coe_kRead f y (hKf y hy)]; exact hbij.mapsTo hy
    · have e' := congrArg (fun w : Fin V.m → D.kSubstructure => fun j => (w j : M)) e
      rw [coe_kRead f y (hKf y hy), coe_kRead f y' (hKf y' hy')] at e'
      exact coe_injective_K (hbij.injOn hy hy' e')
    · obtain ⟨x, hx, hxz⟩ := hbij.surjOn hz
      refine ⟨fun i => ⟨x i, U.subK x hx i⟩, hx, coe_injective_K ?_⟩
      show (fun j => (kRead (D := D) f _ j : M)) = _
      rw [coe_kRead f _ (hKf _ hx)]
      exact hxz
  · -- a bijection definable in `K` gives an `S`-definable one
    intro hcls
    obtain ⟨g, hg, hbij⟩ := H.vdd.classify (H.edef U.tkDef) (H.edef V.tkDef) hcls
    obtain ⟨k, p, -, φ, hφ⟩ := tkDef_exists_params (tkDef_ofK hg)
    let g' : (Fin U.m → M) → (Fin V.m → M) := fun x =>
      if h : ∀ i, x i ∈ D.K then fun j => (g (fun i => ⟨x i, h i⟩) j : M) else 0
    have hg' : ∀ x (h : ∀ i, x i ∈ D.K), g' x = fun j => (g (fun i => ⟨x i, h i⟩) j : M) :=
      fun x h => by simp [g', h]
    refine exists_bijOn_of_formula H.tconvex H.res H.val H.closed H.zero_mem U.tkDef V.tkDef
      φ p ⟨g', ⟨fun x hx => ?_, fun x hx x' hx' e => ?_, fun y hy => ?_⟩, fun x hx y => ?_⟩
    · rw [hg' x (U.subK x hx)]; exact hbij.mapsTo (show _ ∈ D.toK U.carrier from hx)
    · rw [hg' x (U.subK x hx), hg' x' (U.subK x' hx')] at e
      have := hbij.injOn (show _ ∈ D.toK U.carrier from hx)
        (show _ ∈ D.toK U.carrier from hx') (coe_injective_K e)
      funext i; exact congrArg (fun w => (w i : M)) this
    · obtain ⟨y', hy', e⟩ := hbij.surjOn (show (fun j => (⟨y j, V.subK y hy j⟩ :
        D.kSubstructure)) ∈ D.toK V.carrier from hy)
      refine ⟨fun i => (y' i : M), hy', ?_⟩
      rw [hg' _ (fun i => (y' i).2)]
      funext j; exact congrArg (fun w => (w j : M)) e
    · -- the formula defines the graph of `g'` on `U`
      have hmem : (Fin.append x y ∈ D.ofK (D.graphOf g)) ↔ y = g' x := by
        rw [hg' x (U.subK x hx)]
        constructor
        · rintro ⟨z, hz, hzxy⟩
          have hx' : (fun i => z (Fin.castAdd V.m i)) = fun i => ⟨x i, U.subK x hx i⟩ := by
            funext i; apply Subtype.ext
            have := congrFun hzxy (Fin.castAdd V.m i); simpa using this
          have hy' : ∀ j, (z (Fin.natAdd U.m j) : M) = y j := by
            intro j; have := congrFun hzxy (Fin.natAdd U.m j); simpa using this
          funext j
          rw [← hy' j, ← hx']
          exact (congrArg (fun w : Fin V.m → D.kSubstructure => (w j : M)) hz).symm
        · intro hy
          refine ⟨Fin.append (fun i => ⟨x i, U.subK x hx i⟩)
            (g (fun i => ⟨x i, U.subK x hx i⟩)), ?_, ?_⟩
          · simp [graphOf]
          · rw [hy]
            funext z
            refine Fin.addCases (fun i => ?_) (fun j => ?_) z <;> simp
      rw [← hmem, hφ]
      rfl

end TKVFModel

end PseudoExp.Section2
