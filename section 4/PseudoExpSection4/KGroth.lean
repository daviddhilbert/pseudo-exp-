module

public import PseudoExpSection4.Theorem42
public import PseudoExpSection4.Groupification
public import Mathlib.Algebra.Ring.TransferInstance

/-!
# The Grothendieck semiring of `Def^C_K` is `𝒪`

The paragraph after Theorem 4.2. Objects of `Def^C_K` are `KObj S`; their sums are disjoint unions,
realized with a tag coordinate in `K`, and their products are Cartesian products.

* `Hyp4K.kcls_sum`, `Hyp4K.kcls_prod`, `Hyp4K.kcls_empty`, `Hyp4K.kcls_point`,
  `Hyp4K.kcls_interval`: the invariant `(dim_K, χ)` on sums, products, `∅`, a point and an open
  interval.
* `Hyp4K.kcls_surjective`: every element of `𝒪` is the invariant of an object.
* `GK H`: the Grothendieck semiring, the iso classes of objects with `⊔` and `×`;
  `GK.equiv : GK H ≃+* DimEuler` (`mk_add`, `mk_mul` say that the operations are `⊔` and `×`).
  Its groupification is `ℤ` (`DimEuler.groupEquiv`).
-/

@[expose] public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 PseudoExp.Section4

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

variable {D : TKVFModel hT hexp M} {S : Set M}

/-! ### Isomorphic objects have the same invariant -/

theorem Hyp4K.kcls_eq_of_iso (H : D.Hyp4K S) {U V : D.KObj S} (h : U.Iso V) :
    H.kcls U = H.kcls V :=
  DimEuler.ext_dim_euler ((theorem_4_2 H U V).mp h).1 ((theorem_4_2 H U V).mp h).2

theorem Hyp4K.iso_iff (H : D.Hyp4K S) (U V : D.KObj S) : U.Iso V ↔ H.kcls U = H.kcls V :=
  ⟨H.kcls_eq_of_iso, fun h => (theorem_4_2 H U V).mpr
    ⟨congrArg DimEuler.dim h, congrArg DimEuler.euler h⟩⟩

theorem KObj.Iso.refl (U : D.KObj S) : U.Iso U := by
  refine ⟨id, ?_, Set.bijOn_id _⟩
  let _ := D.toLTKStructure
  exact FirstOrder.Language.Calc.defFun_of_coords fun j => FirstOrder.Language.Calc.defFun1_var j

/-! ### Basic objects -/

/-- The constants `0`, `1` lie in `S` and in `K`. -/
theorem Hyp4K.one_mem (H : D.Hyp4K S) : (1 : M) ∈ S :=
  LClosed.one_mem D.interprets_terms H.closed.closed

/-- Coordinates in `K`, definably. -/
theorem tkDef_coords_K {P : Set M} {m : ℕ} : D.TKDef P {x : Fin m → M | ∀ i, x i ∈ D.K} := by
  let _ := D.toLTKStructure
  have : {x : Fin m → M | ∀ i, x i ∈ D.K} = ⋂ i, {x | D.ac (x i) = x i} := by
    ext x; simp [D.toSignedValuedData.mem_K_iff_ac_eq]
  rw [this]
  exact Set.definable_iInter_of_finite fun i => tkDef_eq (tkFun1_var i).ac (tkFun1_var i)

variable (D S) in
/-- The empty object of `K^m`. -/
@[expose] def KObj.empty (m : ℕ) : D.KObj S where
  m := m
  carrier := ∅
  tkDef := tkDef_empty
  subK := fun _ h => h.elim

variable (D S) in
/-- A point: the unique point of `K^0`. -/
@[expose] def KObj.point : D.KObj S where
  m := 0
  carrier := Set.univ
  tkDef := tkDef_univ
  subK := fun _ _ i => i.elim0

/-- The open interval `(0, 1) ⊆ K`. -/
@[expose] def Hyp4K.interval (H : D.Hyp4K S) : D.KObj S where
  m := 1
  carrier := {x | x 0 ∈ D.K ∧ 0 < x 0 ∧ x 0 < 1}
  tkDef := by
    let _ := D.toLTKStructure
    refine ((tkDef_coords_K (m := 1)).congr ?_).inter
      ((tkDef_lt (tkFun1_const H.zero_mem) (tkFun1_var 0)).inter
        (tkDef_lt (tkFun1_var 0) (tkFun1_const H.one_mem)))
    ext x
    exact ⟨fun h => h 0, fun h i => (Fin.fin_one_eq_zero i) ▸ h⟩
  subK := fun x hx i => by rw [Fin.fin_one_eq_zero i]; exact hx.1

/-- The product of two objects. -/
@[expose] def KObj.prod (U V : D.KObj S) : D.KObj S where
  m := U.m + V.m
  carrier := {z | (fun i => z (Fin.castAdd V.m i)) ∈ U.carrier ∧
    (fun j => z (Fin.natAdd U.m j)) ∈ V.carrier}
  tkDef := (tkDef_comp (Fin.castAdd V.m) U.tkDef).inter (tkDef_comp (Fin.natAdd U.m) V.tkDef)
  subK := fun z hz i => by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · exact U.subK _ hz.1 i
    · exact V.subK _ hz.2 j

/-- The left summand of a disjoint union: `(x, 0, 0)`. -/
@[expose] def sumL (U V : D.KObj S) : Set (Fin (U.m + V.m + 1) → M) :=
  {z | (fun i => z (Fin.castSucc (Fin.castAdd V.m i))) ∈ U.carrier ∧
    (∀ j, z (Fin.castSucc (Fin.natAdd U.m j)) = 0) ∧ z (Fin.last _) = 0}

/-- The right summand of a disjoint union: `(0, y, 1)`. -/
@[expose] def sumR (U V : D.KObj S) : Set (Fin (U.m + V.m + 1) → M) :=
  {z | (∀ i, z (Fin.castSucc (Fin.castAdd V.m i)) = 0) ∧
    (fun j => z (Fin.castSucc (Fin.natAdd U.m j))) ∈ V.carrier ∧ z (Fin.last _) = 1}

theorem Hyp4K.tkDef_sumL (H : D.Hyp4K S) (U V : D.KObj S) : D.TKDef S (sumL U V) := by
  let _ := D.toLTKStructure
  refine (tkDef_comp (fun i => Fin.castSucc (Fin.castAdd V.m i)) U.tkDef).inter
    (TKDef.inter ?_ ?_)
  · have h' : D.TKDef S (⋂ j, {z : Fin (U.m + V.m + 1) → M |
        z (Fin.castSucc (Fin.natAdd U.m j)) = 0}) :=
      Set.definable_iInter_of_finite fun j =>
        FirstOrder.Language.Calc.definable_eq_const _ H.zero_mem
    exact h'.congr (by ext z; simp only [Set.mem_iInter]; exact Iff.rfl)
  · exact FirstOrder.Language.Calc.definable_eq_const _ H.zero_mem

theorem Hyp4K.tkDef_sumR (H : D.Hyp4K S) (U V : D.KObj S) : D.TKDef S (sumR U V) := by
  let _ := D.toLTKStructure
  refine TKDef.inter ?_ ((tkDef_comp (fun j => Fin.castSucc (Fin.natAdd U.m j)) V.tkDef).inter ?_)
  · have h' : D.TKDef S (⋂ i, {z : Fin (U.m + V.m + 1) → M |
        z (Fin.castSucc (Fin.castAdd V.m i)) = 0}) :=
      Set.definable_iInter_of_finite fun i =>
        FirstOrder.Language.Calc.definable_eq_const _ H.zero_mem
    exact h'.congr (by ext z; simp only [Set.mem_iInter]; exact Iff.rfl)
  · exact FirstOrder.Language.Calc.definable_eq_const _ H.one_mem

/-- The disjoint union (sum) of two objects. -/
@[expose] def Hyp4K.sum (H : D.Hyp4K S) (U V : D.KObj S) : D.KObj S where
  m := U.m + V.m + 1
  carrier := sumL U V ∪ sumR U V
  tkDef := (H.tkDef_sumL U V).union (H.tkDef_sumR U V)
  subK := by
    rintro z (hz | hz) i
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [hz.2.2]; exact D.K.zero_mem
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · exact U.subK _ hz.1 i
        · rw [hz.2.1 j]; exact D.K.zero_mem
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [hz.2.2]; exact D.K.one_mem
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · rw [hz.1 i]; exact D.K.zero_mem
        · exact V.subK _ hz.2.1 j

/-- An `S`-definable subset of the carrier of an object, as an object. -/
@[expose] def KObj.sub (U : D.KObj S) (C : Set (Fin U.m → M)) (hC : D.TKDef S C)
    (hCU : C ⊆ U.carrier) : D.KObj S where
  m := U.m
  carrier := C
  tkDef := hC
  subK := fun x hx => U.subK x (hCU hx)

/-! ### The invariant on basic objects -/

theorem Hyp4K.cls_empty (H : D.Hyp4K S) (m : ℕ) :
    H.vdd.cls (∅ : Set (Fin m → D.kSubstructure)) = 0 := by
  have h := H.vdd.fiber (m := m) (m' := 0) (A := ∅) 0
    (by let _ := D.kExpLogStructure; exact Set.definable_empty) (fun a ha => ?_)
  · rw [h, mul_zero]
  · obtain ⟨b, hb⟩ := ha; exact hb.elim

theorem Hyp4K.kcls_empty (H : D.Hyp4K S) (m : ℕ) : H.kcls (KObj.empty D S m) = 0 := by
  have : D.toK (KObj.empty D S m).carrier = ∅ := by
    ext y; exact ⟨fun h => h.elim, fun h => h.elim⟩
  rw [Hyp4K.kcls, this, H.cls_empty]

theorem Hyp4K.kcls_point (H : D.Hyp4K S) : H.kcls (KObj.point D S) = 1 := by
  have : D.toK (KObj.point D S).carrier = {fun i => i.elim0} := by
    ext y; exact ⟨fun _ => funext fun i => i.elim0, fun _ => Set.mem_univ _⟩
  rw [Hyp4K.kcls, this, H.vdd.singleton]

theorem Hyp4K.kcls_interval (H : D.Hyp4K S) : H.kcls H.interval = DimEuler.pos 0 (-1) := by
  show H.vdd.cls (m := 1) (D.toK (m := 1) H.interval.carrier) = _
  have : D.toK (m := 1) H.interval.carrier =
      {x : Fin 1 → D.kSubstructure | 0 < x 0 ∧ x 0 < 1} := by
    ext y; exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨(y 0).2, h.1, h.2⟩⟩
  rw [this]; exact H.vdd.interval 0 1 zero_lt_one

theorem Hyp4K.kcls_prod (H : D.Hyp4K S) (U V : D.KObj S) :
    H.kcls (U.prod V) = H.kcls U * H.kcls V := by
  show H.vdd.cls (D.prodKs (D.toK U.carrier) (D.toK V.carrier)) =
    H.vdd.cls (D.toK U.carrier) * H.vdd.cls (D.toK V.carrier)
  have hE : D.EDef (D.prodKs (D.toK U.carrier) (D.toK V.carrier)) := H.edef (U.prod V).tkDef
  by_cases hV : (D.toK V.carrier).Nonempty
  · obtain ⟨b₀, hb₀⟩ := hV
    have hproj : D.projK (D.prodKs (D.toK U.carrier) (D.toK V.carrier)) = D.toK U.carrier := by
      ext a
      simp only [projK, prodKs, Set.mem_ofPred_eq, Fin.append_left, Fin.append_right]
      exact ⟨fun ⟨b, hb⟩ => hb.1, fun ha => ⟨b₀, ha, hb₀⟩⟩
    rw [H.vdd.fiber (H.vdd.cls (D.toK V.carrier)) hE (fun a ha => ?_), hproj]
    rw [hproj] at ha
    congr 1
    ext b
    simp only [fiberK, prodKs, Set.mem_ofPred_eq, Fin.append_left, Fin.append_right]
    exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hV
    have : D.prodKs (D.toK U.carrier) (D.toK V.carrier) = ∅ := by
      ext z; simp only [prodKs, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, h⟩; rw [hV] at h; exact h
    rw [this, hV, H.cls_empty, H.cls_empty, mul_zero]

/-- The union of two disjoint definable subsets of `K^m`. -/
theorem Hyp4K.cls_union (H : D.Hyp4K S) {m : ℕ} {A B : Set (Fin m → M)} (hA : D.TKDef S A)
    (hB : D.TKDef S B) (hAB : Disjoint A B) :
    H.vdd.cls (D.toK (A ∪ B)) = H.vdd.cls (D.toK A) + H.vdd.cls (D.toK B) := by
  have : D.toK (A ∪ B) = D.toK A ∪ D.toK B := rfl
  rw [this]
  exact H.vdd.union (H.edef hA) (H.edef hB)
    (Set.disjoint_left.mpr fun y hyA hyB => Set.disjoint_left.mp hAB hyA hyB)

/-- The left summand of a disjoint union, as an object. -/
@[expose] def Hyp4K.sumLObj (H : D.Hyp4K S) (U V : D.KObj S) : D.KObj S :=
  ⟨_, sumL U V, H.tkDef_sumL U V, fun z hz => (H.sum U V).subK z (Or.inl hz)⟩

/-- The right summand of a disjoint union, as an object. -/
@[expose] def Hyp4K.sumRObj (H : D.Hyp4K S) (U V : D.KObj S) : D.KObj S :=
  ⟨_, sumR U V, H.tkDef_sumR U V, fun z hz => (H.sum U V).subK z (Or.inr hz)⟩

theorem Hyp4K.iso_sumLObj (H : D.Hyp4K S) (U V : D.KObj S) : U.Iso (H.sumLObj U V) := by
  refine ⟨fun x => Fin.snoc (α := fun _ => M) (Fin.append x 0) 0, ?_,
    ⟨fun x hx => ?_, fun x _ x' _ e => ?_, fun z hz => ?_⟩⟩
  · let _ := D.toLTKStructure
    refine FirstOrder.Language.Calc.defFun_of_coords fun i => ?_
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]
      exact FirstOrder.Language.Calc.defFun1_const (L' := LTK L) H.zero_mem
    · simp only [Fin.snoc_castSucc]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp only [Fin.append_left]
        exact FirstOrder.Language.Calc.defFun1_var (L' := LTK L) i
      · simp only [Fin.append_right, Pi.zero_apply]
        exact FirstOrder.Language.Calc.defFun1_const (L' := LTK L) H.zero_mem
  · refine ⟨by simpa only [Fin.snoc_castSucc, Fin.snoc_last, Fin.append_left, Fin.append_right, Pi.zero_apply] using hx, fun j => by simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.append_left, Fin.append_right, Pi.zero_apply],
      by simp only [Fin.snoc_last]⟩
  · funext i
    have := congrFun e (Fin.castSucc (Fin.castAdd V.m i))
    simpa only [Fin.snoc_castSucc, Fin.snoc_last, Fin.append_left, Fin.append_right, Pi.zero_apply] using this
  · refine ⟨fun i => z (Fin.castSucc (Fin.castAdd V.m i)), hz.1, ?_⟩
    funext k
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp [hz.2.2]
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.append_left, Fin.append_right, Pi.zero_apply]
      · simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.append_left, Fin.append_right, Pi.zero_apply, hz.2.1 j]

theorem Hyp4K.iso_sumRObj (H : D.Hyp4K S) (U V : D.KObj S) : V.Iso (H.sumRObj U V) := by
  refine ⟨fun y => Fin.snoc (α := fun _ => M) (Fin.append 0 y) 1, ?_,
    ⟨fun y hy => ?_, fun y _ y' _ e => ?_, fun z hz => ?_⟩⟩
  · let _ := D.toLTKStructure
    refine FirstOrder.Language.Calc.defFun_of_coords fun i => ?_
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]
      exact FirstOrder.Language.Calc.defFun1_const (L' := LTK L) H.one_mem
    · simp only [Fin.snoc_castSucc]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp only [Fin.append_left, Pi.zero_apply]
        exact FirstOrder.Language.Calc.defFun1_const (L' := LTK L) H.zero_mem
      · simp only [Fin.append_right]
        exact FirstOrder.Language.Calc.defFun1_var (L' := LTK L) j
  · refine ⟨fun i => by simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.append_left, Fin.append_right, Pi.zero_apply], by simpa only [Fin.snoc_castSucc, Fin.snoc_last, Fin.append_left, Fin.append_right, Pi.zero_apply] using hy,
      by simp⟩
  · funext j
    have := congrFun e (Fin.castSucc (Fin.natAdd U.m j))
    simpa only [Fin.snoc_castSucc, Fin.snoc_last, Fin.append_left, Fin.append_right, Pi.zero_apply] using this
  · refine ⟨fun j => z (Fin.castSucc (Fin.natAdd U.m j)), hz.2.1, ?_⟩
    funext k
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp [hz.2.2]
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.append_left, Fin.append_right, Pi.zero_apply, hz.1 i]
      · simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.append_left, Fin.append_right, Pi.zero_apply]

theorem Hyp4K.disjoint_sumL_sumR (U V : D.KObj S) : Disjoint (sumL U V) (sumR U V) := by
  refine Set.disjoint_left.mpr fun z hL hR => ?_
  have := hL.2.2.symm.trans hR.2.2
  exact zero_ne_one this

theorem Hyp4K.kcls_sum (H : D.Hyp4K S) (U V : D.KObj S) :
    H.kcls (H.sum U V) = H.kcls U + H.kcls V := by
  show H.vdd.cls (m := U.m + V.m + 1) (D.toK (sumL U V ∪ sumR U V)) = H.kcls U + H.kcls V
  rw [H.cls_union (H.tkDef_sumL U V) (H.tkDef_sumR U V) (Hyp4K.disjoint_sumL_sumR U V)]
  rw [show H.vdd.cls (D.toK (sumL U V)) = H.kcls (H.sumLObj U V) from rfl,
    show H.vdd.cls (D.toK (sumR U V)) = H.kcls (H.sumRObj U V) from rfl,
    ← H.kcls_eq_of_iso (H.iso_sumLObj U V), ← H.kcls_eq_of_iso (H.iso_sumRObj U V)]

/-! ### Surjectivity -/

theorem natCast_succ_dimEuler (b : ℕ) : ((b + 1 : ℕ) : DimEuler) = DimEuler.fin b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.cast_succ, ih]; rfl

/-- Every element of `𝒪` is the invariant of an object of `Def^C_K`: the invariants form a
sub-semiring containing `1` and the class `(1, −1)` of an open interval, which generate `𝒪`. -/
theorem Hyp4K.kcls_surjective (H : D.Hyp4K S) : Function.Surjective H.kcls := by
  -- the set of invariants is closed under the operations
  have hadd : ∀ x y, (∃ U, H.kcls U = x) → (∃ V, H.kcls V = y) → ∃ W, H.kcls W = x + y := by
    rintro x y ⟨U, rfl⟩ ⟨V, rfl⟩; exact ⟨H.sum U V, H.kcls_sum U V⟩
  have hmul : ∀ x y, (∃ U, H.kcls U = x) → (∃ V, H.kcls V = y) → ∃ W, H.kcls W = x * y := by
    rintro x y ⟨U, rfl⟩ ⟨V, rfl⟩; exact ⟨U.prod V, H.kcls_prod U V⟩
  have h0 : ∃ U, H.kcls U = 0 := ⟨_, H.kcls_empty 0⟩
  have h1 : ∃ U, H.kcls U = 1 := ⟨_, H.kcls_point⟩
  have hI : ∃ U, H.kcls U = DimEuler.pos 0 (-1) := ⟨_, H.kcls_interval⟩
  have hnat : ∀ n : ℕ, ∃ U, H.kcls U = (n : DimEuler) := by
    intro n; induction n with
    | zero => simpa using h0
    | succ n ih => simpa using hadd _ _ ih h1
  have hpow : ∀ (x : DimEuler) (n : ℕ), (∃ U, H.kcls U = x) → ∃ U, H.kcls U = x ^ n := by
    intro x n hx; induction n with
    | zero => simpa using h1
    | succ n ih => simpa [pow_succ] using hmul _ _ ih hx
  -- `I = (1, −1)`, `J = I + 1 = (1, 0)`, `B = I + 2 = (1, 1)`
  have hJ : ∃ U, H.kcls U = DimEuler.pos 0 0 := by
    have := hadd _ _ hI h1; simpa [DimEuler.add_def, DimEuler.add] using this
  have hB : ∃ U, H.kcls U = DimEuler.pos 0 1 := by
    have := hadd _ _ hJ h1; simpa [DimEuler.add_def, DimEuler.add] using this
  have hBpow : ∀ a : ℕ, (DimEuler.pos 0 1) ^ (a + 1) = DimEuler.pos a 1 := by
    intro a; induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ, ih]; simp [DimEuler.mul_def, DimEuler.mul]
  intro x
  cases x with
  | zero => exact h0
  | fin b =>
    obtain ⟨U, hU⟩ := hnat (b + 1)
    exact ⟨U, hU.trans (natCast_succ_dimEuler b)⟩
  | pos a b =>
    -- `pos a 0 = J · B^a` and `pos a (−1) = I · B^a`
    have hpa0 : ∃ U, H.kcls U = DimEuler.pos a 0 := by
      cases a with
      | zero => exact hJ
      | succ a =>
        have := hmul _ _ hJ (hpow _ (a + 1) hB)
        rw [hBpow] at this
        simpa [DimEuler.mul_def, DimEuler.mul] using this
    have hpam : ∃ U, H.kcls U = DimEuler.pos a (-1) := by
      cases a with
      | zero => exact hI
      | succ a =>
        have := hmul _ _ hI (hpow _ (a + 1) hB)
        rw [hBpow] at this
        simpa [DimEuler.mul_def, DimEuler.mul] using this
    rcases le_or_gt 0 b with hb | hb
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hb
      have := hadd _ _ hpa0 (hnat n)
      cases n with
      | zero => simpa using hpa0
      | succ n =>
        convert this using 1
        rw [natCast_succ_dimEuler]; simp [DimEuler.add_def, DimEuler.add]
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, b = -((n : ℤ) + 1) := ⟨(-b - 1).toNat, by omega⟩
      subst hn
      -- `(n + 1)` copies of `pos a (−1)`
      have hmulN : ∀ k : ℕ, ∃ U, H.kcls U = DimEuler.pos a (-((k : ℤ) + 1)) := by
        intro k; induction k with
        | zero => simpa using hpam
        | succ k ih =>
          have := hadd _ _ ih hpam
          convert this using 1
          simp [DimEuler.add_def, DimEuler.add]; ring
      exact hmulN n

/-! ### The Grothendieck semiring `gsk Def^C_K` -/

/-- Isomorphism of objects of `Def^C_K`, as a setoid (by Theorem 4.2 it is an equivalence). -/
@[expose] def Hyp4K.kSetoid (H : D.Hyp4K S) : Setoid (D.KObj S) where
  r := KObj.Iso
  iseqv := ⟨fun U => KObj.Iso.refl U,
    fun h => (H.iso_iff _ _).mpr ((H.iso_iff _ _).mp h).symm,
    fun h h' => (H.iso_iff _ _).mpr (((H.iso_iff _ _).mp h).trans ((H.iso_iff _ _).mp h'))⟩

/-- The Grothendieck semiring `gsk Def^C_K`: iso classes of objects. -/
abbrev GK (H : D.Hyp4K S) : Type u := Quotient H.kSetoid

/-- The invariant of a class: a bijection `gsk Def^C_K ≃ 𝒪`. -/
noncomputable def GK.toDimEuler (H : D.Hyp4K S) : GK H ≃ DimEuler :=
  Equiv.ofBijective (Quotient.lift H.kcls fun _ _ h => H.kcls_eq_of_iso h)
    ⟨fun a b => Quotient.inductionOn₂ a b fun U V h => Quotient.sound ((H.iso_iff U V).mpr h),
      fun x => by obtain ⟨U, hU⟩ := H.kcls_surjective x; exact ⟨⟦U⟧, hU⟩⟩

noncomputable instance (H : D.Hyp4K S) : CommSemiring (GK H) :=
  (GK.toDimEuler H).commSemiring

/-- **The paragraph after Theorem 4.2**: `gsk Def^C_K ≅ 𝒪` as semirings. -/
noncomputable def GK.equiv (H : D.Hyp4K S) : GK H ≃+* DimEuler :=
  (GK.toDimEuler H).ringEquiv

theorem GK.equiv_mk (H : D.Hyp4K S) (U : D.KObj S) : GK.equiv H ⟦U⟧ = H.kcls U := rfl

/-- The sum of `gsk Def^C_K` is the disjoint union. -/
theorem GK.mk_add (H : D.Hyp4K S) (U V : D.KObj S) :
    (⟦U⟧ + ⟦V⟧ : GK H) = ⟦H.sum U V⟧ := by
  apply (GK.equiv H).injective
  rw [map_add]; simp only [GK.equiv_mk, H.kcls_sum]

/-- The product of `gsk Def^C_K` is the Cartesian product. -/
theorem GK.mk_mul (H : D.Hyp4K S) (U V : D.KObj S) :
    (⟦U⟧ * ⟦V⟧ : GK H) = ⟦U.prod V⟧ := by
  apply (GK.equiv H).injective
  rw [map_mul]; simp only [GK.equiv_mk, H.kcls_prod]

theorem GK.mk_zero (H : D.Hyp4K S) : (0 : GK H) = ⟦KObj.empty D S 0⟧ := by
  apply (GK.equiv H).injective
  rw [map_zero, GK.equiv_mk, H.kcls_empty]

theorem GK.mk_one (H : D.Hyp4K S) : (1 : GK H) = ⟦KObj.point D S⟧ := by
  apply (GK.equiv H).injective
  rw [map_one, GK.equiv_mk, H.kcls_point]

end TKVFModel

end PseudoExp.Section2
