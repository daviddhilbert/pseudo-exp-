module

public import PseudoExpSection4.VFCat
public import PseudoExpSection2.GenericPoint

/-!
# Finite disjoint unions with a tag coordinate

A family of `r` sets `X_i ⊆ VF^{m_i}` is put into one arity `A + 1` (`A ≥ m_i` for all `i`): the
point `x ∈ X_i` becomes `(x, 0, …, 0, i)` (`tagEmb`). The pieces are disjoint since the tags differ.

* `KObj.sigma`, `VFObj.sigma`: the disjoint union of finitely many objects.
* `Hyp4K.kcls_sigma`: its class is the sum of the classes.
* `VFObj.sigma_iso`: componentwise isomorphic families have isomorphic unions.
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

/-- The embedding of the block of tag `i`: `x ↦ (x, 0, …, 0, i)`. -/
def tagEmb {A : ℕ} (m : ℕ) (i : ℕ) (x : Fin m → M) : Fin (A + 1) → M := fun k =>
  if h : k.val < m then x ⟨k, h⟩ else if k.val = A then (i : M) else 0

theorem tagEmb_last {A m : ℕ} (hm : m ≤ A) (i : ℕ) (x : Fin m → M) :
    tagEmb (A := A) m i x (Fin.last A) = i := by
  simp [tagEmb, show ¬ A < m by omega]

theorem tagEmb_low {A m : ℕ} (i : ℕ) (x : Fin m → M) (j : Fin m) (hm : m ≤ A) :
    tagEmb (A := A) m i x ⟨j, by omega⟩ = x j := by
  simp [tagEmb, j.2]

theorem tagEmb_injective {A m : ℕ} (hm : m ≤ A) (i : ℕ) :
    Function.Injective (tagEmb (M := M) (A := A) m i) := by
  intro x x' e
  funext j
  have := congrFun e ⟨j, by omega⟩
  rwa [tagEmb_low i x j hm, tagEmb_low i x' j hm] at this

theorem natCast_mem_of_closed (hS : TKClosed D S) (n : ℕ) : (n : M) ∈ S := by
  induction n with
  | zero => simpa using LClosed.zero_mem D.interprets_terms hS.closed
  | succ n ih =>
    rw [Nat.cast_succ]
    exact LClosed.add_mem D.interprets_terms hS.closed ih
      (LClosed.one_mem D.interprets_terms hS.closed)

theorem tkFunV_tagEmb (hS : TKClosed D S) {A m : ℕ} (i : ℕ) :
    D.TKFunV S (tagEmb (M := M) (A := A) m i) := by
  let _ := D.toLTKStructure
  refine FirstOrder.Language.Calc.defFun_of_coords fun k => ?_
  by_cases h : k.val < m
  · simpa [tagEmb, h] using FirstOrder.Language.Calc.defFun1_var (L' := LTK L) (P := S)
      (⟨k, h⟩ : Fin m)
  · by_cases h' : k.val = A
    · have e : (fun u : Fin m → M => tagEmb (A := A) m i u k) = fun _ => (i : M) := by
        funext u; simp only [tagEmb, dif_neg h, if_pos h']
      rw [e]
      exact FirstOrder.Language.Calc.defFun1_const (L' := LTK L) (natCast_mem_of_closed hS i)
    · have e : (fun u : Fin m → M => tagEmb (A := A) m i u k) = fun _ => (0 : M) := by
        funext u; simp only [tagEmb, dif_neg h, if_neg h']
      rw [e]
      exact FirstOrder.Language.Calc.defFun1_const (L' := LTK L)
        (LClosed.zero_mem D.interprets_terms hS.closed)

theorem tagEmb_disjoint {A m m' : ℕ} (hm : m ≤ A) (hm' : m' ≤ A) {i j : ℕ} (hij : i ≠ j)
    (X : Set (Fin m → M)) (Y : Set (Fin m' → M)) :
    Disjoint (tagEmb (A := A) m i '' X) (tagEmb (A := A) m' j '' Y) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x, -, rfl⟩ ⟨y, -, e⟩
  have := congrFun e (Fin.last A)
  rw [tagEmb_last hm, tagEmb_last hm'] at this
  exact hij (Nat.cast_injective this.symm)

/-- The maximal arity of a finite family. -/
def maxArity {r : ℕ} (m : Fin r → ℕ) : ℕ := Finset.univ.sup m

theorem le_maxArity {r : ℕ} (m : Fin r → ℕ) (i : Fin r) : m i ≤ maxArity m :=
  Finset.le_sup (Finset.mem_univ i)

/-! ### Unions of objects of `Def^C_K` -/

/-- The disjoint union of finitely many objects of `Def^C_K`. -/
def KObj.sigma (hS : TKClosed D S) {r : ℕ} (F : Fin r → D.KObj S) : D.KObj S where
  m := maxArity (fun i => (F i).m) + 1
  carrier := ⋃ i, tagEmb (F i).m i '' (F i).carrier
  tkDef := by
    let _ := D.toLTKStructure
    exact Set.definable_iUnion_of_finite fun i =>
      FirstOrder.Language.Calc.DefFun.image (tkFunV_tagEmb hS i) (F i).tkDef
  subK := by
    intro z hz k
    obtain ⟨i, x, hx, rfl⟩ := Set.mem_iUnion.mp hz
    unfold tagEmb
    split_ifs
    · exact (F i).subK x hx _
    · exact natCast_mem D.K _
    · exact D.K.zero_mem

/-- The class of a finite disjoint union of definable subsets of `K^m`. -/
theorem Hyp4K.cls_iUnion (H : D.Hyp4K S) {m : ℕ} : ∀ {r : ℕ} (P : Fin r → Set (Fin m → M)),
    (∀ i, D.TKDef S (P i)) → (Pairwise fun i j => Disjoint (P i) (P j)) →
    H.vdd.cls (D.toK (⋃ i, P i)) = ∑ i, H.vdd.cls (D.toK (P i))
  | 0, P, _, _ => by
    rw [Set.iUnion_of_empty, Finset.univ_eq_empty, Finset.sum_empty]
    exact (congrArg H.vdd.cls (by ext y; exact ⟨fun h => h.elim, fun h => h.elim⟩)).trans
      (H.cls_empty m)
  | r + 1, P, hP, hd => by
    have hU : (⋃ i, P i) = P 0 ∪ ⋃ i : Fin r, P i.succ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_union]
      exact ⟨fun ⟨i, hi⟩ => by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact Or.inl hi
        · exact Or.inr ⟨j, hi⟩,
        fun h => h.elim (fun h => ⟨0, h⟩) (fun ⟨j, hj⟩ => ⟨j.succ, hj⟩)⟩
    have hdef : D.TKDef S (⋃ i : Fin r, P i.succ) := by
      let _ := D.toLTKStructure; exact Set.definable_iUnion_of_finite fun i => hP i.succ
    rw [hU, H.cls_union (hP 0) hdef ?_, Fin.sum_univ_succ,
      H.cls_iUnion (fun i => P i.succ) (fun i => hP i.succ)
        (fun i j hij => hd (Fin.succ_injective _ |>.ne hij))]
    refine Set.disjoint_left.mpr fun x h0 h1 => ?_
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h1
    exact Set.disjoint_left.mp (hd (Fin.succ_ne_zero j).symm) h0 hj

/-- The class of a finite disjoint union is the sum of the classes. -/
theorem Hyp4K.kcls_sigma (H : D.Hyp4K S) {r : ℕ} (F : Fin r → D.KObj S) :
    H.kcls (KObj.sigma H.closed F) = ∑ i, H.kcls (F i) := by
  show H.vdd.cls (D.toK (⋃ i, tagEmb (A := maxArity fun i => (F i).m) (F i).m i ''
    (F i).carrier)) = _
  have hpiece : ∀ i, D.TKDef S (tagEmb (A := maxArity fun i => (F i).m) (F i).m i ''
      (F i).carrier) := fun i => by
    let _ := D.toLTKStructure
    exact FirstOrder.Language.Calc.DefFun.image (tkFunV_tagEmb H.closed i) (F i).tkDef
  rw [H.cls_iUnion _ hpiece (fun i j hij => tagEmb_disjoint (le_maxArity _ i)
    (le_maxArity _ j) (fun h => hij (Fin.ext h)) _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  symm
  refine H.cls_eq_of_bijOn (F i).tkDef (hpiece i) (F i).subK
    (fun z hz => (KObj.sigma H.closed F).subK z (Set.mem_iUnion.mpr ⟨i, hz⟩))
    (tagEmb (F i).m i) (tkFunV_tagEmb H.closed i)
    ((tagEmb_injective (le_maxArity (fun i => (F i).m) i) i).injOn.bijOn_image)

/-! ### Unions of `VF`-objects -/

/-- The disjoint union of finitely many `VF`-objects. -/
def VFObj.sigma (hS : TKClosed D S) {r : ℕ} (F : Fin r → D.VFObj S) : D.VFObj S where
  m := maxArity (fun i => (F i).m) + 1
  carrier := ⋃ i, tagEmb (F i).m i '' (F i).carrier
  tkDef := by
    let _ := D.toLTKStructure
    exact Set.definable_iUnion_of_finite fun i =>
      FirstOrder.Language.Calc.DefFun.image (tkFunV_tagEmb hS i) (F i).tkDef

/-- The pieces of a union of `VF`-objects. -/
theorem VFObj.sigma_pieces (hS : TKClosed D S) {r : ℕ} (F : Fin r → D.VFObj S) (i : Fin r) :
    D.TKDef S (tagEmb (A := maxArity fun i => (F i).m) (F i).m i '' (F i).carrier) := by
  let _ := D.toLTKStructure
  exact FirstOrder.Language.Calc.DefFun.image (tkFunV_tagEmb hS i) (F i).tkDef

/-- Componentwise isomorphic families have isomorphic unions. -/
theorem VFObj.sigma_iso (hS : TKClosed D S) {r : ℕ} {F G : Fin r → D.VFObj S}
    (h : ∀ i, (F i).Iso (G i)) : (VFObj.sigma hS F).Iso (VFObj.sigma hS G) := by
  have hS0 : (0 : M) ∈ S := LClosed.zero_mem D.interprets_terms hS.closed
  refine VFObj.iso_of_pieces hS0 _ _ (VFObj.sigma_pieces hS F) rfl rfl
    (fun i j hij => tagEmb_disjoint (le_maxArity _ i) (le_maxArity _ j)
      (fun h => hij (Fin.ext h)) _ _)
    (fun i j hij => tagEmb_disjoint (le_maxArity _ i) (le_maxArity _ j)
      (fun h => hij (Fin.ext h)) _ _) fun i => ?_
  obtain ⟨f, hf, hbij⟩ := h i
  obtain ⟨g, hg, hgb, hgf⟩ := tkFunV_invOn (F i).tkDef (VFObj.sigma_pieces hS F i) hS0
    (tkFunV_tagEmb hS i)
    ((tagEmb_injective (le_maxArity (fun i => (F i).m) i) i).injOn.bijOn_image)
  refine ⟨tagEmb (G i).m i ∘ f ∘ g, (hg.comp hf).comp (tkFunV_tagEmb hS i), ?_⟩
  exact ((tagEmb_injective (le_maxArity (fun i => (G i).m) i) i).injOn.bijOn_image).comp
    (hbij.comp hgb)

end TKVFModel

end PseudoExp.Section2
