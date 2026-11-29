module

public import PseudoExpSection4.Tags
public import PseudoExpSection4.OneAddSplit

/-!
# The canonical lifting `𝕃` (Definition 4.5) and Lemma 4.20

* `VFObj.iso_of_embeddings`: two objects that are unions of the injective images of the same
  definable sets are isomorphic. All rearrangements of disjoint unions are instances.
* `GVF hS`: the iso classes of `VF_*`, an additive commutative monoid under disjoint union.
* `liftOne i X = (1 + 𝔪)^i × X` (Definition 4.5); `liftG U = ∐_i 𝕃_i(U_i)` for `U ∈ Λ[≤ n]`.
* `Hyp4K.lift_class`: the class of `𝕃U` depends only on the class of `U` in `𝒪[X]`, additively.
* `Hyp4K.liftOne_blowup`: `𝕃_j(C) ≅ 𝕃_j(C × Q) ⊔ 𝕃_{j−1}(C)`, by `(1 + 𝔪) ∖ {1} ≅ (1 + 𝔪) × Q`.
* `Hyp4K.lemma_4_20`: blowups do not change `𝕃`.
-/

@[expose] public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 PseudoExp.Section4
  Polynomial

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

variable {D : TKVFModel hT hexp M} {S : Set M}

/-! ### Gluing along embeddings -/

/-- Two injective definable images of the same definable set are definably bijective. -/
theorem piece_iso (hS0 : (0 : M) ∈ S) {a p q : ℕ} {X : Set (Fin a → M)} (hX : D.TKDef S X)
    {e : (Fin a → M) → (Fin p → M)} {e' : (Fin a → M) → (Fin q → M)} (he : D.TKFunV S e)
    (he' : D.TKFunV S e') (hinj : Set.InjOn e X) (hinj' : Set.InjOn e' X) :
    ∃ f : (Fin p → M) → (Fin q → M), D.TKFunV S f ∧ Set.BijOn f (e '' X) (e' '' X) := by
  have hP : D.TKDef S (e '' X) := by
    let _ := D.toLTKStructure; exact FirstOrder.Language.Calc.DefFun.image he hX
  obtain ⟨g, hg, hgb, -⟩ := tkFunV_invOn hX hP hS0 he hinj.bijOn_image
  exact ⟨e' ∘ g, hg.comp he', hinj'.bijOn_image.comp hgb⟩

theorem tkDef_image {a p : ℕ} {X : Set (Fin a → M)} (hX : D.TKDef S X)
    {e : (Fin a → M) → (Fin p → M)} (he : D.TKFunV S e) : D.TKDef S (e '' X) := by
  let _ := D.toLTKStructure; exact FirstOrder.Language.Calc.DefFun.image he hX

theorem iUnion_two {α : Type*} (P : Fin 2 → Set α) : (⋃ k, P k) = P 0 ∪ P 1 := by
  ext x; simp [Fin.exists_fin_two]

theorem iUnion_three {α : Type*} (P : Fin 3 → Set α) : (⋃ k, P k) = P 0 ∪ P 1 ∪ P 2 := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi
  · rintro ((h | h) | h) <;> exact Set.mem_iUnion.mpr ⟨_, h⟩

theorem pairwise_two {α : Type*} {P : Fin 2 → Set α} (h : Disjoint (P 0) (P 1)) :
    Pairwise fun k k' => Disjoint (P k) (P k') := by
  intro k k' hk
  fin_cases k <;> fin_cases k' <;> first | exact absurd rfl hk | exact h | exact h.symm

theorem pairwise_three {α : Type*} {P : Fin 3 → Set α} (h01 : Disjoint (P 0) (P 1))
    (h02 : Disjoint (P 0) (P 2)) (h12 : Disjoint (P 1) (P 2)) :
    Pairwise fun k k' => Disjoint (P k) (P k') := by
  intro k k' hk
  fin_cases k <;> fin_cases k' <;> dsimp only at hk ⊢
  all_goals first
    | exact absurd rfl hk
    | exact h01
    | exact h01.symm
    | exact h02
    | exact h02.symm
    | exact h12
    | exact h12.symm

/-! ### The additive monoid of `VF`-classes -/

theorem zero_mem_of_closed (hS : TKClosed D S) : (0 : M) ∈ S :=
  LClosed.zero_mem D.interprets_terms hS.closed

theorem one_mem_of_closed (hS : TKClosed D S) : (1 : M) ∈ S :=
  LClosed.one_mem D.interprets_terms hS.closed

variable (hS : TKClosed D S)

/-- Isomorphism of `VF`-objects, as a setoid. -/
def vfSetoid : Setoid (D.VFObj S) where
  r := VFObj.Iso
  iseqv := ⟨VFObj.Iso.refl, fun h => h.symm (zero_mem_of_closed hS), fun h h' => h.trans h'⟩

/-- The iso classes of `VF_*`. -/
abbrev GVF : Type u := Quotient (vfSetoid hS)

/-- The disjoint union of `VF`-objects. -/
abbrev vsum (A B : D.VFObj S) : D.VFObj S :=
  VFObj.sum (zero_mem_of_closed hS) (one_mem_of_closed hS) A B

variable {hS}

/-- The embedding into the left summand. -/
abbrev jL (m m' : ℕ) (x : Fin m → M) : Fin (m + m' + 1) → M :=
  Fin.snoc (α := fun _ => M) (Fin.append x (0 : Fin m' → M)) 0

/-- The embedding into the right summand. -/
abbrev jR (m m' : ℕ) (y : Fin m' → M) : Fin (m + m' + 1) → M :=
  Fin.snoc (α := fun _ => M) (Fin.append (0 : Fin m → M) y) 1

theorem jL_tk (hS : TKClosed D S) (m m' : ℕ) : D.TKFunV S (jL (M := M) m m') :=
  (vsumL_bij (D := D) (m' := m') Set.univ (zero_mem_of_closed hS)).1

theorem jR_tk (hS : TKClosed D S) (m m' : ℕ) : D.TKFunV S (jR (M := M) m m') :=
  (vsumR_bij (D := D) (m := m) Set.univ (zero_mem_of_closed hS) (one_mem_of_closed hS)).1

theorem jL_inj (m m' : ℕ) : Function.Injective (jL (M := M) m m') := by
  intro x x' h
  funext i
  have := congrFun h (Fin.castSucc (Fin.castAdd m' i))
  simpa only [Fin.snoc_castSucc, Fin.append_left] using this

theorem jR_inj (m m' : ℕ) : Function.Injective (jR (M := M) m m') := by
  intro x x' h
  funext j
  have := congrFun h (Fin.castSucc (Fin.natAdd m j))
  simpa only [Fin.snoc_castSucc, Fin.append_right] using this

theorem jL_jR_disjoint (m m' : ℕ) (X : Set (Fin m → M)) (Y : Set (Fin m' → M)) :
    Disjoint (jL m m' '' X) (jR m m' '' Y) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x, -, rfl⟩ ⟨y, -, e⟩
  have := congrFun e (Fin.last _)
  simp only [Fin.snoc_last] at this
  exact zero_ne_one this.symm

theorem jL_ne_jR {m m' : ℕ} (x : Fin m → M) (y : Fin m' → M) : jL m m' x ≠ jR m m' y := by
  intro e
  have := congrFun e (Fin.last _)
  simp only [Fin.snoc_last] at this
  exact zero_ne_one this

theorem vsum_carrier (A B : D.VFObj S) :
    (vsum hS A B).carrier = jL A.m B.m '' A.carrier ∪ jR A.m B.m '' B.carrier := by
  show vsumL A.carrier ∪ vsumR B.carrier = _
  rw [(vsumL_bij (D := D) (m' := B.m) A.carrier (zero_mem_of_closed hS)).2.image_eq,
    (vsumR_bij (D := D) (m := A.m) B.carrier (zero_mem_of_closed hS)
      (one_mem_of_closed hS)).2.image_eq]

theorem vsum_congr {A A' B B' : D.VFObj S} (hA : A.Iso A') (hB : B.Iso B') :
    (vsum hS A B).Iso (vsum hS A' B') := by
  have hS0 := zero_mem_of_closed hS
  obtain ⟨f, hf, hfb⟩ := hA
  obtain ⟨g, hg, hgb⟩ := hB
  refine VFObj.iso_of_pieces hS0 ![jL A.m B.m '' A.carrier, jR A.m B.m '' B.carrier]
    ![jL A'.m B'.m '' A'.carrier, jR A'.m B'.m '' B'.carrier] ?_ ?_ ?_ ?_ ?_ ?_
  · intro k; fin_cases k
    · exact tkDef_image A.tkDef (jL_tk hS _ _)
    · exact tkDef_image B.tkDef (jR_tk hS _ _)
  · rw [iUnion_two, vsum_carrier]; rfl
  · rw [iUnion_two, vsum_carrier]; rfl
  · exact pairwise_two (jL_jR_disjoint _ _ _ _)
  · exact pairwise_two (jL_jR_disjoint _ _ _ _)
  · intro k; fin_cases k
    · have h1 := piece_iso hS0 A.tkDef (jL_tk hS A.m B.m) (hf.comp (jL_tk hS A'.m B'.m))
        (jL_inj _ _).injOn ((jL_inj _ _).injOn.comp hfb.injOn hfb.mapsTo)
      rw [Set.image_comp, hfb.image_eq] at h1; exact h1
    · have h1 := piece_iso hS0 B.tkDef (jR_tk hS A.m B.m) (hg.comp (jR_tk hS A'.m B'.m))
        (jR_inj _ _).injOn ((jR_inj _ _).injOn.comp hgb.injOn hgb.mapsTo)
      rw [Set.image_comp, hgb.image_eq] at h1; exact h1

theorem vsum_comm (A B : D.VFObj S) : (vsum hS A B).Iso (vsum hS B A) := by
  have hS0 := zero_mem_of_closed hS
  refine VFObj.iso_of_pieces hS0 ![jL A.m B.m '' A.carrier, jR A.m B.m '' B.carrier]
    ![jR B.m A.m '' A.carrier, jL B.m A.m '' B.carrier] ?_ ?_ ?_ ?_ ?_ ?_
  · intro k; fin_cases k
    · exact tkDef_image A.tkDef (jL_tk hS _ _)
    · exact tkDef_image B.tkDef (jR_tk hS _ _)
  · rw [iUnion_two, vsum_carrier]; rfl
  · rw [iUnion_two, vsum_carrier, Set.union_comm]; rfl
  · exact pairwise_two (jL_jR_disjoint _ _ _ _)
  · exact pairwise_two (jL_jR_disjoint _ _ _ _).symm
  · intro k; fin_cases k
    · exact piece_iso hS0 A.tkDef (jL_tk hS _ _) (jR_tk hS _ _) (jL_inj _ _).injOn
        (jR_inj _ _).injOn
    · exact piece_iso hS0 B.tkDef (jR_tk hS _ _) (jL_tk hS _ _) (jR_inj _ _).injOn
        (jL_inj _ _).injOn

theorem mem_vsum_iff (A B : D.VFObj S) (z : Fin (A.m + B.m + 1) → M) :
    z ∈ (vsum hS A B).carrier ↔
      (∃ x ∈ A.carrier, jL A.m B.m x = z) ∨ (∃ y ∈ B.carrier, jR A.m B.m y = z) := by
  rw [vsum_carrier]; rfl

theorem vsum_assoc (A B C : D.VFObj S) :
    (vsum hS (vsum hS A B) C).Iso (vsum hS A (vsum hS B C)) := by
  have hS0 := zero_mem_of_closed hS
  set n₁ := A.m + B.m + 1
  set n₂ := B.m + C.m + 1
  refine VFObj.iso_of_pieces hS0
    ![(jL n₁ C.m ∘ jL A.m B.m) '' A.carrier, (jL n₁ C.m ∘ jR A.m B.m) '' B.carrier,
      jR n₁ C.m '' C.carrier]
    ![jL A.m n₂ '' A.carrier, (jR A.m n₂ ∘ jL B.m C.m) '' B.carrier,
      (jR A.m n₂ ∘ jR B.m C.m) '' C.carrier] ?_ ?_ ?_ ?_ ?_ ?_
  · intro k; fin_cases k
    · exact tkDef_image A.tkDef ((jL_tk hS _ _).comp (jL_tk hS _ _))
    · exact tkDef_image B.tkDef ((jR_tk hS _ _).comp (jL_tk hS _ _))
    · exact tkDef_image C.tkDef (jR_tk hS _ _)
  · rw [iUnion_three]
    ext z
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Set.mem_union]
    refine (mem_vsum_iff (vsum hS A B) C z).trans ?_
    constructor
    · rintro (⟨w, hw, rfl⟩ | ⟨c, hc, rfl⟩)
      · rcases (mem_vsum_iff A B w).mp hw with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
        · exact Or.inl (Or.inl ⟨x, hx, rfl⟩)
        · exact Or.inl (Or.inr ⟨y, hy, rfl⟩)
      · exact Or.inr ⟨c, hc, rfl⟩
    · rintro ((⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨c, hc, rfl⟩)
      · exact Or.inl ⟨_, (mem_vsum_iff A B _).mpr (Or.inl ⟨x, hx, rfl⟩), rfl⟩
      · exact Or.inl ⟨_, (mem_vsum_iff A B _).mpr (Or.inr ⟨y, hy, rfl⟩), rfl⟩
      · exact Or.inr ⟨c, hc, rfl⟩
  · rw [iUnion_three]
    ext z
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Set.mem_union]
    refine (mem_vsum_iff A (vsum hS B C) z).trans ?_
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact Or.inl (Or.inl ⟨x, hx, rfl⟩)
      · rcases (mem_vsum_iff B C w).mp hw with ⟨y, hy, rfl⟩ | ⟨c, hc, rfl⟩
        · exact Or.inl (Or.inr ⟨y, hy, rfl⟩)
        · exact Or.inr ⟨c, hc, rfl⟩
    · rintro ((⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨c, hc, rfl⟩)
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr ⟨_, (mem_vsum_iff B C _).mpr (Or.inl ⟨y, hy, rfl⟩), rfl⟩
      · exact Or.inr ⟨_, (mem_vsum_iff B C _).mpr (Or.inr ⟨c, hc, rfl⟩), rfl⟩
  · refine pairwise_three ?_ ?_ ?_ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      refine Set.disjoint_left.mpr ?_ <;> rintro _ ⟨x, -, rfl⟩ ⟨y, -, e⟩
    · exact jL_ne_jR _ _ (jL_inj _ _ e).symm
    · exact jL_ne_jR _ _ e.symm
    · exact jL_ne_jR _ _ e.symm
  · refine pairwise_three ?_ ?_ ?_ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      refine Set.disjoint_left.mpr ?_ <;> rintro _ ⟨x, -, rfl⟩ ⟨y, -, e⟩
    · exact jL_ne_jR _ _ e.symm
    · exact jL_ne_jR _ _ e.symm
    · exact jL_ne_jR _ _ (jR_inj _ _ e).symm
  · intro k; fin_cases k
    · exact piece_iso hS0 A.tkDef ((jL_tk hS _ _).comp (jL_tk hS _ _)) (jL_tk hS _ _)
        ((jL_inj _ _).comp (jL_inj _ _)).injOn (jL_inj _ _).injOn
    · exact piece_iso hS0 B.tkDef ((jR_tk hS _ _).comp (jL_tk hS _ _))
        ((jL_tk hS _ _).comp (jR_tk hS _ _)) ((jL_inj _ _).comp (jR_inj _ _)).injOn
        ((jR_inj _ _).comp (jL_inj _ _)).injOn
    · exact piece_iso hS0 C.tkDef (jR_tk hS _ _) ((jR_tk hS _ _).comp (jR_tk hS _ _))
        (jR_inj _ _).injOn ((jR_inj _ _).comp (jR_inj _ _)).injOn

theorem vsum_empty (A : D.VFObj S) : (vsum hS (VFObj.empty 0) A).Iso A := by
  have hS0 := zero_mem_of_closed hS
  refine VFObj.Iso.symm hS0 ⟨jR 0 A.m, jR_tk hS _ _, ?_⟩
  have : (vsum hS (VFObj.empty 0) A).carrier = jR 0 A.m '' A.carrier := by
    ext z
    refine (mem_vsum_iff (VFObj.empty 0) A z).trans ⟨?_, fun h => Or.inr h⟩
    rintro (⟨x, hx, -⟩ | h)
    · exact hx.elim
    · exact h
  rw [this]
  exact (jR_inj _ _).injOn.bijOn_image

variable (hS)

instance : Add (GVF hS) :=
  ⟨Quotient.map₂ (vsum hS) fun _ _ h _ _ h' => vsum_congr h h'⟩

instance : Zero (GVF hS) := ⟨⟦VFObj.empty 0⟧⟩

theorem GVF.mk_add (A B : D.VFObj S) :
    (⟦A⟧ + ⟦B⟧ : GVF hS) = ⟦vsum hS A B⟧ := rfl

instance : AddCommMonoid (GVF hS) where
  add_assoc a b c := Quotient.inductionOn₃ a b c fun A B C =>
    Quotient.sound (vsum_assoc A B C)
  zero_add a := Quotient.inductionOn a fun A => Quotient.sound (vsum_empty A)
  add_zero a := Quotient.inductionOn a fun A =>
    Quotient.sound ((vsum_comm A _).trans (vsum_empty A))
  add_comm a b := Quotient.inductionOn₂ a b fun A B => Quotient.sound (vsum_comm A B)
  nsmul := nsmulRec

end TKVFModel

end PseudoExp.Section2
