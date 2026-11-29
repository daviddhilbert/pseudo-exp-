module

public import PseudoExpSection4.Blowups
public import PseudoExpSection3.GeoDef

/-!
# The `VF`-categories (Definition 4.1)

* `VFObj S`: an object of `VF_*`, an `S`-definable subset of some `VF^m`. `VFObj.Iso`: there is an
  `S`-definable bijection. `VFObj.InDim A n`: `dim(A) ≤ n` (Section 2's `dimDef`), so that the
  objects of `VF_n` are those with `InDim A n` (Definition 4.1).
* `VFObj.Iso` is an equivalence: the inverse of an `S`-definable bijection is `S`-definable
  (`tkFunV_invOn`).
* `iso_of_pieces`: two objects cut into finitely many matching definable pieces, the pieces pairwise
  isomorphic, are isomorphic (the bijections are glued).
* `VFObj.sum`, `VFObj.prod`: disjoint union (with a tag coordinate) and product.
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

variable (D S) in
/-- An object of `VF_*` (Definition 4.1): an `S`-definable subset of `VF^m`. -/
structure VFObj where
  m : ℕ
  carrier : Set (Fin m → M)
  tkDef : D.TKDef S carrier

/-- `dim(A) ≤ n`: `A` is an object of `VF_n`. -/
def VFObj.InDim (A : D.VFObj S) (n : ℕ) : Prop := D.dimDef A.carrier ≤ n

/-- Isomorphism in `VF_*`: an `S`-definable bijection. -/
def VFObj.Iso (A B : D.VFObj S) : Prop :=
  ∃ f : (Fin A.m → M) → (Fin B.m → M), D.TKFunV S f ∧ Set.BijOn f A.carrier B.carrier

theorem VFObj.Iso.refl (A : D.VFObj S) : A.Iso A :=
  ⟨id, tkFunV_comp_map id, Set.bijOn_id _⟩

theorem VFObj.Iso.trans {A B C : D.VFObj S} (h : A.Iso B) (h' : B.Iso C) : A.Iso C := by
  obtain ⟨f, hf, hfb⟩ := h
  obtain ⟨g, hg, hgb⟩ := h'
  exact ⟨g ∘ f, hf.comp hg, hgb.comp hfb⟩

/-- The inverse of an `S`-definable bijection between `S`-definable sets is `S`-definable (on the
target; `0` elsewhere). -/
theorem tkFunV_invOn {m m' : ℕ} {A : Set (Fin m → M)} {B : Set (Fin m' → M)}
    (hA : D.TKDef S A) (hB : D.TKDef S B) (hS0 : (0 : M) ∈ S)
    {f : (Fin m → M) → (Fin m' → M)} (hf : D.TKFunV S f) (hbij : Set.BijOn f A B) :
    ∃ g : (Fin m' → M) → (Fin m → M), D.TKFunV S g ∧ Set.BijOn g B A ∧
      ∀ x ∈ A, g (f x) = x := by
  classical
  let g : (Fin m' → M) → (Fin m → M) := fun y =>
    if h : ∃ x ∈ A, f x = y then h.choose else 0
  have hg1 : ∀ x ∈ A, g (f x) = x := by
    intro x hx
    have h : ∃ x' ∈ A, f x' = f x := ⟨x, hx, rfl⟩
    simp only [g, dite_eq_left h]
    exact hbij.injOn h.choose_spec.1 hx h.choose_spec.2
  have hgy : ∀ y ∈ B, g y ∈ A ∧ f (g y) = y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy
    rw [hg1 x hx]; exact ⟨hx, rfl⟩
  refine ⟨g, ?_, ⟨fun y hy => (hgy y hy).1, fun y hy y' hy' e => ?_, fun x hx =>
    ⟨f x, hbij.mapsTo hx, hg1 x hx⟩⟩, hg1⟩
  · -- the graph of `g`
    have hgr : {v : Fin m' ⊕ Fin m → M | v ∘ Sum.inr = g (v ∘ Sum.inl)} =
        {v | (v ∘ Sum.inr ∈ A ∧ f (v ∘ Sum.inr) = v ∘ Sum.inl) ∨
          (v ∘ Sum.inl ∉ B ∧ v ∘ Sum.inr = 0)} := by
      ext v
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro e
        by_cases hy : v ∘ Sum.inl ∈ B
        · left; rw [e]; exact hgy _ hy
        · right
          refine ⟨hy, ?_⟩
          rw [e]
          have : ¬ ∃ x ∈ A, f x = v ∘ Sum.inl := fun ⟨x, hx, hfx⟩ => hy (hfx ▸ hbij.mapsTo hx)
          simp only [g, dif_neg this]
      · rintro (⟨hx, hfx⟩ | ⟨hy, h0⟩)
        · rw [← hfx, hg1 _ hx]
        · rw [h0]
          have : ¬ ∃ x ∈ A, f x = v ∘ Sum.inl := fun ⟨x, hx, hfx⟩ => hy (hfx ▸ hbij.mapsTo hx)
          simp only [g, dif_neg this]
    show D.TKDef S _
    rw [hgr]
    have hfg : D.TKDef S {v : Fin m' ⊕ Fin m → M | f (v ∘ Sum.inr) = v ∘ Sum.inl} := by
      have h1 : D.TKDef S {v : Fin m ⊕ Fin m' → M | v ∘ Sum.inr = f (v ∘ Sum.inl)} := hf
      refine (tkDef_comp (Sum.swap : Fin m ⊕ Fin m' → Fin m' ⊕ Fin m) h1).congr ?_
      ext v
      simp only [Set.mem_ofPred_eq]
      exact eq_comm
    have h0 : D.TKDef S {v : Fin m' ⊕ Fin m → M | v ∘ Sum.inr = 0} := by
      let _ := D.toLTKStructure
      have : {v : Fin m' ⊕ Fin m → M | v ∘ Sum.inr = 0} = ⋂ j, {v | v (Sum.inr j) = 0} := by
        ext v; simp [funext_iff]
      rw [this]
      exact Set.definable_iInter_of_finite fun j =>
        FirstOrder.Language.Calc.definable_eq_const _ hS0
    exact ((tkDef_comp Sum.inr hA).inter hfg).union ((tkDef_comp Sum.inl hB).compl.inter h0)
  · rw [← (hgy y hy).2, ← (hgy y' hy').2, e]

theorem VFObj.Iso.symm {A B : D.VFObj S} (hS0 : (0 : M) ∈ S) (h : A.Iso B) : B.Iso A := by
  obtain ⟨f, hf, hbij⟩ := h
  obtain ⟨g, hg, hgb, -⟩ := tkFunV_invOn A.tkDef B.tkDef hS0 hf hbij
  exact ⟨g, hg, hgb⟩

/-! ### Gluing -/

/-- **Gluing.** If the carriers of `A` and `B` are cut into `r` matching definable pieces, pairwise
disjoint, and corresponding pieces are definably bijective, then `A ≅ B`. -/
theorem VFObj.iso_of_pieces (hS0 : (0 : M) ∈ S) {A B : D.VFObj S} {r : ℕ}
    (PA : Fin r → Set (Fin A.m → M)) (PB : Fin r → Set (Fin B.m → M))
    (hPA : ∀ k, D.TKDef S (PA k)) (hA : A.carrier = ⋃ k, PA k) (hB : B.carrier = ⋃ k, PB k)
    (hdA : Pairwise fun k k' => Disjoint (PA k) (PA k'))
    (hdB : Pairwise fun k k' => Disjoint (PB k) (PB k'))
    (hiso : ∀ k, ∃ f : (Fin A.m → M) → (Fin B.m → M), D.TKFunV S f ∧ Set.BijOn f (PA k) (PB k)) :
    A.Iso B := by
  classical
  choose f hf hbij using hiso
  -- the piece of a point
  have hpiece : ∀ x ∈ A.carrier, ∃! k, x ∈ PA k := by
    intro x hx
    rw [hA, Set.mem_iUnion] at hx
    obtain ⟨k, hk⟩ := hx
    exact ⟨k, hk, fun k' hk' => by_contra fun hne =>
      Set.disjoint_left.mp (hdA hne) hk' hk⟩
  let F : (Fin A.m → M) → (Fin B.m → M) := fun x =>
    if h : ∃ k, x ∈ PA k then f h.choose x else 0
  have hF : ∀ k, ∀ x ∈ PA k, F x = f k x := by
    intro k x hx
    have h : ∃ k, x ∈ PA k := ⟨k, hx⟩
    have hk : h.choose = k := by
      by_contra hne
      exact Set.disjoint_left.mp (hdA hne) h.choose_spec hx
    simp only [F, dite_eq_left h, hk]
  refine ⟨F, ?_, ⟨fun x hx => ?_, fun x hx x' hx' e => ?_, fun y hy => ?_⟩⟩
  · -- the graph of `F`: piecewise
    have hgr : {v : Fin A.m ⊕ Fin B.m → M | v ∘ Sum.inr = F (v ∘ Sum.inl)} =
        (⋃ k, {v | v ∘ Sum.inl ∈ PA k ∧ v ∘ Sum.inr = f k (v ∘ Sum.inl)}) ∪
          {v | (∀ k, v ∘ Sum.inl ∉ PA k) ∧ v ∘ Sum.inr = 0} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion]
      constructor
      · intro e
        by_cases h : ∃ k, v ∘ Sum.inl ∈ PA k
        · obtain ⟨k, hk⟩ := h
          exact Or.inl ⟨k, hk, e.trans (hF k _ hk)⟩
        · have h' : ∀ k, v ∘ Sum.inl ∉ PA k := fun k hk => h ⟨k, hk⟩
          refine Or.inr ⟨h', e.trans ?_⟩
          simp only [F, dif_neg h]
      · rintro (⟨k, hk, e⟩ | ⟨h, e⟩)
        · rw [e, hF k _ hk]
        · rw [e]
          have h' : ¬ ∃ k, v ∘ Sum.inl ∈ PA k := fun ⟨k, hk⟩ => h k hk
          simp only [F, dif_neg h']
    show D.TKDef S _
    rw [hgr]
    let _ := D.toLTKStructure
    have h0 : D.TKDef S {v : Fin A.m ⊕ Fin B.m → M | v ∘ Sum.inr = 0} := by
      have : {v : Fin A.m ⊕ Fin B.m → M | v ∘ Sum.inr = 0} = ⋂ j, {v | v (Sum.inr j) = 0} := by
        ext v; simp [funext_iff]
      rw [this]
      exact Set.definable_iInter_of_finite fun j =>
        FirstOrder.Language.Calc.definable_eq_const _ hS0
    refine TKDef.union (Set.definable_iUnion_of_finite fun k =>
      (tkDef_comp Sum.inl (hPA k)).inter (hf k)) (TKDef.inter ?_ h0)
    exact (show D.TKDef S (⋂ k, {v : Fin A.m ⊕ Fin B.m → M | v ∘ Sum.inl ∈ PA k}ᶜ) from
      Set.definable_iInter_of_finite fun k => (tkDef_comp Sum.inl (hPA k)).compl).congr
      (by ext v; simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]; exact Iff.rfl)
  · obtain ⟨k, hk, -⟩ := hpiece x hx
    rw [hF k x hk, hB]
    exact Set.mem_iUnion.mpr ⟨k, (hbij k).mapsTo hk⟩
  · obtain ⟨k, hk, -⟩ := hpiece x hx
    obtain ⟨k', hk', -⟩ := hpiece x' hx'
    rw [hF k x hk, hF k' x' hk'] at e
    by_cases hkk : k = k'
    · subst hkk; exact (hbij k).injOn hk hk' e
    · exact absurd e fun e' => Set.disjoint_left.mp (hdB hkk) ((hbij k).mapsTo hk)
        (e' ▸ (hbij k').mapsTo hk')
  · rw [hB, Set.mem_iUnion] at hy
    obtain ⟨k, hk⟩ := hy
    obtain ⟨x, hx, rfl⟩ := (hbij k).surjOn hk
    exact ⟨x, by rw [hA]; exact Set.mem_iUnion.mpr ⟨k, hx⟩, hF k x hx⟩

/-! ### Sums and products -/

/-- The empty object of `VF^m`. -/
def VFObj.empty (m : ℕ) : D.VFObj S := ⟨m, ∅, tkDef_empty⟩

/-- The product of two objects. -/
def VFObj.prod (A B : D.VFObj S) : D.VFObj S where
  m := A.m + B.m
  carrier := {z | (fun i => z (Fin.castAdd B.m i)) ∈ A.carrier ∧
    (fun j => z (Fin.natAdd A.m j)) ∈ B.carrier}
  tkDef := (tkDef_comp (Fin.castAdd B.m) A.tkDef).inter (tkDef_comp (Fin.natAdd A.m) B.tkDef)

/-- The left summand: `(x, 0, 0)`. -/
def vsumL {m m' : ℕ} (A : Set (Fin m → M)) : Set (Fin (m + m' + 1) → M) :=
  {z | (fun i => z (Fin.castSucc (Fin.castAdd m' i))) ∈ A ∧
    (∀ j, z (Fin.castSucc (Fin.natAdd m j)) = 0) ∧ z (Fin.last _) = 0}

/-- The right summand: `(0, y, 1)`. -/
def vsumR {m m' : ℕ} (B : Set (Fin m' → M)) : Set (Fin (m + m' + 1) → M) :=
  {z | (∀ i, z (Fin.castSucc (Fin.castAdd m' i)) = 0) ∧
    (fun j => z (Fin.castSucc (Fin.natAdd m j))) ∈ B ∧ z (Fin.last _) = 1}

theorem tkDef_vsumL {m m' : ℕ} {A : Set (Fin m → M)} (hA : D.TKDef S A) (hS0 : (0 : M) ∈ S) :
    D.TKDef S (vsumL (m' := m') A) := by
  let _ := D.toLTKStructure
  refine (tkDef_comp (fun i => Fin.castSucc (Fin.castAdd m' i)) hA).inter (TKDef.inter ?_ ?_)
  · have h' : D.TKDef S (⋂ j, {z : Fin (m + m' + 1) → M |
        z (Fin.castSucc (Fin.natAdd m j)) = 0}) :=
      Set.definable_iInter_of_finite fun j =>
        FirstOrder.Language.Calc.definable_eq_const _ hS0
    exact h'.congr (by ext z; simp only [Set.mem_iInter]; exact Iff.rfl)
  · exact FirstOrder.Language.Calc.definable_eq_const _ hS0

theorem tkDef_vsumR {m m' : ℕ} {B : Set (Fin m' → M)} (hB : D.TKDef S B) (hS0 : (0 : M) ∈ S)
    (hS1 : (1 : M) ∈ S) : D.TKDef S (vsumR (m := m) B) := by
  let _ := D.toLTKStructure
  refine TKDef.inter ?_ ((tkDef_comp (fun j => Fin.castSucc (Fin.natAdd m j)) hB).inter ?_)
  · have h' : D.TKDef S (⋂ i, {z : Fin (m + m' + 1) → M |
        z (Fin.castSucc (Fin.castAdd m' i)) = 0}) :=
      Set.definable_iInter_of_finite fun i =>
        FirstOrder.Language.Calc.definable_eq_const _ hS0
    exact h'.congr (by ext z; simp only [Set.mem_iInter]; exact Iff.rfl)
  · exact FirstOrder.Language.Calc.definable_eq_const _ hS1

theorem disjoint_vsumL_vsumR {m m' : ℕ} (A : Set (Fin m → M)) (B : Set (Fin m' → M)) :
    Disjoint (vsumL (m' := m') A) (vsumR (m := m) B) :=
  Set.disjoint_left.mpr fun z hL hR => zero_ne_one (hL.2.2.symm.trans hR.2.2)

/-- The disjoint union of two objects. -/
def VFObj.sum (hS0 : (0 : M) ∈ S) (hS1 : (1 : M) ∈ S) (A B : D.VFObj S) : D.VFObj S where
  m := A.m + B.m + 1
  carrier := vsumL A.carrier ∪ vsumR B.carrier
  tkDef := (tkDef_vsumL A.tkDef hS0).union (tkDef_vsumR B.tkDef hS0 hS1)

/-- The embedding `x ↦ (x, 0, 0)` is definable and a bijection onto the left summand. -/
theorem vsumL_bij {m m' : ℕ} (A : Set (Fin m → M)) (hS0 : (0 : M) ∈ S) :
    D.TKFunV S (fun x : Fin m → M => Fin.snoc (α := fun _ => M) (Fin.append x (0 : Fin m' → M)) 0)
      ∧ Set.BijOn (fun x : Fin m → M => Fin.snoc (α := fun _ => M)
        (Fin.append x (0 : Fin m' → M)) 0) A (vsumL A) := by
  refine ⟨?_, ⟨fun x hx => ?_, fun x _ x' _ e => ?_, fun z hz => ?_⟩⟩
  · let _ := D.toLTKStructure
    refine FirstOrder.Language.Calc.defFun_of_coords fun i => ?_
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]
      exact FirstOrder.Language.Calc.defFun1_const (L' := LTK L) hS0
    · simp only [Fin.snoc_castSucc]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp only [Fin.append_left]
        exact FirstOrder.Language.Calc.defFun1_var (L' := LTK L) i
      · simp only [Fin.append_right, Pi.zero_apply]
        exact FirstOrder.Language.Calc.defFun1_const (L' := LTK L) hS0
  · refine ⟨by simpa only [Fin.snoc_castSucc, Fin.append_left] using hx,
      fun j => by simp only [Fin.snoc_castSucc, Fin.append_right, Pi.zero_apply],
      by simp only [Fin.snoc_last]⟩
  · funext i
    have := congrFun e (Fin.castSucc (Fin.castAdd m' i))
    simpa only [Fin.snoc_castSucc, Fin.append_left] using this
  · refine ⟨fun i => z (Fin.castSucc (Fin.castAdd m' i)), hz.1, ?_⟩
    funext k
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp only [Fin.snoc_last, hz.2.2]
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp only [Fin.snoc_castSucc, Fin.append_left]
      · simp only [Fin.snoc_castSucc, Fin.append_right, Pi.zero_apply, hz.2.1 j]

/-- The embedding `y ↦ (0, y, 1)` is definable and a bijection onto the right summand. -/
theorem vsumR_bij {m m' : ℕ} (B : Set (Fin m' → M)) (hS0 : (0 : M) ∈ S) (hS1 : (1 : M) ∈ S) :
    D.TKFunV S (fun y : Fin m' → M => Fin.snoc (α := fun _ => M) (Fin.append (0 : Fin m → M) y) 1)
      ∧ Set.BijOn (fun y : Fin m' → M => Fin.snoc (α := fun _ => M)
        (Fin.append (0 : Fin m → M) y) 1) B (vsumR B) := by
  refine ⟨?_, ⟨fun y hy => ?_, fun y _ y' _ e => ?_, fun z hz => ?_⟩⟩
  · let _ := D.toLTKStructure
    refine FirstOrder.Language.Calc.defFun_of_coords fun i => ?_
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]
      exact FirstOrder.Language.Calc.defFun1_const (L' := LTK L) hS1
    · simp only [Fin.snoc_castSucc]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp only [Fin.append_left, Pi.zero_apply]
        exact FirstOrder.Language.Calc.defFun1_const (L' := LTK L) hS0
      · simp only [Fin.append_right]
        exact FirstOrder.Language.Calc.defFun1_var (L' := LTK L) j
  · refine ⟨fun i => by simp only [Fin.snoc_castSucc, Fin.append_left, Pi.zero_apply],
      by simpa only [Fin.snoc_castSucc, Fin.append_right] using hy, by simp only [Fin.snoc_last]⟩
  · funext j
    have := congrFun e (Fin.castSucc (Fin.natAdd m j))
    simpa only [Fin.snoc_castSucc, Fin.append_right] using this
  · refine ⟨fun j => z (Fin.castSucc (Fin.natAdd m j)), hz.2.1, ?_⟩
    funext k
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp only [Fin.snoc_last, hz.2.2]
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp only [Fin.snoc_castSucc, Fin.append_left, Pi.zero_apply, hz.1 i]
      · simp only [Fin.snoc_castSucc, Fin.append_right]

end TKVFModel

end PseudoExp.Section2
