module

public import PseudoExpSection4.Lemma420

/-!
# An `RV`-pullback is `𝕃` of its graded `lg`-data

For an `S`-definable `RV`-pullback `X ⊆ VF^N`, a point `x` lies in the polydisc of `lg`-data
`lgv x` whose frozen coordinates are `frozen X (lgv x)`. Grouping the points by the set `F` of
frozen coordinates (`patSet X F`), and reading
`x ↦ ((x_i / lg x_i)_{i ∉ F}, (1_{i ∈ F})_i, (ac lg x_i)_i, (vv lg x_i)_i)`,
gives `X ≅ 𝕃(pullbackG X)`, where `pullbackG X ∈ Λ[≤ N]` has in degree `k` the codes of the
points with `k` coordinates not frozen (`pullback_iso`). This is the reading of an `RV`-pullback as
an object of `Λ[≤ N]` used in Proposition 4.6 and before Lemma 4.14.
-/

@[expose] public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 PseudoExp.Section4
  Polynomial SignedValuedData

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

variable {D : TKVFModel hT hexp M} {S : Set M}

/-- Gluing over a finite index type. -/
theorem VFObj.iso_of_pieces' (hS0 : (0 : M) ∈ S) {A B : D.VFObj S} {ι : Type*} [Fintype ι]
    (PA : ι → Set (Fin A.m → M)) (PB : ι → Set (Fin B.m → M))
    (hPA : ∀ k, D.TKDef S (PA k)) (hA : A.carrier = ⋃ k, PA k) (hB : B.carrier = ⋃ k, PB k)
    (hdA : Pairwise fun k k' => Disjoint (PA k) (PA k'))
    (hdB : Pairwise fun k k' => Disjoint (PB k) (PB k'))
    (hiso : ∀ k, ∃ f : (Fin A.m → M) → (Fin B.m → M), D.TKFunV S f ∧ Set.BijOn f (PA k) (PB k)) :
    A.Iso B := by
  set e := Fintype.equivFin ι
  refine VFObj.iso_of_pieces hS0 (fun k => PA (e.symm k)) (fun k => PB (e.symm k))
    (fun k => hPA _) ?_ ?_ (fun k k' h => hdA (e.symm.injective.ne h))
    (fun k k' h => hdB (e.symm.injective.ne h)) (fun k => hiso _)
  · rw [hA]; ext x; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨k, hk⟩ => ⟨e k, by simpa using hk⟩, fun ⟨k, hk⟩ => ⟨_, hk⟩⟩
  · rw [hB]; ext x; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨k, hk⟩ => ⟨e k, by simpa using hk⟩, fun ⟨k, hk⟩ => ⟨_, hk⟩⟩

variable {N : ℕ}

/-- The points of `X` whose set of frozen coordinates is `F`. -/
def patSet (X : Set (Fin N → M)) (F : Finset (Fin N)) : Set (Fin N → M) :=
  {x | x ∈ X ∧ ∀ i, i ∈ F ↔ i ∈ D.frozen X (D.lgv x)}

/-- Membership of a coordinate in the frozen set of the fiber of `x` is definable. -/
theorem tkDef_mem_frozen' {X : Set (Fin N → M)} (hX : D.TKDef S X) (i : Fin N) :
    D.TKDef S {x : Fin N → M | i ∈ D.frozen X (D.lgv x)} := by
  -- `∀ y, y ∈ X → lgv y = lgv x → y i = lg (x i)`
  have h1 : D.TKDef S {v : Fin N ⊕ Fin N → M | v ∘ Sum.inr ∈ X →
      (∀ j, D.lg (v (Sum.inr j)) = D.lg (v (Sum.inl j))) →
      v (Sum.inr i) = D.lg (v (Sum.inl i))} := by
    refine tkDef_imp (tkDef_comp Sum.inr hX) (tkDef_imp ?_ ?_)
    · let _ := D.toLTKStructure
      exact (show D.TKDef S (⋂ j, {v : Fin N ⊕ Fin N → M |
          D.lg (v (Sum.inr j)) = D.lg (v (Sum.inl j))}) from
        Set.definable_iInter_of_finite fun j => tkDef_eq (tkFun1_var _).lg (tkFun1_var _).lg).congr
        (by ext v; simp only [Set.mem_iInter]; exact Iff.rfl)
    · exact tkDef_eq (tkFun1_var _) (tkFun1_var _).lg
  refine (tkDef_forall (R := fun (x : Fin N → M) (y : Fin N → M) => y ∈ X →
      (∀ j, D.lg (y j) = D.lg (x j)) → y i = D.lg (x i)) h1).congr ?_
  ext x
  exact ⟨fun h y hy hyx => h y hy (fun j => congrFun hyx j),
    fun h y hy hyx => h y hy (funext hyx)⟩

theorem tkDef_patSet {X : Set (Fin N → M)} (hX : D.TKDef S X) (F : Finset (Fin N)) :
    D.TKDef S (patSet (D := D) X F) := by
  let _ := D.toLTKStructure
  refine hX.inter ?_
  exact (show D.TKDef S (⋂ i, {x : Fin N → M | i ∈ F ↔ i ∈ D.frozen X (D.lgv x)}) from
    Set.definable_iInter_of_finite fun i => by
      by_cases hi : i ∈ F
      · exact (tkDef_mem_frozen' hX i).congr (by ext x; simp [hi])
      · exact (tkDef_mem_frozen' hX i).compl.congr (by ext x; simp [hi])).congr
    (by ext x; simp only [Set.mem_iInter]; exact Iff.rfl)

/-- The enumeration of the coordinates not in `F`. -/
noncomputable def enumC (F : Finset (Fin N)) : Fin Fᶜ.card → Fin N :=
  Fᶜ.orderEmbOfFin rfl

theorem enumC_mem (F : Finset (Fin N)) (r : Fin Fᶜ.card) : enumC F r ∉ F :=
  Finset.mem_compl.mp (Fᶜ.orderEmbOfFin_mem rfl r)

theorem enumC_injective (F : Finset (Fin N)) : Function.Injective (enumC F) :=
  (Fᶜ.orderEmbOfFin rfl).injective

theorem exists_enumC (F : Finset (Fin N)) {i : Fin N} (hi : i ∉ F) : ∃ r, enumC F r = i := by
  have : i ∈ Set.range (enumC F) := by
    rw [enumC, Finset.range_orderEmbOfFin]; simpa using hi
  exact this

/-- The code of a point: indicator of `F`, then `ac ∘ lg`, then `vv ∘ lg`. -/
noncomputable def codeF (D : TKVFModel hT hexp M) (F : Finset (Fin N)) (x : Fin N → M) :
    Fin (N + N + N) → M :=
  haveI := Classical.decEq (Fin N)
  Fin.append (Fin.append (fun i => if i ∈ F then (1 : M) else 0) fun i => D.ac (D.lg (x i)))
    fun i => D.vv (D.lg (x i))

/-- The reading of a point with frozen set `F`. -/
noncomputable def psiF (D : TKVFModel hT hexp M) (F : Finset (Fin N)) (x : Fin N → M) :
    Fin (Fᶜ.card + (N + N + N)) → M :=
  Fin.append (fun r => x (enumC F r) / D.lg (x (enumC F r))) (codeF D F x)

/-- The degree-`k` part of `pullbackG X`. -/
noncomputable def pullbackPart (hS : TKClosed D S) {X : Set (Fin N → M)} (hX : D.TKDef S X)
    (k : ℕ) : D.KObj S where
  m := N + N + N
  carrier := ⋃ F ∈ Finset.univ.filter (fun F : Finset (Fin N) => Fᶜ.card = k),
    codeF D F '' patSet (D := D) X F
  tkDef := by
    let _ := D.toLTKStructure
    refine Set.definable_biUnion_finset (fun F => ?_) _
    refine FirstOrder.Language.Calc.DefFun.image ?_ (tkDef_patSet hX F)
    refine tkFunV_of_coords fun k => ?_
    refine Fin.addCases (fun k => ?_) (fun i => ?_) k
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · simp only [codeF, Fin.append_left]
        by_cases hi : i ∈ F
        · simp only [hi, if_true]
          exact tkFun1_const (D := D) (α := Fin N) (one_mem_of_closed hS)
        · simp only [hi, if_false]
          exact tkFun1_const (D := D) (α := Fin N) (zero_mem_of_closed hS)
      · simp only [codeF, Fin.append_left, Fin.append_right]
        exact (tkFun1_var (D := D) (P := S) i).lg.ac
    · simp only [codeF, Fin.append_right]
      exact (tkFun1_var (D := D) (P := S) i).lg.vv
  subK := by
    intro u hu
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨F, -, x, -, rfl⟩ := hu
    intro k
    refine Fin.addCases (fun k => ?_) (fun i => ?_) k
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · simp only [codeF, Fin.append_left]
        split_ifs
        · exact D.K.one_mem
        · exact D.K.zero_mem
      · simp only [codeF, Fin.append_left, Fin.append_right]
        exact D.toSignedValuedData.ac_mem_K _
    · simp only [codeF, Fin.append_right]
      rcases eq_or_ne (D.lg (x i)) 0 with h | h
      · rw [h, D.vv_zero]; exact D.K.zero_mem
      · exact D.vv_mem _ h

/-- The graded object of the `lg`-data of an `RV`-pullback. -/
noncomputable def pullbackG (hS : TKClosed D S) {X : Set (Fin N → M)} (hX : D.TKDef S X) :
    D.GObj S N := ⟨fun k => pullbackPart hS hX k⟩

end TKVFModel

end PseudoExp.Section2
