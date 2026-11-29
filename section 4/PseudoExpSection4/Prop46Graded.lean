module

public import PseudoExpSection4.DimGraded

/-!
# Proposition 4.6 for `VF_n`

* `liftG_iso_of_parts`: if `U ∈ Λ[≤ n]` and `V ∈ Λ[≤ N]` have the same parts in common degrees and
  empty parts elsewhere, then `𝕃U ≅ 𝕃V` (the tagged pieces are re-embedded).
* `Hyp4.prop_4_6_graded`: every object of `VF_n` is isomorphic to `𝕃U` for some `U ∈ Λ[≤ n]`. The
  object `U` is the graded `lg`-data of an `RV`-pullback image of `A`, in degrees `≤ n`; there are no
  points of higher degree since the number of coordinates not frozen is at most `dim A ≤ n`
  (`card_compl_frozenFS_le_dimDef`, with invariance of `dim` under definable bijections).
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

/-- Re-embedding a tagged piece into another ambient arity. -/
theorem retag_bijOn (hS : TKClosed D S) {A₁ A₂ m : ℕ} (h₁ : m ≤ A₁) (h₂ : m ≤ A₂) (i : ℕ)
    (Z : Set (Fin m → M)) :
    ∃ f : (Fin (A₁ + 1) → M) → (Fin (A₂ + 1) → M), D.TKFunV S f ∧
      Set.BijOn f (tagEmb (A := A₁) m i '' Z) (tagEmb (A := A₂) m i '' Z) := by
  let g : (Fin (A₁ + 1) → M) → (Fin m → M) := fun x k => x ⟨k, by omega⟩
  have hg : ∀ z, g (tagEmb (A := A₁) m i z) = z := fun z => funext fun k =>
    tagEmb_low (A := A₁) i z k h₁
  refine ⟨fun x => tagEmb (A := A₂) m i (g x),
    (tkFunV_comp_map (fun k : Fin m => (⟨k, by omega⟩ : Fin (A₁ + 1)))).comp
      (tkFunV_tagEmb hS i), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz, by simp only [hg]⟩
  · rintro _ ⟨z, -, rfl⟩ _ ⟨z', -, rfl⟩ e
    simp only [hg] at e
    rw [tagEmb_injective h₂ i e]
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, by simp only [hg]⟩

theorem liftOne_carrier_empty (hS : TKClosed D S) (i : ℕ) {X : D.KObj S} (h : X.carrier = ∅) :
    (liftOne hS i X).carrier = ∅ := by
  ext z
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hz
  have := hz.2
  rw [h] at this
  exact this

/-- **Re-indexing `𝕃`.** -/
theorem liftG_iso_of_parts (hS : TKClosed D S) {n N : ℕ} (U : D.GObj S n) (V : D.GObj S N)
    (h : ∀ (k : ℕ) (hk : k < n + 1) (hk' : k < N + 1), U.part ⟨k, hk⟩ = V.part ⟨k, hk'⟩)
    (hU : ∀ i : Fin (n + 1), N < i.val → (U.part i).carrier = ∅)
    (hV : ∀ j : Fin (N + 1), n < j.val → (V.part j).carrier = ∅) :
    (liftG hS U).Iso (liftG hS V) := by
  classical
  have hS0 := zero_mem_of_closed hS
  let pU : Fin (n + 1) → Set (Fin (liftG hS U).m → M) := fun i =>
    tagEmb (A := tagPos hS U) (liftOne hS i (U.part i)).m i '' (liftOne hS i (U.part i)).carrier
  let pV : Fin (N + 1) → Set (Fin (liftG hS V).m → M) := fun j =>
    tagEmb (A := tagPos hS V) (liftOne hS j (V.part j)).m j '' (liftOne hS j (V.part j)).carrier
  let PB : Fin (n + 1) → Set (Fin (liftG hS V).m → M) := fun i =>
    if hi : i.val < N + 1 then pV ⟨i, hi⟩ else ∅
  have hpVe : ∀ j : Fin (N + 1), n < j.val → pV j = ∅ := fun j hj => by
    show tagEmb _ _ '' (liftOne hS j (V.part j)).carrier = ∅
    rw [liftOne_carrier_empty hS _ (hV j hj), Set.image_empty]
  refine VFObj.iso_of_pieces' hS0 pU PB (fun i => VFObj.sigma_pieces hS _ i) ?_ ?_ ?_ ?_ ?_
  · rfl
  · ext y
    simp only [Set.mem_iUnion]
    constructor
    · intro hy
      obtain ⟨_, ⟨j, rfl⟩, hy⟩ := hy
      by_cases hj : j.val < n + 1
      · refine ⟨⟨j, hj⟩, ?_⟩
        simp only [PB, show ((⟨j, hj⟩ : Fin (n + 1)) : ℕ) < N + 1 from j.2, dite_true]
        exact hy
      · have h0 : y ∈ pV j := hy
        rw [hpVe j (by omega)] at h0; exact h0.elim
    · rintro ⟨i, hy⟩
      simp only [PB] at hy
      split_ifs at hy with hi
      · exact Set.mem_iUnion.mpr ⟨_, hy⟩
      · exact hy.elim
  · intro i i' hii'
    exact tagEmb_disjoint (liftOne_m_le i) (liftOne_m_le i')
      (fun e => hii' (Fin.ext e)) _ _
  · intro i i' hii'
    simp only [PB]
    split_ifs with h1 h2
    · exact tagEmb_disjoint (liftOne_m_le _) (liftOne_m_le _)
        (fun e => hii' (Fin.ext (by simpa using e))) _ _
    · exact Set.disjoint_empty _
    · exact Set.empty_disjoint _
    · exact Set.empty_disjoint _
  · intro i
    by_cases hi : i.val < N + 1
    · simp only [PB, hi, dite_true, pU, pV]
      obtain ⟨k, hk⟩ := i
      simp only at hi ⊢
      have h₁ := liftOne_m_le (hS := hS) (U := U) ⟨k, hk⟩
      have h₂ := liftOne_m_le (hS := hS) (U := V) ⟨k, hi⟩
      simp only at h₁ h₂
      rw [h k hk hi] at h₁ ⊢
      exact retag_bijOn hS (A₁ := tagPos hS U) (A₂ := tagPos hS V) h₁ h₂ k _
    · have he : pU i = ∅ := by
        show tagEmb _ _ '' (liftOne hS i (U.part i)).carrier = ∅
        rw [liftOne_carrier_empty hS _ (hU i (by omega)), Set.image_empty]
      simp only [PB, hi, dite_false, he]
      exact ⟨fun _ _ => 0, tkFunV_of_coords fun _ => tkFun1_const hS0, Set.bijOn_empty _⟩

/-- **Proposition 4.6 for `VF_n`.** Every object of `VF_n` is isomorphic to `𝕃U` for some
`U ∈ Λ[≤ n]`. -/
theorem Hyp4.prop_4_6_graded (H : D.Hyp4 S) (hd : D.DimHyp) (A : D.VFObj S) {n : ℕ}
    (hA : A.InDim n) : ∃ U : D.GObj S n, A.Iso (liftG H.closed U) := by
  obtain ⟨ℓ, Tc, -, hv, hpb⟩ := cor_3_5 H.yin H.tconvex H.res H.val H.closed H.gamma H.sat
    H.card A.tkDef
  set φ := fun x : Fin A.m → M => D.chainFun Tc (padPt ℓ x)
  have hφ : D.TKFunV S φ := tkFunV_chain_pad hv
  have hX : D.TKDef S (φ '' A.carrier) := tkDef_image A.tkDef hφ
  have hXe : φ '' A.carrier = D.chainFun Tc '' padTo ℓ A.carrier := by
    rw [padTo, Set.image_image]
  have hpb' : D.IsRVPullback (φ '' A.carrier) := hXe ▸ hpb
  have hbij : Set.BijOn φ A.carrier (φ '' A.carrier) := (chain_pad_injOn hv).bijOn_image
  have hdim : D.dimDef (φ '' A.carrier) = D.dimDef A.carrier := by
    let _ := D.toLTKStructure
    exact (dimDef_eq_of_bijOn hd (Set.Definable.mono A.tkDef (Set.subset_univ _))
      (Set.Definable.mono hX (Set.subset_univ _)) (Set.Definable.mono hφ (Set.subset_univ _))
      hbij).symm
  let U : D.GObj S n := ⟨fun i => pullbackPart H.closed hX i⟩
  refine ⟨U, ((show A.Iso ⟨A.m + ℓ, φ '' A.carrier, hX⟩ from ⟨φ, hφ, hbij⟩).trans
    (pullback_iso H.closed hX hpb')).trans (VFObj.Iso.symm H.zero_mem ?_)⟩
  refine liftG_iso_of_parts H.closed U (pullbackG H.closed hX) (fun k hk hk' => rfl) ?_ ?_
  · intro i hi
    show (pullbackPart H.closed hX i).carrier = ∅
    rw [pullbackPart_carrier]
    exact codesOf_eq_empty hi
  · intro j hj
    show (pullbackPart H.closed hX j).carrier = ∅
    rw [pullbackPart_carrier]
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro u ⟨x, hx, -, hk, -⟩
    have h1 := card_compl_frozenFS_le_dimDef hd (by
      let _ := D.toLTKStructure; exact Set.Definable.mono hX (Set.subset_univ _)) hpb' hx
    rw [hk, hdim] at h1
    have h2 := h1.trans hA
    norm_cast at h2
    omega


/-! ### `𝕃` maps `Λ[≤ n]` into `VF_n` -/

theorem univDef_of_tkDef {P : Set M} {n : ℕ} {A : Set (Fin n → M)} (h : D.TKDef P A) :
    letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) A := by
  let _ := D.toLTKStructure
  exact Set.Definable.mono h (Set.subset_univ _)

theorem dimDef_liftOne_le (hd : D.DimHyp) (hS : TKClosed D S) (i : ℕ) (X : D.KObj S) :
    D.dimDef (liftOne hS i X).carrier ≤ i := by
  let f : (Fin (i + X.m) → M) → Fin i ⊕ Fin X.m → M :=
    fun z => Sum.elim (fun r => z (Fin.castAdd X.m r)) (fun j => z (Fin.natAdd i j))
  have hf : D.TKFunV (Set.univ : Set M) f := tkFunV_of_coords fun q => by
    rcases q with r | j
    · exact tkFun1_var _
    · exact tkFun1_var _
  refine dimDef_le_of_isDefInj hd (univDef_of_tkDef (liftOne hS i X).tkDef) ⟨hf, ?_, ?_⟩
  · intro z _ z' _ e
    funext q
    refine Fin.addCases (fun r => ?_) (fun j => ?_) q
    · exact congrFun e (Sum.inl r)
    · exact congrFun e (Sum.inr j)
  · intro z hz j
    exact X.subK _ hz.2 j

theorem dimDef_biUnion_le (hd : D.DimHyp) {n k : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (P : ι → Set (Fin n → M))
    (hP : ∀ i, letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) (P i))
    (h : ∀ i ∈ s, D.dimDef (P i) ≤ k) : D.dimDef (⋃ i ∈ s, P i) ≤ k := by
  let _ := D.toLTKStructure
  induction s using Finset.induction_on with
  | empty => rw [dimDef_eq_bot_of_eq_empty (by simp)]; exact bot_le
  | insert j s hj ih =>
    rw [Finset.set_biUnion_insert, dimDef_union hd (hP j)
      (Set.definable_biUnion_finset (fun i => hP i) s)]
    exact max_le (h j (by simp)) (ih fun i hi => h i (by simp [hi]))

/-- **`𝕃U ∈ VF_n` for `U ∈ Λ[≤ n]`.** -/
theorem liftG_inDim (hd : D.DimHyp) (hS : TKClosed D S) {n : ℕ} (U : D.GObj S n) :
    (liftG hS U).InDim n := by
  classical
  have : (liftG hS U).carrier = ⋃ i ∈ (Finset.univ : Finset (Fin (n + 1))),
      tagEmb (A := tagPos hS U) (liftOne hS i (U.part i)).m i '' (liftOne hS i (U.part i)).carrier := by
    ext x; simp only [Finset.mem_univ, Set.iUnion_true]; exact Iff.rfl
  show D.dimDef (liftG hS U).carrier ≤ n
  rw [this]
  refine dimDef_biUnion_le hd _ _ (fun i => univDef_of_tkDef (VFObj.sigma_pieces hS _ i))
    fun i _ => ?_
  refine (dimDef_image_le hd (univDef_of_tkDef (liftOne hS i (U.part i)).tkDef)
    (by let _ := D.toLTKStructure
        exact Set.Definable.mono (tkFunV_tagEmb (D := D) (A := tagPos hS U) hS i)
          (Set.subset_univ _))).trans
    ((dimDef_liftOne_le hd hS i (U.part i)).trans ?_)
  exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp i.2)

end TKVFModel

end PseudoExp.Section2
