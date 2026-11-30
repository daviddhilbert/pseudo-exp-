module

public import PseudoExpSection3.Glue

/-!
# The compactness step of Lemma 3.4

Let `A` be an `RV`-pullback definable over `S` and `g` a function definable over `S` that is, on each
`RV`-polydisc `𝔮` of `A`, `L_TRV`-definable over `S ∪ KΔ(𝔮)`. Then there is a special bijection `T`
on `A` such that `g ∘ T⁻¹` is `rv`-contractible (`key_lemma`).

This is the compactness step of the proof of Lemma 3.4, where the proof works on a single
`RV`-polydisc `𝔭_0` and applies [Yin I, Corollary 5.6] over `KΔ(𝔭_0)` to obtain a local special
bijection, together with the assembly of the local special bijections into one special bijection.

* On each polydisc, `YinCor56` gives a local special bijection; it is the instance of a scheme
  (`exists_scheme`).
* For a scheme `σ`, `Gσ` runs `σ` on all polydiscs of `A` at once (`glueChain` with one block), and
  `VSet σ` is the set of points of `A` on whose polydisc `g ∘ Gσ⁻¹` is contractible. It is definable
  over `S`, and contains the polydisc the scheme came from.
* Compactness gives finitely many schemes whose sets `VSet` cover `A`; the glued chain runs each
  scheme on its part of `A` (`glueChain`), and is a special bijection on `A` (`valid_glueChain`).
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

variable {D : TKVFModel hT hexp M} {N : ℕ}

open Classical

/-! ### Blocks and the glued chain -/

/-- A block of the glued chain: a scheme, run on the polydiscs whose `lg`-data lie in `W`. -/
structure Block (S : Set M) (N : ℕ) where
  ℓ : ℕ
  σ : Scheme (L := L) S N ℓ
  W : Set (Fin N → M)

/-- The total length of a list of blocks. -/
@[expose] def Block.total {S : Set M} (bs : List (Block (L := L) S N)) : ℕ := (bs.map Block.ℓ).sum

@[simp] theorem Block.total_nil {S : Set M} : Block.total (L := L) (S := S) (N := N) [] = 0 := rfl

@[simp] theorem Block.total_cons {S : Set M} (b : Block (L := L) S N) (bs : List (Block S N)) :
    Block.total (b :: bs) = b.ℓ + Block.total bs := by
  simp [Block.total]

variable (D) in
/-- The raw components of the blocks, at slot offset `off`. -/
@[expose] noncomputable def glueRaws {S : Set M} (Lb : ℕ) :
    (off : ℕ) → (bs : List (Block (L := L) S N)) → off + Block.total bs ≤ Lb →
      List (RawComp M (N + (N + Lb)))
  | _, [], _ => []
  | off, b :: bs, h => rawGlobal D b.σ (embL b.ℓ Lb off (by simp at h; omega)) (recOf Lb) b.W ++
      glueRaws Lb (off + b.ℓ) bs (by simp at h; omega)

theorem embL_natAdd {ℓ Lb off : ℕ} (h : off + ℓ ≤ Lb) (k : Fin ℓ) :
    embL (N := N) ℓ Lb off h (Fin.natAdd N k) = slotC N Lb ⟨off + k, by omega⟩ := by
  simp [embL]

theorem mem_rawGlobal {S : Set M} {ℓ Ntot : ℕ} {σ : Scheme (L := L) S N ℓ}
    {emb : Fin (N + ℓ) → Fin Ntot} {rec : (Fin Ntot → M) → (Fin N → M)} {W : Set (Fin N → M)}
    {r : RawComp M Ntot} (hr : r ∈ rawGlobal D σ emb rec W) :
    ∃ k : Fin ℓ, r = ⟨emb (σ.coord k), emb (Fin.natAdd N k),
      {z | rec z ∈ W ∧ z ∘ emb ∈ σ.locSet D k (rec z)}, fun z => σ.focFun D k (rec z) (z ∘ emb)⟩ := by
  simp only [rawGlobal, List.mem_ofFn] at hr
  obtain ⟨k, rfl⟩ := hr
  exact ⟨k, rfl⟩

/-- The slots of the glued raw components lie in their block. -/
theorem glueRaws_slot {S : Set M} {Lb : ℕ} :
    ∀ (off : ℕ) (bs : List (Block (L := L) S N)) (h : off + Block.total bs ≤ Lb),
    ∀ r ∈ glueRaws D Lb off bs h, ∃ m : Fin Lb, off ≤ (m : ℕ) ∧ (m : ℕ) < off + Block.total bs ∧
      r.slot = slotC N Lb m
  | _, [], _ => fun r hr => absurd hr (List.not_mem_nil)
  | off, b :: bs, h => by
    intro r hr
    simp only [glueRaws, List.mem_append] at hr
    rcases hr with hr | hr
    · obtain ⟨k, rfl⟩ := mem_rawGlobal hr
      refine ⟨⟨off + k, by simp at h; omega⟩, by simp, by simp; omega, ?_⟩
      exact embL_natAdd (by simp at h; omega) k
    · obtain ⟨m, h1, h2, h3⟩ := glueRaws_slot (off + b.ℓ) bs _ r hr
      exact ⟨m, by omega, by simp; omega, h3⟩

theorem slotC_injective (Lb : ℕ) : Function.Injective (slotC N Lb) := by
  intro m m' h; have := congrArg Fin.val h; rw [slotC_val, slotC_val] at this; exact Fin.ext (by omega)

theorem glueRaws_nodup {S : Set M} {Lb : ℕ} :
    ∀ (off : ℕ) (bs : List (Block (L := L) S N)) (h : off + Block.total bs ≤ Lb),
    ((glueRaws D Lb off bs h).map RawComp.slot).Nodup
  | _, [], _ => List.nodup_nil
  | off, b :: bs, h => by
    simp only [glueRaws, List.map_append]
    refine List.Nodup.append ?_ (glueRaws_nodup _ bs _) ?_
    · simp only [rawGlobal, List.map_ofFn]
      refine List.nodup_ofFn.mpr fun k k' hkk => ?_
      simp only [Function.comp_apply, embL_natAdd] at hkk
      have := congrArg Fin.val (slotC_injective Lb hkk)
      simp at this
      exact Fin.ext this
    · intro s hs hs'
      simp only [rawGlobal, List.map_ofFn, List.mem_ofFn, Function.comp_apply] at hs
      obtain ⟨k, rfl⟩ := hs
      obtain ⟨r, hr, hrs⟩ := List.mem_map.mp hs'
      obtain ⟨m, h1, -, h3⟩ := glueRaws_slot (D := D) (off + b.ℓ) bs _ r hr
      rw [embL_natAdd] at hrs
      have := congrArg Fin.val (slotC_injective Lb (h3.symm.trans hrs))
      simp at this
      omega

theorem glueRaws_slot_ne {S : Set M} {Lb : ℕ} :
    ∀ (off : ℕ) (bs : List (Block (L := L) S N)) (h : off + Block.total bs ≤ Lb),
    ∀ r ∈ glueRaws D Lb off bs h, r.slot ≠ r.coord
  | _, [], _ => fun r hr => absurd hr (List.not_mem_nil)
  | off, b :: bs, h => by
    intro r hr
    simp only [glueRaws, List.mem_append] at hr
    rcases hr with hr | hr
    · obtain ⟨k, rfl⟩ := mem_rawGlobal hr
      exact fun h' => b.σ.coord_ne k ((embL_injective (by simp at h; omega) h'.symm))
    · exact glueRaws_slot_ne (off + b.ℓ) bs _ r hr

theorem glueRaws_spec {S : Set M} {Lb : ℕ} {P : RawComp M (N + (N + Lb)) → Prop} :
    ∀ (off : ℕ) (bs : List (Block (L := L) S N)) (h : off + Block.total bs ≤ Lb),
    (∀ b ∈ bs, ∀ off' (h' : off' + b.ℓ ≤ Lb),
      ∀ r ∈ rawGlobal D b.σ (embL b.ℓ Lb off' h') (recOf Lb) b.W, P r) →
    ∀ r ∈ glueRaws D Lb off bs h, P r
  | _, [], _ => fun _ r hr => absurd hr (List.not_mem_nil)
  | off, b :: bs, h => by
    intro hP r hr
    simp only [glueRaws, List.mem_append] at hr
    rcases hr with hr | hr
    · exact hP b (List.mem_cons_self ..) off _ r hr
    · exact glueRaws_spec (off + b.ℓ) bs _ (fun b' hb' => hP b' (List.mem_cons_of_mem _ hb')) r hr

/-! ### Validity of the glued chain -/

theorem TKFunV.image' {S : Set M} {α β : Type*} [Finite α] [Finite β] {F : (α → M) → (β → M)}
    (hF : D.TKFunV S F) {X : Set (α → M)} (hX : D.TKDef S X) : D.TKDef S (F '' X) := by
  let _ := D.toLTKStructure; exact DefFun.image hF hX

theorem tkDef_padTo {S : Set M} {A : Set (Fin N → M)} (hA : D.TKDef S A) (ℓ : ℕ) :
    D.TKDef S (padTo ℓ A) := by
  refine TKFunV.image' (tkFunV_of_coords fun q => ?_) hA
  refine Fin.addCases (fun i => ?_) (fun k => ?_) q
  · exact (tkFun1_var i).congr fun x => by simp [padPt]
  · exact (tkFun1_zero' (D := D)).congr fun x => by simp [padPt]

theorem tkDef_stPad_image {S : Set M} {A : Set (Fin N → M)} (hA : D.TKDef S A) (Lb : ℕ) :
    D.TKDef S (stPad D Lb '' A) := by
  refine TKFunV.image' (tkFunV_of_coords fun q => ?_) hA
  refine Fin.addCases (fun i => ?_) (fun j => ?_) q
  · exact (tkFun1_var i).congr fun x => by simp [stPad]
  · refine Fin.addCases (fun i => ?_) (fun m => ?_) j
    · exact (tkFun1_var i).lg.congr fun x => by simp [stPad, lgv]
    · exact (tkFun1_zero' (D := D)).congr fun x => by simp [stPad]

theorem storeRaws_slot_nodup (Lb : ℕ) :
    ((storeRaws (M := M) N Lb).map RawComp.slot).Nodup := by
  rw [storeRaws_eq, List.map_map]
  exact (List.nodup_finRange N).map (storeC_injective Lb)

theorem mem_storeRaws {Lb : ℕ} {r : RawComp M (N + (N + Lb))} (hr : r ∈ storeRaws N Lb) :
    ∃ i, r = storeRaw N Lb i := by
  rw [storeRaws_eq, List.mem_map] at hr
  obtain ⟨i, -, rfl⟩ := hr
  exact ⟨i, rfl⟩

theorem valid_storeChain {S : Set M} {A : Set (Fin N → M)} (hA : D.TKDef S A) (Lb : ℕ) :
    D.Valid S (padTo (N + Lb) A) (D.corrChain (padTo (N + Lb) A) (storeRaws N Lb)) := by
  refine valid_corrChain (Q := ∅) (storeRaws_slot_nodup Lb) (fun r hr => ?_) (fun r hr => ?_)
    (tkDef_padTo hA _) (fun _ _ q hq => hq.elim) (fun _ _ hq => hq) (fun r hr => ?_)
    (fun r hr Y _ z hz => ?_)
  · obtain ⟨i, rfl⟩ := mem_storeRaws hr
    exact (origC_ne_storeC Lb i i).symm
  · obtain ⟨i, rfl⟩ := mem_storeRaws hr
    rintro _ ⟨x, -, rfl⟩
    simp [storeRaw, storeC, padPt]
  · obtain ⟨i, rfl⟩ := mem_storeRaws hr
    exact ⟨tkDef_empty, tkFun1_zero'⟩
  · obtain ⟨i, rfl⟩ := mem_storeRaws hr
    exact absurd hz (Set.notMem_empty z)

theorem image_storeChain (A : Set (Fin N → M)) (Lb : ℕ) :
    D.chainFun (D.corrChain (padTo (N + Lb) A) (storeRaws N Lb)) '' padTo (N + Lb) A =
      stPad D Lb '' A := by
  rw [padTo, Set.image_image]
  exact Set.image_congr fun x _ => chainFun_storeRaws Lb _ x

variable (D) in
/-- The glued chain: the store round, followed by the blocks. -/
@[expose] noncomputable def glueChain {S : Set M} (A : Set (Fin N → M)) (Lb : ℕ)
    (bs : List (Block (L := L) S N)) (h : Block.total bs ≤ Lb) : List (SComp M (N + (N + Lb))) :=
  D.corrChain (padTo (N + Lb) A) (storeRaws N Lb) ++
    D.corrChain (stPad D Lb '' A) (glueRaws D Lb 0 bs (by omega))

/-- **The glued chain is a special bijection** on `A` (Definition 3.2, over `S`). -/
theorem valid_glueChain {S : Set M} (hS : TKClosed D S) {A : Set (Fin N → M)} (hA : D.TKDef S A)
    {Lb : ℕ} {bs : List (Block (L := L) S N)} (h : Block.total bs ≤ Lb)
    (hW : ∀ b ∈ bs, D.TKDef S b.W) : D.Valid S (padTo (N + Lb) A) (D.glueChain A Lb bs h) := by
  rw [glueChain, valid_append, image_storeChain]
  refine ⟨valid_storeChain hA Lb, ?_⟩
  have hrec : D.TKFunV S (recOf (N := N) Lb) := tkFunV_of_coords fun i => tkFun1_var _
  refine valid_corrChain (Q := Set.range (storeC N Lb)) (glueRaws_nodup _ bs _)
    (glueRaws_slot_ne _ bs _) ?_ (tkDef_stPad_image hA Lb) ?_ ?_ ?_ ?_
  · intro r hr
    obtain ⟨m, -, -, hm⟩ := glueRaws_slot (D := D) 0 bs _ r hr
    rintro _ ⟨x, -, rfl⟩
    rw [hm]
    simp [stPad, slotC]
  · rintro _ ⟨x, -, rfl⟩ q ⟨i, rfl⟩
    simp [stPad, storeC, lgv, lg_lg]
  · intro r hr ⟨i, hi⟩
    obtain ⟨m, -, -, hm⟩ := glueRaws_slot (D := D) 0 bs _ r hr
    exact storeC_ne_slotC Lb i m (hi.trans hm)
  · refine glueRaws_spec 0 bs _ fun b hb off h' r hr => ?_
    obtain ⟨k, rfl⟩ := mem_rawGlobal hr
    exact ⟨tkDef_rawGlobal_locus hS b.σ hrec (hW b hb) k, tkFun1_rawGlobal_focus hS b.σ hrec k⟩
  · refine glueRaws_spec 0 bs _ fun b hb off h' r hr => ?_
    obtain ⟨k, rfl⟩ := mem_rawGlobal hr
    intro Y hQY z _ hzH
    exact localFocus_rawGlobal hS b.σ (embL_ne_storeC h') k
      (fun y hy i => hQY y hy _ ⟨i, rfl⟩) hzH

end TKVFModel

end PseudoExp.Section2
