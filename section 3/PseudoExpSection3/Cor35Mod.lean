module

public import PseudoExpSection3.Cor35Restrict

/-!
# The special bijection on `A` induced by one on its `RV`-hull

The proof of Corollary 3.5 in the manuscript builds a special bijection `T` on an ambient set and
restricts it to `A`. A component of `T` may move a coordinate that is frozen in the trace of (the
image of) `A`, so the restriction need not satisfy Definition 3.2. The repair used here: run `T`
on `A`, but drop from each locus the polydiscs of the current image of `A` that are not contained
in the current image of the ambient set, or in which the targeted coordinate is frozen
(`modComp`, `modChain`).

* `modChain_spec`: the chain obtained is valid on `A`; a point of `A` that is never dropped ends
  where `T` sends it, and whether a point is dropped depends only on the polydisc of its image
  under `T`; a dropped point has fewer non-frozen coordinates (`nfSet`) than its polydisc in the
  ambient set.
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

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] {D : SignedValuedData M}
  {N : ℕ}

open Classical

/-! ### Fibers inside a larger set -/

theorem frozen_subset_of_fiber {A B : Set (Fin N → M)} {w : Fin N → M}
    (h : ∀ y ∈ A, D.lgv y = w → y ∈ B) : D.frozen B w ⊆ D.frozen A w :=
  fun _ hi y hy hl => hi y (h y hy hl) hl

theorem hullPolydisc_subset_of_fiber {A B : Set (Fin N → M)} {z : Fin N → M}
    (h : ∀ y ∈ A, D.lgv y = D.lgv z → y ∈ B) : D.hullPolydisc A z ⊆ D.hullPolydisc B z :=
  fun _ hy => ⟨hy.1, fun i hi => hy.2 i (frozen_subset_of_fiber h hi)⟩

theorem mem_rvHull_of_fiber {A B : Set (Fin N → M)} {z : Fin N → M} (hz : z ∈ D.rvHull A)
    (h : ∀ y ∈ A, D.lgv y = D.lgv z → y ∈ B) : z ∈ D.rvHull B := by
  obtain ⟨x, hx, hl, hfr⟩ := hz
  refine ⟨x, h x hx hl.symm, hl, fun i hi => hfr i ?_⟩
  exact frozen_subset_of_fiber (fun y hy hy' => h y hy (hy'.trans hl.symm)) hi

variable (D) in
/-- The non-frozen coordinates of `X` over the `lg`-data `w`. -/
@[expose] noncomputable def nfSet (X : Set (Fin N → M)) (w : Fin N → M) : Finset (Fin N) :=
  Finset.univ.filter fun i => i ∉ D.frozen X w

theorem nfSet_subset_of_frozen {A B : Set (Fin N → M)} {w w' : Fin N → M}
    (h : D.frozen B w' ⊆ D.frozen A w) : D.nfSet A w ⊆ D.nfSet B w' := by
  intro i hi
  simp only [nfSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact fun h' => hi (h h')

/-- A component does not unfreeze coordinates. -/
theorem GeoComp.frozen_image {X : Set (Fin N → M)} {c : SComp M N} (hc : D.GeoComp X c)
    {x : Fin N → M} (hx : x ∈ X) : D.frozen X (D.lgv x) ⊆ D.frozen (D.compFun c '' X)
      (D.lgv (D.compFun c x)) := by
  intro i hi
  rintro _ ⟨x', hx', rfl⟩ hl
  have hl' : D.lgv x' = D.lgv x := hc.lgv_eq_of_lgv_compFun_eq hx' hx hl
  show D.compFun c x' i = D.lg (D.compFun c x i)
  by_cases his : i = c.slot
  · subst his
    rw [compFun_slot, compFun_slot, lg_lg]
    exact congrFun hl' c.coord
  by_cases hic : i = c.coord
  · subst hic
    have hxl : x ∉ c.locus := fun h => hc.not_frozen x h (D.subset_rvHull X hx) hi
    have hx'l : x' ∉ c.locus := fun h =>
      hxl (hc.mem_locus_of_lgv_eq h (D.subset_rvHull X hx') (D.subset_rvHull X hx) hl'.symm)
    rw [compFun_coord_of_not_mem c hc.slot_ne hx'l, compFun_coord_of_not_mem c hc.slot_ne hxl]
    rw [hi x' hx' hl']
    rfl
  · rw [compFun_of_ne c _ hic his, compFun_of_ne c _ hic his, hi x' hx' hl']
    rfl

theorem GeoComp.nfSet_image {X : Set (Fin N → M)} {c : SComp M N} (hc : D.GeoComp X c)
    {x : Fin N → M} (hx : x ∈ X) :
    D.nfSet (D.compFun c '' X) (D.lgv (D.compFun c x)) ⊆ D.nfSet X (D.lgv x) :=
  nfSet_subset_of_frozen (hc.frozen_image hx)

/-- A moved point is never equal to a point whose slot only was filled. -/
theorem GeoComp.compFun_ne_inert {B : Set (Fin N → M)} {c : SComp M N} (hc : D.GeoComp B c)
    {z'' : Fin N → M} (hz'' : z'' ∈ B) (hloc : z'' ∈ c.locus) (z : Fin N → M) :
    D.compFun c z'' ≠ Function.update z c.slot (D.lg (z c.coord)) := by
  intro he
  have h1 := congrFun he c.slot
  have h2 := congrFun he c.coord
  rw [compFun_slot, Function.update_self] at h1
  rw [compFun_coord_of_mem c hc.slot_ne hloc, Function.update_of_ne hc.slot_ne.symm] at h2
  have h0 := hc.coord_ne_zero hloc (D.subset_rvHull B hz'')
  have hlt := abs_vv_sub_focus_lt (D := D) h0 (hc.focus_mem z'' hloc (D.subset_rvHull B hz''))
  apply lg_ne_of_abs_vv_lt (D := D) hlt
  rw [h2, ← h1]

/-! ### The modified component and chain -/

variable (D) in
/-- The component `c` with its locus cut down to the polydiscs of `A` that lie in `B` and in which
the targeted coordinate is not frozen. -/
@[expose] def modComp (A B : Set (Fin N → M)) (c : SComp M N) : SComp M N :=
  { c with locus := c.locus ∩ {z | (∀ y ∈ A, D.lgv y = D.lgv z → y ∈ B) ∧
      c.coord ∉ D.frozen A (D.lgv z)} }

variable (D) in
/-- The chain `cs`, valid on `B`, run on `A` with the loci cut down stage by stage. -/
@[expose] noncomputable def modChain :
    Set (Fin N → M) → Set (Fin N → M) → List (SComp M N) → List (SComp M N)
  | _, _, [] => []
  | A, B, c :: cs => D.modComp A B c :: modChain (D.compFun (D.modComp A B c) '' A)
      (D.compFun c '' B) cs

theorem modChain_length (A B : Set (Fin N → M)) (cs : List (SComp M N)) :
    (D.modChain A B cs).length = cs.length := by
  induction cs generalizing A B with
  | nil => rfl
  | cons c cs ih => simp [modChain, ih]

theorem modChain_getElem_slot (A B : Set (Fin N → M)) (cs : List (SComp M N)) (k : ℕ)
    (hk : k < (D.modChain A B cs).length) :
    (D.modChain A B cs)[k].slot = (cs[k]'(by simpa [modChain_length] using hk)).slot := by
  induction cs generalizing A B k with
  | nil => simp [modChain] at hk
  | cons c cs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih _ _ k _

theorem compFun_modComp_of_not_mem {A B : Set (Fin N → M)} {c : SComp M N} {z : Fin N → M}
    (hz : z ∉ (D.modComp A B c).locus) :
    D.compFun (D.modComp A B c) z = Function.update z c.slot (D.lg (z c.coord)) := by
  simp only [compFun, hz, ↓reduceIte, Function.update_eq_self]
  rfl

theorem compFun_modComp_eq {A B : Set (Fin N → M)} {c : SComp M N} {z : Fin N → M}
    (h : z ∈ (D.modComp A B c).locus ↔ z ∈ c.locus) :
    D.compFun (D.modComp A B c) z = D.compFun c z := by
  have h' : (z ∈ c.locus ∩ {z | (∀ y ∈ A, D.lgv y = D.lgv z → y ∈ B) ∧
      c.coord ∉ D.frozen A (D.lgv z)}) = (z ∈ c.locus) := propext h
  simp only [compFun, modComp, h']

end SignedValuedData

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M}

open Classical

variable {S : Set M} {N : ℕ}

theorem appendForm_modChain {K ℓ : ℕ} (A B : Set (Fin (K + ℓ) → M))
    {cs : List (SComp M (K + ℓ))} (h : AppendForm cs) : AppendForm (D.modChain A B cs) := by
  obtain ⟨hlen, hslot⟩ := h
  refine ⟨by rw [modChain_length]; exact hlen, fun k hk => ?_⟩
  rw [modChain_getElem_slot]
  exact hslot k _

/-- The modified component is valid on `A`. -/
theorem isComp_modComp {A B : Set (Fin N → M)} {c : SComp M N} (hc : D.IsComp S B c)
    (hAdef : D.TKDef S A) (hBdef : D.TKDef S B) (hslot : ∀ z ∈ A, z c.slot = 0) :
    D.IsComp S A (D.modComp A B c) := by
  have hgood : ∀ z ∈ (D.modComp A B c).locus, ∀ y ∈ A, D.lgv y = D.lgv z → y ∈ B :=
    fun z hz => hz.2.1
  have hzB : ∀ z ∈ (D.modComp A B c).locus, z ∈ D.rvHull A → z ∈ D.rvHull B :=
    fun z hz hzA => mem_rvHull_of_fiber hzA (hgood z hz)
  have hgeo : D.GeoComp A (D.modComp A B c) := by
    refine ⟨hc.slot_ne, hslot, fun z hz hzA y hy => ?_, fun z hz _ => hz.2.2, hc.focus_dep,
      fun z hz hzA => hc.focus_mem z hz.1 (hzB z hz hzA)⟩
    have hyl : D.lgv y = D.lgv z := hy.1
    refine ⟨hc.locus_sat z hz.1 (hzB z hz hzA) (hullPolydisc_subset_of_fiber (hgood z hz) hy),
      fun y' hy' hl => hgood z hz y' hy' (hl.trans hyl), ?_⟩
    rw [hyl]
    exact hz.2.2
  refine ⟨hgeo, ?_, hc.def_focus, fun z hz hzA => ?_⟩
  · -- the cut-down locus is definable
    have hid : D.TKFunV S fun z : Fin N → M => z := tkFunV_comp_map id
    have h1 : D.TKDef S {z : Fin N → M | ∀ y : Fin N → M, y ∈ A → D.lgv y = D.lgv z → y ∈ B} := by
      refine tkDef_forall (R := fun (z y : Fin N → M) => y ∈ A → D.lgv y = D.lgv z → y ∈ B) ?_
      have hA' : D.TKDef S {v : Fin N ⊕ Fin N → M | v ∘ Sum.inr ∈ A} := hAdef.preimage_comp Sum.inr
      have hB' : D.TKDef S {v : Fin N ⊕ Fin N → M | v ∘ Sum.inr ∈ B} := hBdef.preimage_comp Sum.inr
      have hl : D.TKDef S {v : Fin N ⊕ Fin N → M | D.lgv (v ∘ Sum.inr) = D.lgv (v ∘ Sum.inl)} :=
        tkDef_lgv_eq (tkFunV_comp_map Sum.inr) (tkFunV_comp_map Sum.inl)
      exact (hA'.imp (hl.imp hB')).congr rfl
    have h2 : D.TKDef S {z : Fin N → M | c.coord ∉ D.frozen A (D.lgv z)} :=
      (tkDef_mem_frozen hAdef c.coord hid.lgv).compl
    exact (hc.def_locus.inter (h1.inter h2)).congr rfl
  · obtain ⟨μ, h1, h2, h3, h4⟩ := hc.local_def z hz.1 (hzB z hz hzA)
    have hsub := hullPolydisc_subset_of_fiber (hgood z hz)
    refine ⟨μ, fun y hy => h1 y ⟨hsub hy.1, hgood z hz y hy.2 hy.1.1⟩,
      fun y hy => h2 y (hsub hy), fun y hy y' hy' => h3 y (hsub hy) y' (hsub hy'), ?_⟩
    have hP : ∀ i, D.lgv z i ∈ S ∪ D.KΔof S (D.lgv z) :=
      fun i => Or.inr (mem_KΔof (D.lgv_mem_KΔ z) i)
    refine (h4.inter (cDefOn_hullPolydisc (A := A) hP (Fin.castSucc : Fin N → Fin (N + 1)))).congr ?_
    ext v
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨_, hv⟩, hvA⟩ => ⟨hvA, hv⟩, fun ⟨hvA, hv⟩ => ⟨⟨hsub hvA, hv⟩, hvA⟩⟩

/-- **The modified chain.** Let `cs` be valid on `B`, and `A` a set whose fibers lie in `B` or
outside it. Running `cs` on `A` with the loci cut down gives a chain valid on `A`. Points that are
never dropped end where `cs` sends them; being dropped depends only on the polydisc of the image
under `cs`; dropped points have at most `n` non-frozen coordinates if the polydiscs of `B` have at
most `n + 1`. -/
theorem modChain_spec {n : ℕ} : ∀ {A B : Set (Fin N → M)} {cs : List (SComp M N)},
    D.Valid S B cs → D.TKDef S A → D.TKDef S B → D.Saturated (A ∩ B) A →
    (∀ z ∈ A ∪ B, ∀ c ∈ cs, z c.slot = 0) → cs.Pairwise (fun c c' => c.slot ≠ c'.slot) →
    (∀ y ∈ B, (D.nfSet B (D.lgv y)).card ≤ n + 1) →
    (∀ z ∈ A, z ∉ B → (D.nfSet A (D.lgv z)).card ≤ n) →
    D.Valid S A (D.modChain A B cs) ∧
    D.Saturated (D.chainFun (D.modChain A B cs) '' A ∩ D.chainFun cs '' B)
      (D.chainFun (D.modChain A B cs) '' A) ∧
    (∀ z ∈ D.chainFun (D.modChain A B cs) '' A, z ∉ D.chainFun cs '' B →
      (D.nfSet (D.chainFun (D.modChain A B cs) '' A) (D.lgv z)).card ≤ n) ∧
    (∀ z ∈ A, D.chainFun (D.modChain A B cs) z ∈ D.chainFun cs '' B →
      z ∈ B ∧ D.chainFun (D.modChain A B cs) z = D.chainFun cs z) ∧
    (∀ x ∈ A ∩ B, ∀ x' ∈ A ∩ B, D.lgv (D.chainFun cs x) = D.lgv (D.chainFun cs x') →
      D.chainFun (D.modChain A B cs) x = D.chainFun cs x →
      D.chainFun (D.modChain A B cs) x' = D.chainFun cs x') := by
  intro A B cs
  induction cs generalizing A B with
  | nil =>
    intro _ _ _ hsat _ _ _ hnfA
    refine ⟨trivial, ?_, ?_, fun z _ hzB => ⟨by simpa [modChain] using hzB, rfl⟩,
      fun _ _ _ _ _ _ => rfl⟩
    · simpa [modChain] using hsat
    · intro z hz hzB
      simp only [modChain, image_chainFun_nil] at hz hzB ⊢
      exact hnfA z hz hzB
  | cons c cs ih =>
    intro hB hAdef hBdef hsat hslot hdist hnfB hnfA
    obtain ⟨hc, hcs⟩ := hB
    have hgeoB := hc.toGeoComp
    set c' := D.modComp A B c with hc'def
    have hslotA : ∀ z ∈ A, z c.slot = 0 := fun z hz => hslot z (Or.inl hz) c (List.mem_cons_self ..)
    have hcomp := isComp_modComp hc hAdef hBdef hslotA
    have hgeoA := hcomp.toGeoComp
    -- the status of a point of `A` at this step
    let good : (Fin N → M) → Prop := fun z =>
      (∀ y ∈ A, D.lgv y = D.lgv z → y ∈ B) ∧ c.coord ∉ D.frozen A (D.lgv z)
    have hmem' : ∀ z, z ∈ c'.locus ↔ z ∈ c.locus ∧ good z := fun z => Iff.rfl
    -- points that move under `c` but not under `c'`, or lie outside `B`, leave the image of `B`
    have hleave : ∀ z ∈ A, (z ∉ B ∨ (z ∈ c.locus ∧ ¬ good z)) → D.compFun c' z ∉ D.compFun c '' B := by
      intro z hzA hcase hzB'
      have hzl : z ∉ c'.locus := by
        rintro ⟨hl, hg⟩
        rcases hcase with h | ⟨_, hng⟩
        · exact h (hg.1 z hzA rfl)
        · exact hng hg
      rw [compFun_modComp_of_not_mem hzl] at hzB'
      obtain ⟨z'', hz'', he⟩ := hzB'
      by_cases hl'' : z'' ∈ c.locus
      · exact hgeoB.compFun_ne_inert hz'' hl'' z he
      · have hci : D.compFun c z'' = Function.update z'' c.slot (D.lg (z'' c.coord)) := by
          simp only [compFun, hl'', ↓reduceIte, Function.update_eq_self]
        rw [hci] at he
        have hzz : z'' = z := by
          funext i
          by_cases his : i = c.slot
          · rw [his, hgeoB.slot_zero z'' hz'', hslotA z hzA]
          · have := congrFun he i
            simpa [Function.update_of_ne his] using this
        rcases hcase with h | ⟨hl, _⟩
        · exact h (hzz ▸ hz'')
        · exact hl'' (hzz ▸ hl)
    -- points of `A ∩ B` that are not dropped move as under `c`
    have hstay : ∀ z ∈ A, z ∈ B → (z ∈ c.locus → good z) → D.compFun c' z = D.compFun c z := by
      intro z _ _ hg
      exact compFun_modComp_eq ⟨fun h => h.1, fun h => ⟨h, hg h⟩⟩
    -- whether a point of `A ∩ B` is dropped depends only on its `lg`-data
    have hgood_lgv : ∀ z z', D.lgv z = D.lgv z' → (good z ↔ good z') := by
      intro z z' hl
      simp only [good, hl]
    have hloc_lgv : ∀ z ∈ A, ∀ z' ∈ A, z ∈ B → z' ∈ B → D.lgv z = D.lgv z' →
        (z ∈ c.locus ↔ z' ∈ c.locus) := fun z hz z' hz' hzB hz'B hl =>
      ⟨fun h => hgeoB.mem_locus_of_lgv_eq h (D.subset_rvHull B hzB) (D.subset_rvHull B hz'B) hl.symm,
        fun h => hgeoB.mem_locus_of_lgv_eq h (D.subset_rvHull B hz'B) (D.subset_rvHull B hzB) hl⟩
    -- the next stage
    set A' := D.compFun c' '' A with hA'def
    set B' := D.compFun c '' B with hB'def
    have hA'def' : D.TKDef S A' := TKFunV.image' (tkFunV_compFun hcomp.def_locus hcomp.tkFun1_focus) hAdef
    have hB'def' : D.TKDef S B' := TKFunV.image' (tkFunV_compFun hc.def_locus hc.tkFun1_focus) hBdef
    have hcoord_ne : ∀ c₂ ∈ cs, c₂.slot = c.coord → ∀ z ∈ B, z ∉ c.locus := by
      intro c₂ hc₂ he z hzB hzl
      apply hgeoB.not_frozen z hzl (D.subset_rvHull B hzB)
      intro y hy _
      rw [← he, hslot y (Or.inr hy) c₂ (List.mem_cons_of_mem _ hc₂)]
      show (0 : M) = D.lg (z c₂.slot)
      rw [hslot z (Or.inr hzB) c₂ (List.mem_cons_of_mem _ hc₂), D.lg_zero]
    have hsat' : D.Saturated (A' ∩ B') A' := by
      refine ⟨Set.inter_subset_left, ?_⟩
      rintro _ ⟨⟨z, hz, rfl⟩, hzB'⟩ _ ⟨z', hz', rfl⟩ hl
      have hl' : D.lgv z' = D.lgv z := hgeoA.lgv_eq_of_lgv_compFun_eq hz' hz hl
      have hzB : z ∈ B := by
        by_contra h; exact hleave z hz (Or.inl h) hzB'
      have hzg : z ∈ c.locus → good z := by
        intro hl₀; by_contra h; exact hleave z hz (Or.inr ⟨hl₀, h⟩) hzB'
      have hz'B : z' ∈ B := (hsat.2 z ⟨hz, hzB⟩ z' hz' hl').2
      refine ⟨⟨z', hz', rfl⟩, ?_⟩
      rw [hstay z' hz' hz'B (fun h => (hgood_lgv z z' hl'.symm).mp
        (hzg ((hloc_lgv z hz z' hz' hzB hz'B hl'.symm).mpr h)))]
      exact ⟨z', hz'B, rfl⟩
    have hslot' : ∀ z ∈ A' ∪ B', ∀ c₂ ∈ cs, z c₂.slot = 0 := by
      have hne : ∀ c₂ ∈ cs, c₂.slot ≠ c.slot := fun c₂ hc₂ =>
        ((List.pairwise_cons.mp hdist).1 c₂ hc₂).symm
      rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) c₂ hc₂
      · by_cases hzl : z ∈ c'.locus
        · have hzB : z ∈ B := hzl.2.1 z hz rfl
          rw [hstay z hz hzB (fun _ => hzl.2)]
          by_cases hco : c₂.slot = c.coord
          · exact absurd hzl.1 (hcoord_ne c₂ hc₂ hco z hzB)
          · rw [compFun_of_ne c _ hco (hne c₂ hc₂)]
            exact hslot z (Or.inr hzB) c₂ (List.mem_cons_of_mem _ hc₂)
        · rw [compFun_modComp_of_not_mem hzl, Function.update_of_ne (hne c₂ hc₂)]
          exact hslot z (Or.inl hz) c₂ (List.mem_cons_of_mem _ hc₂)
      · by_cases hco : c₂.slot = c.coord
        · rw [hco, compFun_coord_of_not_mem c hc.slot_ne (hcoord_ne c₂ hc₂ hco z hz), ← hco]
          exact hslot z (Or.inr hz) c₂ (List.mem_cons_of_mem _ hc₂)
        · rw [compFun_of_ne c _ hco (hne c₂ hc₂)]
          exact hslot z (Or.inr hz) c₂ (List.mem_cons_of_mem _ hc₂)
    have hnfB' : ∀ y ∈ B', (D.nfSet B' (D.lgv y)).card ≤ n + 1 := by
      rintro _ ⟨x, hx, rfl⟩
      exact (Finset.card_le_card (hgeoB.nfSet_image hx)).trans (hnfB x hx)
    have hnfA' : ∀ z ∈ A', z ∉ B' → (D.nfSet A' (D.lgv z)).card ≤ n := by
      rintro _ ⟨z, hz, rfl⟩ hzB'
      have hmono : (D.nfSet A' (D.lgv (D.compFun c' z))).card ≤ (D.nfSet A (D.lgv z)).card :=
        Finset.card_le_card (hgeoA.nfSet_image hz)
      by_cases hzB : z ∈ B
      · -- dropped now: the targeted coordinate is frozen in `A` but not in `B`
        have hdrop : z ∈ c.locus ∧ ¬ good z := by
          by_contra h
          push Not at h
          exact hzB' ⟨z, hzB, (hstay z hz hzB h).symm⟩
        have hfib : ∀ y ∈ A, D.lgv y = D.lgv z → y ∈ B := fun y hy hl =>
          (hsat.2 z ⟨hz, hzB⟩ y hy hl).2
        have hfr : c.coord ∈ D.frozen A (D.lgv z) := by
          by_contra h; exact hdrop.2 ⟨hfib, h⟩
        have hnf : c.coord ∉ D.frozen B (D.lgv z) :=
          hgeoB.not_frozen z hdrop.1 (D.subset_rvHull B hzB)
        have hsub : D.nfSet A (D.lgv z) ⊆ (D.nfSet B (D.lgv z)).erase c.coord := by
          intro i hi
          simp only [nfSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
            true_and] at hi ⊢
          exact ⟨fun h => hi (h ▸ hfr), fun h => hi (frozen_subset_of_fiber hfib h)⟩
        have hmem : c.coord ∈ D.nfSet B (D.lgv z) := by
          simp only [nfSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hnf
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hmem] at this
        have hB1 := hnfB z hzB
        omega
      · exact hmono.trans (hnfA z hz hzB)
    obtain ⟨hv, hsatf, hnff, hF, hP⟩ :=
      ih hcs hA'def' hB'def' hsat' hslot' (List.pairwise_cons.mp hdist).2 hnfB' hnfA'
    have e1 : D.chainFun (D.modChain A B (c :: cs)) '' A =
        D.chainFun (D.modChain A' B' cs) '' A' := image_chainFun_cons c' _ A
    have e2 : D.chainFun (c :: cs) '' B = D.chainFun cs '' B' := image_chainFun_cons c cs B
    refine ⟨⟨hcomp, hv⟩, ?_, ?_, fun z hz hzf => ?_, fun x hx x' hx' hl hmod => ?_⟩
    · rw [e1, e2]; exact hsatf
    · rw [e1, e2]; exact hnff
    · -- a point that is never dropped
      rw [e2] at hzf
      obtain ⟨hzB', hzeq⟩ := hF (D.compFun c' z) ⟨z, hz, rfl⟩ hzf
      have hzB : z ∈ B := by by_contra h; exact hleave z hz (Or.inl h) hzB'
      have hzg : z ∈ c.locus → good z := by
        intro hl₀; by_contra h; exact hleave z hz (Or.inr ⟨hl₀, h⟩) hzB'
      refine ⟨hzB, ?_⟩
      show D.chainFun (D.modChain A' B' cs) (D.compFun c' z) = D.chainFun cs (D.compFun c z)
      rw [hzeq, hstay z hz hzB hzg]
    · -- being dropped depends only on the polydisc of the image
      have hlB : D.lgv (D.compFun c x) = D.lgv (D.compFun c x') :=
        hcs.geoValid.lgv_eq_of_lgv_eq ⟨x, hx.2, rfl⟩ ⟨x', hx'.2, rfl⟩ hl
      have hl0 : D.lgv x = D.lgv x' := hgeoB.lgv_eq_of_lgv_compFun_eq hx.2 hx'.2 hlB
      have hxg : x ∈ c.locus → good x := by
        intro hl₀
        by_contra h
        have hx1 := hleave x hx.1 (Or.inr ⟨hl₀, h⟩)
        apply hx1
        have hmod' : D.chainFun (D.modChain A' B' cs) (D.compFun c' x) =
            D.chainFun cs (D.compFun c x) := hmod
        exact (hF _ ⟨x, hx.1, rfl⟩ (hmod' ▸ ⟨_, ⟨x, hx.2, rfl⟩, rfl⟩)).1
      have hx'g : x' ∈ c.locus → good x' := fun h =>
        (hgood_lgv x x' hl0).mp (hxg ((hloc_lgv x hx.1 x' hx'.1 hx.2 hx'.2 hl0).mpr h))
      have hcx : D.compFun c' x = D.compFun c x := hstay x hx.1 hx.2 hxg
      have hcx' : D.compFun c' x' = D.compFun c x' := hstay x' hx'.1 hx'.2 hx'g
      show D.chainFun (D.modChain A' B' cs) (D.compFun c' x') = D.chainFun cs (D.compFun c x')
      rw [hcx']
      refine hP (D.compFun c x) ⟨⟨x, hx.1, hcx⟩, ⟨x, hx.2, rfl⟩⟩ (D.compFun c x')
        ⟨⟨x', hx'.1, hcx'⟩, ⟨x', hx'.2, rfl⟩⟩ hl ?_
      have hmod' : D.chainFun (D.modChain A' B' cs) (D.compFun c' x) =
          D.chainFun cs (D.compFun c x) := hmod
      rwa [hcx] at hmod'

end TKVFModel

end PseudoExp.Section2
