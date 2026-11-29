module

public import PseudoExpSection3.KeyLemma2

/-!
# The compactness step of Lemma 3.4: the sets `VSet` and the induction over the blocks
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

/-! ### The scheme run alone -/

variable (D) in
/-- A scheme run on all polydiscs of `A`. -/
@[expose] noncomputable def Gσ {S : Set M} (A : Set (Fin N → M)) {ℓ : ℕ}
    (σ : Scheme (L := L) S N ℓ) : List (SComp M (N + (N + ℓ))) :=
  D.glueChain A ℓ [⟨ℓ, σ, Set.univ⟩] (by simp)

/-- The raw components of a scheme run alone. -/
@[expose] noncomputable def rawsAlone {S : Set M} {ℓ : ℕ} (σ : Scheme (L := L) S N ℓ) :
    List (RawComp M (N + (N + ℓ))) :=
  rawGlobal D σ (embL ℓ ℓ 0 (by omega)) (recOf ℓ) Set.univ

theorem glueRaws_single {S : Set M} {ℓ : ℕ} (σ : Scheme (L := L) S N ℓ) (h) :
    glueRaws D ℓ 0 [⟨ℓ, σ, Set.univ⟩] h = rawsAlone (D := D) σ := by
  simp [glueRaws, rawsAlone]

theorem rawsAlone_nodup {S : Set M} {ℓ : ℕ} (σ : Scheme (L := L) S N ℓ) :
    ((rawsAlone (D := D) σ).map RawComp.slot).Nodup := by
  have := glueRaws_nodup (D := D) (Lb := ℓ) 0 [⟨ℓ, σ, Set.univ⟩] (by simp)
  rwa [glueRaws_single] at this

theorem rawsAlone_slot_ne {S : Set M} {ℓ : ℕ} (σ : Scheme (L := L) S N ℓ) :
    ∀ r ∈ rawsAlone (D := D) σ, r.slot ≠ r.coord := by
  have := glueRaws_slot_ne (D := D) (Lb := ℓ) 0 [⟨ℓ, σ, Set.univ⟩] (by simp)
  rwa [glueRaws_single] at this

theorem rawsAlone_slot_zero {S : Set M} {ℓ : ℕ} (σ : Scheme (L := L) S N ℓ)
    (Q : Set (Fin N → M)) : ∀ r ∈ rawsAlone (D := D) σ, ∀ w ∈ stPad D ℓ '' Q, w r.slot = 0 := by
  intro r hr
  obtain ⟨m, -, -, hm⟩ := glueRaws_slot (D := D) (Lb := ℓ) 0 [⟨ℓ, σ, Set.univ⟩] (by simp) r
    (by rwa [glueRaws_single])
  rintro _ ⟨z, -, rfl⟩
  rw [hm]
  simp [stPad, slotC]

theorem chainFun_Gσ {S : Set M} {A : Set (Fin N → M)} {ℓ : ℕ} (σ : Scheme (L := L) S N ℓ)
    (z : Fin N → M) :
    D.chainFun (D.Gσ A σ) (padPt (N + ℓ) z) =
      D.chainFun (D.corrChain (stPad D ℓ '' A) (rawsAlone (D := D) σ)) (stPad D ℓ z) := by
  simp only [Gσ, glueChain, chainFun_append, chainFun_storeRaws, glueRaws_single]

/-- The padded polydisc is a union of fibers of the padded `RV`-pullback. -/
theorem fiberSat_stPad {A : Set (Fin N → M)} (hA : D.IsRVPullback A) {y : Fin N → M} (hy : y ∈ A)
    {Lb : ℕ} (c : Fin Lb → M) :
    D.FiberSat (D.stPadC c '' A) (D.stPadC c '' D.hullPolydisc A y) := by
  refine ⟨Set.image_mono (hA.hullPolydisc_subset hy), ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨q, hq, rfl⟩ hl
  have hla : D.lgv a = D.lgv q := funext fun i => by
    have := congrFun hl (origC N Lb i)
    simpa [lgv] using this
  refine ⟨a, ?_, rfl⟩
  have hfib := hA.lgFiber_eq hy
  have : a ∈ D.lgFiber A (D.lgv y) := ⟨ha, hla.trans hq.1⟩
  rwa [hfib] at this

theorem chainFun_Gσ_local {S : Set M} {A : Set (Fin N → M)} (hA : D.IsRVPullback A) {y : Fin N → M}
    (hy : y ∈ A) {ℓ : ℕ} (σ : Scheme (L := L) S N ℓ) {z : Fin N → M}
    (hz : z ∈ D.hullPolydisc A y) :
    D.chainFun (D.Gσ A σ) (padPt (N + ℓ) z) =
      D.chainFun (D.corrChain (stPad D ℓ '' D.hullPolydisc A y) (rawsAlone (D := D) σ))
        (stPad D ℓ z) := by
  rw [chainFun_Gσ]
  have hfs : D.FiberSat (stPad D ℓ '' A) (stPad D ℓ '' D.hullPolydisc A y) :=
    fiberSat_stPad (D := D) hA hy (0 : Fin ℓ → M)
  exact hfs.chainFun_corrChain (rawsAlone_nodup σ) (rawsAlone_slot_ne σ)
    (rawsAlone_slot_zero σ A) _ ⟨z, hz, rfl⟩

/-! ### The set where a scheme succeeds -/

variable (D) in
/-- The points of `A` on whose polydisc `g ∘ Gσ⁻¹` is `rv`-contractible. -/
@[expose] def VSet {S : Set M} (A : Set (Fin N → M)) (g : (Fin N → M) → M) {ℓ : ℕ}
    (σ : Scheme (L := L) S N ℓ) : Set (Fin N → M) :=
  {y | y ∈ A ∧ ∀ z ∈ D.hullPolydisc A y, ∀ z' ∈ D.hullPolydisc A y,
    D.lgv (D.chainFun (D.Gσ A σ) (padPt (N + ℓ) z)) =
      D.lgv (D.chainFun (D.Gσ A σ) (padPt (N + ℓ) z')) → D.lg (g z) = D.lg (g z')}

theorem VSet_congr {S : Set M} {A : Set (Fin N → M)} {g : (Fin N → M) → M} {ℓ : ℕ}
    {σ : Scheme (L := L) S N ℓ} {y y' : Fin N → M} (hy : y ∈ D.VSet A g σ) (hy' : y' ∈ A)
    (hl : D.lgv y' = D.lgv y) : y' ∈ D.VSet A g σ := by
  refine ⟨hy', fun z hz z' hz' => hy.2 z ?_ z' ?_⟩ <;>
    rwa [hullPolydisc_congr A hl.symm]

theorem tkFunV_padPt {S : Set M} (ℓ : ℕ) : D.TKFunV S (padPt (M := M) (N := N) ℓ) := by
  refine tkFunV_of_coords fun q => ?_
  refine Fin.addCases (fun i => ?_) (fun k => ?_) q
  · exact (tkFun1_var i).congr fun x => by simp [padPt]
  · exact (tkFun1_zero' (D := D)).congr fun x => by simp [padPt]

theorem tkDef_VSet {S : Set M} (hS : TKClosed D S) {A : Set (Fin N → M)} (hA : D.TKDef S A)
    {g : (Fin N → M) → M} (hg : D.TKFun1 S g) {ℓ : ℕ} (σ : Scheme (L := L) S N ℓ) :
    D.TKDef S (D.VSet A g σ) := by
  have hG : D.TKFunV S (D.chainFun (D.Gσ A σ)) :=
    (valid_glueChain hS hA (by simp) (fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact tkDef_univ)).tkFunV_chainFun
  have hGp : D.TKFunV S fun z : Fin N → M => D.chainFun (D.Gσ A σ) (padPt (N + ℓ) z) :=
    (tkFunV_padPt (D := D) _).comp hG
  -- blocks: `y`, then `(z, z')`
  have hy : D.TKFunV S fun v : Fin N ⊕ (Fin N ⊕ Fin N) → M => v ∘ Sum.inl :=
    tkFunV_comp_map Sum.inl
  have hz : D.TKFunV S fun v : Fin N ⊕ (Fin N ⊕ Fin N) → M => v ∘ Sum.inr ∘ Sum.inl :=
    tkFunV_comp_map (Sum.inr ∘ Sum.inl)
  have hz' : D.TKFunV S fun v : Fin N ⊕ (Fin N ⊕ Fin N) → M => v ∘ Sum.inr ∘ Sum.inr :=
    tkFunV_comp_map (Sum.inr ∘ Sum.inr)
  have h1 := tkDef_mem_hullPolydisc hA hy hz
  have h2 := tkDef_mem_hullPolydisc hA hy hz'
  have h3 := tkDef_lgv_eq (hz.comp hGp) (hz'.comp hGp)
  have h4' : D.TKDef S {v : Fin N ⊕ (Fin N ⊕ Fin N) → M |
      D.lg (g (v ∘ Sum.inr ∘ Sum.inl)) = D.lg (g (v ∘ Sum.inr ∘ Sum.inr))} :=
    tkDef_eq (hg.comp_vecV hz).lg (hg.comp_vecV hz').lg
  have hall := tkDef_forall (R := fun (y : Fin N → M) (w : Fin N ⊕ Fin N → M) =>
    w ∘ Sum.inl ∈ D.hullPolydisc A y → w ∘ Sum.inr ∈ D.hullPolydisc A y →
      D.lgv (D.chainFun (D.Gσ A σ) (padPt (N + ℓ) (w ∘ Sum.inl))) =
        D.lgv (D.chainFun (D.Gσ A σ) (padPt (N + ℓ) (w ∘ Sum.inr))) →
      D.lg (g (w ∘ Sum.inl)) = D.lg (g (w ∘ Sum.inr))) (h1.imp (h2.imp (h3.imp h4')))
  refine (hA.inter hall).congr ?_
  ext y
  simp only [VSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨fun h z hz z' hz' hl => ?_, fun h w h1 h2 h3 => ?_⟩
  · exact h (Sum.elim z z') hz hz' hl
  · exact h _ h1 _ h2 h3

/-! ### Induction over the blocks -/

theorem chainFun_corrChain_zero {N' : ℕ} {X : Set (Fin N' → M)} {q : Fin N'}
    (hq : ∀ z ∈ X, z q = 0) :
    ∀ (rs : List (RawComp M N')), (∀ r ∈ rs, r.slot ≠ q) →
      ∀ z ∈ D.chainFun (D.corrChain X rs) '' X, z q = 0
  | [], _ => by rintro _ ⟨z, hz, rfl⟩; exact hq z hz
  | r :: rs, hrs => by
    have h1 := compFun_corrComp_zero (D := D.toSignedValuedData) (i := r.coord) (L := r.locus)
      (F := r.focus) hq (hrs r (List.mem_cons_self ..)).symm
    have := chainFun_corrChain_zero (X := D.compFun (D.corrComp X r.coord r.slot r.locus r.focus) '' X)
      h1 rs (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr'))
    rintro _ ⟨z, hz, rfl⟩
    exact this _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩

theorem FiberSat.image_chainFun' {N' : ℕ} {X X' : Set (Fin N' → M)} (h : D.FiberSat X X')
    {cs : List (SComp M N')} (hcs : D.GeoValid X cs) :
    D.FiberSat (D.chainFun cs '' X) (D.chainFun cs '' X') := by
  induction cs generalizing X X' with
  | nil => simpa [image_chainFun_nil] using h
  | cons c cs ih =>
    rw [image_chainFun_cons, image_chainFun_cons]
    exact ih (h.image_compFun hcs.1) hcs.2

/-- `y` is handled by the first block whose domain contains `lgv y`, and that block's scheme
succeeds on the polydisc of `y`. -/
@[expose] def GoodFor {S : Set M} (A : Set (Fin N → M)) (g : (Fin N → M) → M) (y : Fin N → M) :
    List (Block (L := L) S N) → Prop
  | [] => False
  | b :: bs => if D.lgv y ∈ b.W then y ∈ D.VSet A g b.σ else GoodFor A g y bs

/-- **The glued chain on one polydisc.** -/
theorem glue_contr {S : Set M} {A : Set (Fin N → M)} (hA : D.IsRVPullback A)
    {g : (Fin N → M) → M} {y : Fin N → M} (hy : y ∈ A) {Lb : ℕ} :
    ∀ (off : ℕ) (bs : List (Block (L := L) S N)) (h : off + Block.total bs ≤ Lb)
      (X : Set (Fin (N + (N + Lb)) → M)) (c : Fin Lb → M),
    (∀ m, D.lg (c m) = c m) → (∀ m : Fin Lb, off ≤ (m : ℕ) → c m = 0) →
    D.FiberSat X (D.stPadC c '' D.hullPolydisc A y) →
    (∀ z ∈ X, ∀ m : Fin Lb, off ≤ (m : ℕ) → z (slotC N Lb m) = 0) →
    GoodFor (D := D) A g y bs →
    ∀ z ∈ D.hullPolydisc A y, ∀ z' ∈ D.hullPolydisc A y,
      D.lgv (D.chainFun (D.corrChain X (glueRaws D Lb off bs h)) (D.stPadC c z)) =
        D.lgv (D.chainFun (D.corrChain X (glueRaws D Lb off bs h)) (D.stPadC c z')) →
      D.lg (g z) = D.lg (g z')
  | _, [], _, _, _, _, _, _, _, hgood => absurd hgood (by simp [GoodFor])
  | off, b :: bs, h, X, c, hc, hc0, hpiece, hX0, hgood => by
    intro z hz z' hz' hl
    have hb : off + b.ℓ ≤ Lb := by simp at h; omega
    set rawsB := rawGlobal D b.σ (embL b.ℓ Lb off hb) (recOf Lb) b.W
    have hsplit : glueRaws D Lb off (b :: bs) h = rawsB ++ glueRaws D Lb (off + b.ℓ) bs
        (by simp at h; omega) := rfl
    rw [hsplit, corrChain_append, chainFun_append, chainFun_append] at hl
    set X₁ := D.chainFun (D.corrChain X rawsB) '' X
    -- slot conditions for the block
    have hndB : (rawsB.map RawComp.slot).Nodup := by
      have := glueRaws_nodup (D := D) (Lb := Lb) off [b] (by simpa using hb)
      simpa [glueRaws, rawsB] using this
    have hsiB : ∀ r ∈ rawsB, r.slot ≠ r.coord := by
      have := glueRaws_slot_ne (D := D) (Lb := Lb) off [b] (by simpa using hb)
      simpa [glueRaws, rawsB] using this
    have hslotB : ∀ r ∈ rawsB, ∃ m : Fin Lb, off ≤ (m : ℕ) ∧ (m : ℕ) < off + b.ℓ ∧
        r.slot = slotC N Lb m := by
      intro r hr
      obtain ⟨m, h1, h2, h3⟩ := glueRaws_slot (D := D) (Lb := Lb) off [b] (by simpa using hb) r
        (by simpa [glueRaws, rawsB] using hr)
      exact ⟨m, h1, by simpa using h2, h3⟩
    have hz0B : ∀ r ∈ rawsB, ∀ w ∈ X, w r.slot = 0 := by
      intro r hr w hw
      obtain ⟨m, h1, -, h3⟩ := hslotB r hr
      rw [h3]; exact hX0 w hw m h1
    have hgeoB : D.GeoValid X (D.corrChain X rawsB) := geoValid_corrChain hndB hsiB hz0B
    -- slot conditions for the rest
    set rest := glueRaws D Lb (off + b.ℓ) bs (by simp at h; omega)
    have hndR : (rest.map RawComp.slot).Nodup := glueRaws_nodup _ bs _
    have hsiR : ∀ r ∈ rest, r.slot ≠ r.coord := glueRaws_slot_ne _ bs _
    have hX₁0 : ∀ w ∈ X₁, ∀ m : Fin Lb, off + b.ℓ ≤ (m : ℕ) → w (slotC N Lb m) = 0 := by
      intro w hw m hm
      refine chainFun_corrChain_zero (fun z hz => hX0 z hz m (by omega)) rawsB
        (fun r hr h' => ?_) w hw
      obtain ⟨m', -, h2, h3⟩ := hslotB r hr
      have := congrArg Fin.val (slotC_injective Lb (h3.symm.trans h'))
      omega
    have hz0R : ∀ r ∈ rest, ∀ w ∈ X₁, w r.slot = 0 := by
      intro r hr w hw
      obtain ⟨m, h1, -, h3⟩ := glueRaws_slot (D := D) (off + b.ℓ) bs _ r hr
      rw [h3]; exact hX₁0 w hw m h1
    have hgeoR : D.GeoValid X₁ (D.corrChain X₁ rest) := geoValid_corrChain hndR hsiR hz0R
    have hzX : D.stPadC c z ∈ X := hpiece.1 ⟨z, hz, rfl⟩
    have hz'X : D.stPadC c z' ∈ X := hpiece.1 ⟨z', hz', rfl⟩
    by_cases hbW : D.lgv y ∈ b.W
    · -- this block handles the polydisc
      have hV : y ∈ D.VSet A g b.σ := by simpa [GoodFor, hbW] using hgood
      have hl₁ := hgeoR.lgv_eq_of_lgv_eq ⟨_, hzX, rfl⟩ ⟨_, hz'X, rfl⟩ hl
      have hQ : ∀ w ∈ D.hullPolydisc A y, D.lgv w = D.lgv y := fun w hw => hw.1
      have hc0' : ∀ k : Fin b.ℓ, c ⟨off + k, by omega⟩ = 0 := fun k => hc0 _ (by simp)
      have hX0' : ∀ w ∈ X, ∀ k : Fin b.ℓ, w (slotC N Lb ⟨off + k, by omega⟩) = 0 :=
        fun w hw k => hX0 w hw _ (by simp)
      have e := glue_handle (D := D) hb b.σ hbW hQ X hc hc0' hpiece hX0'
      have e1 : D.chainFun (D.corrChain (stPad D b.ℓ '' D.hullPolydisc A y)
          (rawsAlone (D := D) b.σ)) (stPad D b.ℓ z) =
          D.chainFun (D.corrChain X rawsB) (D.stPadC c z) ∘ eB b.ℓ Lb off hb := (e z hz).symm
      have e2 : D.chainFun (D.corrChain (stPad D b.ℓ '' D.hullPolydisc A y)
          (rawsAlone (D := D) b.σ)) (stPad D b.ℓ z') =
          D.chainFun (D.corrChain X rawsB) (D.stPadC c z') ∘ eB b.ℓ Lb off hb := (e z' hz').symm
      have hlLR : D.lgv (D.chainFun (D.corrChain (stPad D b.ℓ '' D.hullPolydisc A y)
            (rawsAlone (D := D) b.σ)) (stPad D b.ℓ z)) =
          D.lgv (D.chainFun (D.corrChain (stPad D b.ℓ '' D.hullPolydisc A y)
            (rawsAlone (D := D) b.σ)) (stPad D b.ℓ z')) := by
        rw [e1, e2, lgv_comp, lgv_comp, hl₁]
      refine hV.2 z hz z' hz' ?_
      rw [chainFun_Gσ_local hA hy b.σ hz, chainFun_Gσ_local hA hy b.σ hz']
      exact hlLR
    · -- this block only regularizes the polydisc
      have hgood' : GoodFor (D := D) A g y bs := by simpa [GoodFor, hbW] using hgood
      obtain ⟨c', hc', hc'eq, hc'z⟩ := chainFun_corrChain_idreg (D := D) (d := D.lgv y) rawsB X c
        (rawShape_rawGlobal hb b.σ b.W) hsiB
        (fun r hr w hw => by
          obtain ⟨k, rfl⟩ := mem_rawGlobal hr
          exact fun h' => hbW (hw ▸ h'.1))
        hc (fun i => D.lg_lg _)
      have hc'0 : ∀ m : Fin Lb, off + b.ℓ ≤ (m : ℕ) → c' m = 0 := by
        intro m hm
        rw [hc'eq m (fun r hr h' => by
          obtain ⟨m', -, h2, h3⟩ := hslotB r hr
          have := congrArg Fin.val (slotC_injective Lb (h3.symm.trans h'))
          omega)]
        exact hc0 m (by omega)
      have himg : D.chainFun (D.corrChain X rawsB) '' (D.stPadC c '' D.hullPolydisc A y) =
          D.stPadC c' '' D.hullPolydisc A y := by
        rw [Set.image_image]
        exact Set.image_congr fun w hw => hc'z w hw.1
      have hpiece' : D.FiberSat X₁ (D.stPadC c' '' D.hullPolydisc A y) := by
        rw [← himg]; exact FiberSat.image_chainFun' hpiece hgeoB
      rw [hc'z z hz.1, hc'z z' hz'.1] at hl
      exact glue_contr hA hy (off + b.ℓ) bs _ X₁ c' hc' hc'0 hpiece' hX₁0 hgood' z hz z' hz' hl

end TKVFModel

end PseudoExp.Section2
