module

public import PseudoExpSection3.KeyLemma3
public import PseudoExpSection3.Compactness

/-!
# The compactness step of Lemma 3.4: assembly

* `origin_mem_VSet`: the scheme of the local special bijection that `YinCor56` gives on the polydisc
  of `y` succeeds on that polydisc.
* `key_lemma`: compactness gives finitely many schemes covering `A`; the glued chain is a special
  bijection on `A`, in append form, such that `g ∘ T⁻¹` is `rv`-contractible.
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

/-! ### The local special bijection is recovered on its polydisc -/

theorem GeoValid.slot_ne_coord {N' : ℕ} {X : Set (Fin N' → M)} {cs : List (SComp M N')}
    (h : D.GeoValid X cs) : ∀ c ∈ cs, c.slot ≠ c.coord := by
  induction cs generalizing X with
  | nil => intro c hc; exact absurd hc (List.not_mem_nil)
  | cons c cs ih =>
    intro c' hc'
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact h.1.slot_ne
    · exact ih h.2 c' hc'

theorem stPad_comp_embL {ℓ : ℕ} (z : Fin N → M) :
    stPad D ℓ z ∘ embL ℓ ℓ 0 (by omega) = padPt ℓ z := by
  funext a
  refine Fin.addCases (fun i => ?_) (fun k => ?_) a
  · simp [embL, origC, stPad, padPt]
  · simp [embL, slotC, stPad, padPt]

theorem corresp_embL {ℓ : ℕ} (Q : Set (Fin N → M)) :
    D.Corresp (embL ℓ ℓ 0 (by omega)) (stPad D ℓ '' Q) (padTo ℓ Q) where
  inj := embL_injective _
  maps := by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz, (stPad_comp_embL z).symm⟩
  onto := by rintro _ ⟨z, hz, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, stPad_comp_embL z⟩
  extra_kΔ := by
    rintro _ ⟨z, -, rfl⟩ q hq
    rcases coord_cases q with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨m, rfl⟩
    · exact absurd ⟨Fin.castAdd ℓ i, by simp [embL]⟩ hq
    · simp [stPad, storeC, lgv, lg_lg]
    · exact absurd ⟨Fin.natAdd N m, by simp [embL]⟩ hq
  extra_det := by
    rintro _ ⟨z, -, rfl⟩ _ ⟨z', -, rfl⟩ hl q hq
    rw [stPad_comp_embL, stPad_comp_embL] at hl
    have hl' : D.lgv z = D.lgv z' := funext fun i => by
      have := congrFun hl (Fin.castAdd ℓ i)
      simpa [lgv, padPt] using this
    rcases coord_cases q with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨m, rfl⟩
    · exact absurd ⟨Fin.castAdd ℓ i, by simp [embL]⟩ hq
    · have := congrFun hl' i
      simpa [stPad, storeC] using this
    · exact absurd ⟨Fin.natAdd N m, by simp [embL]⟩ hq

theorem rawChainCorresp_alone_local {S : Set M} {ℓ : ℕ} (σ : Scheme (L := L) S N ℓ)
    (d : Fin N → M) :
    RawChainCorresp (embL ℓ ℓ 0 (by omega)) {w | recOf ℓ w = d} (rawsAlone (D := D) σ)
      (σ.rawLocal D d) := by
  refine rawChainCorresp_ofFn fun k => ⟨rfl, rfl, fun w hw => ⟨?_, ?_⟩⟩
  · simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
    rw [Set.mem_ofPred_eq.mp hw]
  · simp only
    rw [Set.mem_ofPred_eq.mp hw]

/-- **The scheme of a local special bijection succeeds on its polydisc.** -/
theorem origin_mem_VSet {S : Set M} {A : Set (Fin N → M)} (hA : D.IsRVPullback A)
    {g : (Fin N → M) → M} {y : Fin N → M} (hy : y ∈ A) {ℓ : ℕ}
    {cs : List (SComp M (N + ℓ))} (hcs : D.GeoValid (padTo ℓ (D.hullPolydisc A y)) cs)
    (hcontr : ∀ z ∈ D.hullPolydisc A y, ∀ z' ∈ D.hullPolydisc A y,
      D.lgv (D.chainFun cs (padPt ℓ z)) = D.lgv (D.chainFun cs (padPt ℓ z')) →
      D.lg (g z) = D.lg (g z'))
    {σ : Scheme (L := L) S N ℓ} (hσ : σ.rawLocal D (D.lgv y) = cs.map SComp.toRaw) :
    y ∈ D.VSet A g σ := by
  refine ⟨hy, fun z hz z' hz' hl => hcontr z hz z' hz' ?_⟩
  rw [chainFun_Gσ_local hA hy σ hz, chainFun_Gσ_local hA hy σ hz'] at hl
  set Q := D.hullPolydisc A y
  have hcor := corresp_embL (D := D) (ℓ := ℓ) Q
  -- slot conditions on the small side
  have hndL : ((σ.rawLocal D (D.lgv y)).map RawComp.slot).Nodup := by
    simp only [Scheme.rawLocal, List.map_ofFn]
    exact List.nodup_ofFn.mpr fun k k' h => Fin.ext (by have := congrArg Fin.val h; simpa using this)
  have hsiL : ∀ r ∈ σ.rawLocal D (D.lgv y), r.slot ≠ r.coord := by
    intro r hr
    simp only [Scheme.rawLocal, List.mem_ofFn] at hr
    obtain ⟨k, rfl⟩ := hr
    exact (σ.coord_ne k).symm
  have hzL : ∀ r ∈ σ.rawLocal D (D.lgv y), ∀ w ∈ padTo ℓ Q, w r.slot = 0 := by
    intro r hr
    simp only [Scheme.rawLocal, List.mem_ofFn] at hr
    obtain ⟨k, rfl⟩ := hr
    rintro _ ⟨z, -, rfl⟩
    exact padPt_natAdd ℓ z k
  have key : ∀ w ∈ Q, D.chainFun (D.corrChain (stPad D ℓ '' Q) (rawsAlone (D := D) σ))
      (stPad D ℓ w) ∘ embL ℓ ℓ 0 (by omega) = D.chainFun cs (padPt ℓ w) := by
    intro w hw
    have e1 := hcor.chainFun_corrChain (Q := Set.range (storeC N ℓ)) (d := stPad D ℓ w)
      (rs' := rawsAlone (D := D) σ) (rs := σ.rawLocal D (D.lgv y)) ?_ ?_ ?_ ?_ hndL hsiL hzL _
      ⟨w, hw, rfl⟩
    · rw [e1, stPad_comp_embL, hσ]
      exact corrChain_eqOn_of_geoValid hcs _ ⟨w, hw, rfl⟩
    · have := rawChainCorresp_alone_local (D := D) σ (D.lgv y)
      convert this using 2
      ext v
      constructor
      · intro hv; funext i; exact (hv _ ⟨i, rfl⟩).trans (by simp [stPad, storeC, hw.1])
      · rintro hv _ ⟨i, rfl⟩
        have := congrFun hv i
        simp only [recOf] at this
        rw [this]; simp [stPad, storeC, hw.1]
    · rintro _ ⟨z', hz'', rfl⟩ _ ⟨i, rfl⟩
      simp [stPad, storeC, hz''.1, hw.1]
    · rintro _ ⟨i, rfl⟩
      simp [stPad, storeC, lgv, lg_lg]
    · intro r hr ⟨i, hi⟩
      obtain ⟨k, rfl⟩ := mem_rawGlobal hr
      exact embL_ne_storeC (by omega) _ i hi.symm
  rw [← key z hz, ← key z' hz', lgv_comp, lgv_comp, hl]

/-! ### Append form of the glued chain -/

theorem corrChain_map_slot {N' : ℕ} (X : Set (Fin N' → M)) (rs : List (RawComp M N')) :
    (D.corrChain X rs).map SComp.slot = rs.map RawComp.slot := by
  induction rs generalizing X with
  | nil => rfl
  | cons r rs ih => simp only [corrChain, List.map_cons, ih]; rfl

theorem glueRaws_map_slot {S : Set M} (Lb : ℕ) :
    ∀ (off : ℕ) (bs : List (Block (L := L) S N)) (h : off + Block.total bs ≤ Lb),
    (glueRaws D Lb off bs h).map RawComp.slot =
      List.ofFn fun m : Fin (Block.total bs) => slotC N Lb ⟨off + m, by omega⟩
  | off, [], h => by simp [glueRaws]
  | off, b :: bs, h => by
    have hb : off + b.ℓ + Block.total bs ≤ Lb := by simp at h; omega
    have hrest := glueRaws_map_slot Lb (off + b.ℓ) bs hb
    simp only [glueRaws, List.map_append, hrest]
    have e : Block.total (b :: bs) = b.ℓ + Block.total bs := Block.total_cons b bs
    rw [List.ofFn_congr e, List.ofFn_add]
    congr 1
    · simp only [rawGlobal, List.map_ofFn]
      congr 1
      funext k
      simp only [Function.comp_apply, embL_natAdd]
      congr 1
    · congr 1
      funext m
      congr 1
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_natAdd]
      omega

theorem appendForm_glueChain {S : Set M} {A : Set (Fin N → M)} (bs : List (Block (L := L) S N)) :
    AppendForm (D.glueChain A (Block.total bs) bs le_rfl) := by
  have hmap : (D.glueChain A (Block.total bs) bs le_rfl).map SComp.slot =
      List.ofFn fun k : Fin (N + Block.total bs) => Fin.natAdd N k := by
    simp only [glueChain, List.map_append, corrChain_map_slot, storeRaws, List.map_ofFn,
      glueRaws_map_slot]
    rw [List.ofFn_add]
    congr 1
    refine congrArg List.ofFn (funext fun m => ?_)
    apply Fin.ext
    simp [slotC_val]
  have hlen : (D.glueChain A (Block.total bs) bs le_rfl).length = N + Block.total bs := by
    have := congrArg List.length hmap
    simpa using this
  refine ⟨hlen, fun k hk => ?_⟩
  have hk' : k < ((D.glueChain A (Block.total bs) bs le_rfl).map SComp.slot).length := by
    simpa using hk
  have h1 := List.getElem_map (f := SComp.slot) (l := D.glueChain A (Block.total bs) bs le_rfl)
    (h := hk')
  have h2 := List.getElem_of_eq hmap hk'
  rw [List.getElem_ofFn] at h2
  exact h1.symm.trans h2

/-! ### The compactness step -/

theorem goodFor_of {S : Set M} {A : Set (Fin N → M)} {g : (Fin N → M) → M} {y : Fin N → M} :
    ∀ bs : List (Block (L := L) S N), (∀ b ∈ bs, D.lgv y ∈ b.W → y ∈ D.VSet A g b.σ) →
      (∃ b ∈ bs, D.lgv y ∈ b.W) → GoodFor (D := D) A g y bs
  | [], _, ⟨b, hb, _⟩ => absurd hb (List.not_mem_nil)
  | b :: bs, h1, ⟨b', hb', hb'W⟩ => by
    simp only [GoodFor]
    split_ifs with hbW
    · exact h1 b (List.mem_cons_self ..) hbW
    · refine goodFor_of bs (fun b'' hb'' => h1 b'' (List.mem_cons_of_mem _ hb'')) ?_
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact absurd hb'W hbW
      · exact ⟨b', hb', hb'W⟩

/-- **The compactness step of Lemma 3.4.** Let `A` be an `RV`-pullback definable over `S` and `g` a
function definable over `S` that is, on each polydisc `𝔮` of `A`, `L_TRV`-definable over
`S ∪ KΔ(𝔮)`. Then there is a special bijection `T` on `A` (append form, valid over `S`) such that
`g ∘ T⁻¹` is `rv`-contractible. Assumes the cited `YinCor56`, the saturation of the model over
`S`, and that `Γ(S)` is nontrivial. -/
theorem key_lemma (hYin : D.YinCor56) {S : Set M} (hS : TKClosed D S)
    (hSΓ : ∃ s ∈ S, s ≠ 0 ∧ |D.vv s| ≠ 1) {κ : Cardinal.{u}}
    (hsat : letI := D.toLTKStructure; SaturatedExtension.IsSat (L := LTK L) M κ)
    (hSκ : Cardinal.mk S < κ) {A : Set (Fin N → M)} (hA : D.TKDef S A)
    (hApb : D.IsRVPullback A) {g : (Fin N → M) → M} (hg : D.TKFun1 S g)
    (hgloc : ∀ y ∈ A, D.CDefOn (S ∪ D.KΔof S (D.lgv y))
      {v : Fin (N + 1) → M | Fin.init v ∈ D.hullPolydisc A y ∧ v (Fin.last N) = g (Fin.init v)}) :
    ∃ (ℓ : ℕ) (cs : List (SComp M (N + ℓ))), AppendForm cs ∧ D.Valid S (padTo ℓ A) cs ∧
      ∀ z ∈ A, ∀ z' ∈ A, D.lgv (D.chainFun cs (padPt ℓ z)) = D.lgv (D.chainFun cs (padPt ℓ z')) →
        D.lg (g z) = D.lg (g z') := by
  classical
  -- every polydisc is covered by the set of some scheme
  have hcov : ∀ y ∈ A, ∃ i : Σ ℓ : ℕ, Scheme (L := L) S N ℓ, y ∈ D.VSet A g i.2 := by
    intro y hy
    set P := S ∪ D.KΔof S (D.lgv y)
    obtain ⟨s, hs, hs0, hs1⟩ := hSΓ
    obtain ⟨ℓ, cs, hAF, ⟨hgeo, hdef⟩, hcontr⟩ := hYin P ⟨s, Or.inl hs, hs0, hs1⟩ N (D.lgv y)
      (D.frozen A (D.lgv y)) (fun i => D.lgv_mem_KΔ y i)
      (fun i => Or.inr (mem_KΔof (D.lgv_mem_KΔ y) i)) g (hgloc y hy)
    obtain ⟨σ, hσ⟩ := exists_scheme (L := L) (D := D) (S := S) (D.lgv y) hAF
      (GeoValid.slot_ne_coord hgeo) hdef
    exact ⟨⟨ℓ, σ⟩, origin_mem_VSet hApb hy hgeo hcontr hσ⟩
  -- compactness
  have hV : ∀ i : Σ ℓ : ℕ, Scheme (L := L) S N ℓ, D.TKDef S (D.VSet A g i.2) :=
    fun i => tkDef_VSet hS hA hg i.2
  obtain ⟨s, hs⟩ : ∃ s : Finset (Σ ℓ : ℕ, Scheme (L := L) S N ℓ),
      A ⊆ ⋃ i ∈ s, D.VSet A g i.2 := by
    letI := D.toLTKStructure
    exact exists_finite_subcover hsat hSκ hA hV fun y hy => by
      obtain ⟨i, hi⟩ := hcov y hy
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
  -- the blocks
  let bs : List (Block (L := L) S N) := s.toList.map fun i => ⟨i.1, i.2, D.lgv '' D.VSet A g i.2⟩
  have hW : ∀ b ∈ bs, D.TKDef S b.W := by
    intro b hb
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
    exact TKFunV.image' (tkFunV_comp_map id).lgv (hV i)
  have hgood : ∀ y ∈ A, GoodFor (D := D) A g y bs := by
    intro y hy
    refine goodFor_of bs (fun b hb hyW => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
      obtain ⟨y', hy', hl⟩ := hyW
      exact VSet_congr hy' hy hl.symm
    · obtain ⟨i, hi, hyV⟩ := Set.mem_iUnion₂.mp (hs hy)
      exact ⟨_, List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩, ⟨y, hyV, rfl⟩⟩
  set Lb := Block.total bs
  set Tc := D.glueChain A Lb bs le_rfl
  have hvalid : D.Valid S (padTo (N + Lb) A) Tc := valid_glueChain hS hA le_rfl hW
  refine ⟨N + Lb, Tc, appendForm_glueChain bs, hvalid, fun z hz z' hz' hl => ?_⟩
  -- the two points lie in the same polydisc
  have hpz : padPt (N + Lb) z ∈ padTo (N + Lb) A := ⟨z, hz, rfl⟩
  have hpz' : padPt (N + Lb) z' ∈ padTo (N + Lb) A := ⟨z', hz', rfl⟩
  have hl0 := hvalid.geoValid.lgv_eq_of_lgv_eq hpz hpz' hl
  have hlz : D.lgv z = D.lgv z' := funext fun i => by
    have := congrFun hl0 (Fin.castAdd (N + Lb) i)
    simpa [lgv, padPt] using this
  have hzQ : z ∈ D.hullPolydisc A z := mem_hullPolydisc_self hz
  have hz'Q : z' ∈ D.hullPolydisc A z := by
    rw [← hApb.lgFiber_eq hz]; exact ⟨hz', hlz.symm⟩
  -- the glued chain on that polydisc
  simp only [Tc, glueChain, chainFun_append, chainFun_storeRaws] at hl
  have hfs := fiberSat_stPad (D := D) hApb hz (0 : Fin Lb → M)
  exact glue_contr hApb hz 0 bs (by rw [zero_add]) (stPad D Lb '' A) 0 (fun m => by simp [D.lg_zero])
    (fun _ _ => rfl) hfs (by rintro _ ⟨x, -, rfl⟩ m -; simp [stPad, slotC]) (hgood z hz)
    z hzQ z' hz'Q hl

end TKVFModel

end PseudoExp.Section2
