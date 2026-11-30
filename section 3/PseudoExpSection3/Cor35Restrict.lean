module

public import PseudoExpSection3.Thm38Base

/-!
# Special bijections on a part of a set

Infrastructure for Corollary 3.5 in its literal form.

* `restrictChain X cs`: the chain `cs`, valid on a union of polydiscs `X` of a set `Y`, with its
  loci cut down to the `RV`-hull of `X` (stage by stage). By `valid_restrictChain` it is valid on
  `Y`, acts as `cs` on `X` (componentwise: `compFun_restrictComp_of_mem`), and on the rest of `Y`
  only fills the slots, so it keeps an `RV`-pullback there an `RV`-pullback
  (`isRVPullback_image_inert`).
* `isRVPullback_of_union`: a set that is the union of two parts, each a union of polydiscs and an
  `RV`-pullback, is an `RV`-pullback.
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

variable (D) in
/-- A component with its locus cut down to the `RV`-hull of `X`. -/
@[expose] def restrictComp (X : Set (Fin N → M)) (c : SComp M N) : SComp M N :=
  { c with locus := c.locus ∩ D.rvHull X }

variable (D) in
/-- A chain with its loci cut down, stage by stage, to the `RV`-hull of the image of `X`. -/
@[expose] noncomputable def restrictChain :
    Set (Fin N → M) → List (SComp M N) → List (SComp M N)
  | _, [] => []
  | X, c :: cs => D.restrictComp X c :: restrictChain (D.compFun c '' X) cs

theorem restrictChain_length (X : Set (Fin N → M)) (cs : List (SComp M N)) :
    (D.restrictChain X cs).length = cs.length := by
  induction cs generalizing X with
  | nil => rfl
  | cons c cs ih => simp [restrictChain, ih]

theorem restrictChain_getElem_slot (X : Set (Fin N → M)) (cs : List (SComp M N)) (k : ℕ)
    (hk : k < (D.restrictChain X cs).length) :
    (D.restrictChain X cs)[k].slot =
      (cs[k]'(by simpa [restrictChain_length] using hk)).slot := by
  induction cs generalizing X k with
  | nil => simp [restrictChain] at hk
  | cons c cs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih _ k _

theorem mem_rvHull_of_mem_hullPolydisc {X : Set (Fin N → M)} {z y : Fin N → M}
    (hz : z ∈ D.rvHull X) (hy : y ∈ D.hullPolydisc X z) : y ∈ D.rvHull X := by
  obtain ⟨x, hx, hl, -⟩ := hz
  refine ⟨x, hx, hy.1.trans hl, fun i hi => ?_⟩
  rw [← hl]
  exact hy.2 i (by rwa [hl])

theorem Saturated.mem_of_rvHull {X Y : Set (Fin N → M)} (h : D.Saturated X Y) {y : Fin N → M}
    (hy : y ∈ Y) (hyX : y ∈ D.rvHull X) : y ∈ X := by
  obtain ⟨x, hx, hl, -⟩ := hyX
  exact h.2 x hx y hy hl

theorem Saturated.compl {X Y : Set (Fin N → M)} (h : D.Saturated X Y) :
    D.Saturated (Y \ X) Y := by
  refine ⟨Set.diff_subset, fun y hy y' hy' hl => ⟨hy', fun hy'X => hy.2 ?_⟩⟩
  exact h.2 y' hy'X y hy.1 hl.symm

theorem compFun_restrictComp_of_mem {X : Set (Fin N → M)} {c : SComp M N} {x : Fin N → M}
    (hx : x ∈ X) : D.compFun (D.restrictComp X c) x = D.compFun c x := by
  have h' : (x ∈ c.locus ∩ D.rvHull X) = (x ∈ c.locus) :=
    propext ⟨fun h => h.1, fun h => ⟨h, D.subset_rvHull X hx⟩⟩
  simp only [compFun, restrictComp, h']

/-- A set made of two parts, each a union of polydiscs and an `RV`-pullback, is an
`RV`-pullback. -/
theorem isRVPullback_of_union {P Q : Set (Fin N → M)} (hP : D.Saturated P (P ∪ Q))
    (hQ : D.Saturated Q (P ∪ Q)) (hPpb : D.IsRVPullback P) (hQpb : D.IsRVPullback Q) :
    D.IsRVPullback (P ∪ Q) := by
  rintro y (hy | hy)
  · obtain ⟨F, hF⟩ := hPpb y hy
    refine ⟨F, ?_⟩
    rw [← hF]
    ext z
    exact ⟨fun h => ⟨hP.2 y hy z h.1 h.2, h.2⟩, fun h => ⟨Or.inl h.1, h.2⟩⟩
  · obtain ⟨F, hF⟩ := hQpb y hy
    refine ⟨F, ?_⟩
    rw [← hF]
    ext z
    exact ⟨fun h => ⟨hQ.2 y hy z h.1 h.2, h.2⟩, fun h => ⟨Or.inr h.1, h.2⟩⟩

/-- The image of an `RV`-pullback, on which a component acts as the identity (it only fills the
slot), is an `RV`-pullback, and stays a union of polydiscs. -/
theorem isRVPullback_image_inert {Y Q : Set (Fin N → M)} {c : SComp M N} (hc : D.GeoComp Y c)
    (hQY : D.Saturated Q Y) (hQ : D.IsRVPullback Q) (hQc : ∀ z ∈ Q, z ∉ c.locus) :
    D.IsRVPullback (D.compFun c '' Q) ∧ D.Saturated (D.compFun c '' Q) (D.compFun c '' Y) := by
  have hsat : D.Saturated (D.compFun c '' Q) (D.compFun c '' Y) := hQY.image hc
  refine ⟨?_, hsat⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨F, hF⟩ := hQ z hz
  have hcz : ∀ w ∈ Q, ∀ i, i ≠ c.slot → D.compFun c w i = w i := by
    intro w hw i his
    by_cases hic : i = c.coord
    · rw [hic, compFun_coord_of_not_mem c hc.slot_ne (hQc w hw)]
    · exact compFun_of_ne c w hic his
  have hzs : z c.slot = 0 := hc.slot_zero z (hQY.1 hz)
  refine ⟨insert c.slot F, ?_⟩
  ext y
  constructor
  · rintro ⟨⟨z', hz', rfl⟩, hl⟩
    have hl' : D.lgv z' = D.lgv z :=
      hc.lgv_eq_of_lgv_compFun_eq (hQY.1 hz') (hQY.1 hz) hl
    have hz'F : z' ∈ D.rvPolydisc (D.lgv z) F := hF ▸ ⟨hz', hl'⟩
    refine ⟨hl, ?_⟩
    rintro i (rfl | hi)
    · show D.compFun c z' c.slot = D.lg (D.compFun c z c.slot)
      rw [compFun_slot, compFun_slot, lg_lg]
      exact congrFun hl' c.coord
    · by_cases his : i = c.slot
      · subst his
        show D.compFun c z' c.slot = D.lg (D.compFun c z c.slot)
        rw [compFun_slot, compFun_slot, lg_lg]
        exact congrFun hl' c.coord
      · show D.compFun c z' i = D.lg (D.compFun c z i)
        rw [hcz z' hz' i his, hcz z hz i his]
        exact hz'F.2 i hi
  · rintro ⟨hl, hfr⟩
    set z' := Function.update y c.slot 0 with hz'def
    have hy_i : ∀ i, i ≠ c.slot → D.lg (y i) = D.lg (z i) := by
      intro i his
      have := congrFun hl i
      simp only [lgv] at this
      rw [this, hcz z hz i his]
    have hlz : D.lgv z' = D.lgv z := by
      funext i
      by_cases his : i = c.slot
      · subst his
        simp only [lgv, z', Function.update_self, hzs]
      · simp only [lgv, z', Function.update_of_ne his]
        exact hy_i i his
    have hz'Q : z' ∈ Q := by
      have : z' ∈ D.rvPolydisc (D.lgv z) F := by
        refine ⟨hlz, fun i hi => ?_⟩
        by_cases his : i = c.slot
        · subst his
          simp only [z', Function.update_self, lgv, hzs, D.lg_zero]
        · simp only [z', Function.update_of_ne his]
          rw [hfr i (Or.inr hi)]
          show D.lg (D.compFun c z i) = D.lg (z i)
          rw [hcz z hz i his]
      rw [← hF] at this
      exact this.1
    refine ⟨⟨z', hz'Q, ?_⟩, hl⟩
    funext i
    by_cases his : i = c.slot
    · subst his
      rw [compFun_slot, hfr c.slot (Set.mem_insert _ _)]
      show D.lg (z' c.coord) = D.lg (D.compFun c z c.slot)
      rw [compFun_slot, lg_lg]
      have h1 : z' c.coord = y c.coord := by simp [z', Function.update_of_ne hc.slot_ne.symm]
      rw [h1]
      exact hy_i c.coord hc.slot_ne.symm
    · rw [hcz z' hz'Q i his]
      simp [z', Function.update_of_ne his]

end SignedValuedData

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M}

open Classical

variable {S : Set M} {N : ℕ}

/-- **Restriction to a part.** If `X` is a union of polydiscs of `Y` and `cs` is valid on `X`,
then `cs` with its loci cut down to (the images of) `X` is valid on `Y`, acts as `cs` on `X`,
keeps (the image of) `X` a union of polydiscs, and outside `X` only fills slots. -/
theorem valid_restrictChain {X Y : Set (Fin N → M)} (hXY : D.Saturated X Y) (hXdef : D.TKDef S X)
    {cs : List (SComp M N)} (hcs : D.Valid S X cs)
    (hslot : ∀ z ∈ Y, z ∉ X → ∀ c ∈ cs, z c.slot = 0)
    (hdist : cs.Pairwise fun c c' => c.slot ≠ c'.slot) :
    D.Valid S Y (D.restrictChain X cs) ∧
      (∀ x ∈ X, D.chainFun (D.restrictChain X cs) x = D.chainFun cs x) ∧
      D.Saturated (D.chainFun cs '' X) (D.chainFun (D.restrictChain X cs) '' Y) ∧
      ∀ Q : Set (Fin N → M), D.Saturated Q Y → Q ∩ X = ∅ → D.IsRVPullback Q →
        D.IsRVPullback (D.chainFun (D.restrictChain X cs) '' Q) ∧
        D.Saturated (D.chainFun (D.restrictChain X cs) '' Q)
          (D.chainFun (D.restrictChain X cs) '' Y) := by
  induction cs generalizing X Y with
  | nil =>
    refine ⟨trivial, fun _ _ => rfl, by simpa [restrictChain] using hXY,
      fun Q hQ _ hQpb => by simpa [restrictChain] using ⟨hQpb, hQ⟩⟩
  | cons c cs ih =>
    obtain ⟨hc, hcs'⟩ := hcs
    set c' := D.restrictComp X c with hc'def
    have hlocY : ∀ z ∈ Y, z ∈ c'.locus → z ∈ X := fun z hz hzl => hXY.mem_of_rvHull hz hzl.2
    -- the restricted component is valid on `Y`
    have hgeo : D.GeoComp Y c' := by
      refine ⟨hc.slot_ne, fun z hz => ?_, fun z hz hzY => ?_, fun z hz hzY => ?_,
        hc.focus_dep, fun z hz hzY => hc.focus_mem z hz.1 hz.2⟩
      · by_cases hzX : z ∈ X
        · exact hc.slot_zero z hzX
        · exact hslot z hz hzX c (List.mem_cons_self ..)
      · obtain ⟨hzX', hpeq⟩ := hXY.mem_rvHull hz.2
        rw [← hpeq]
        intro y hy
        exact ⟨hc.locus_sat z hz.1 hz.2 hy, mem_rvHull_of_mem_hullPolydisc hz.2 hy⟩
      · obtain ⟨x, hx, hl, -⟩ := hz.2
        rw [hl, ← hXY.frozen_eq hx, ← hl]
        exact hc.not_frozen z hz.1 hz.2
    have hcomp : D.IsComp S Y c' := by
      refine ⟨hgeo, hc.def_locus.inter (tkDef_rvHull hXdef), hc.def_focus, fun z hz hzY => ?_⟩
      obtain ⟨hzYH, hpeq⟩ := hXY.mem_rvHull hz.2
      obtain ⟨μ, h1, h2, h3, h4⟩ := hc.local_def z hz.1 hz.2
      refine ⟨μ, fun y hy => h1 y ⟨by rw [hpeq]; exact hy.1,
        hXY.mem_of_rvHull hy.2 (mem_rvHull_of_mem_hullPolydisc hz.2 (by rw [hpeq]; exact hy.1))⟩,
        ?_, ?_, ?_⟩
      · rw [← hpeq]; exact h2
      · rw [← hpeq]; exact h3
      · rw [← hpeq]; exact h4
    -- the next stage
    have hXY' : D.Saturated (D.compFun c '' X) (D.compFun c' '' Y) := by
      have h1 : D.compFun c '' X = D.compFun c' '' X :=
        Set.image_congr fun x hx => (compFun_restrictComp_of_mem hx).symm
      rw [h1]
      exact hXY.image hgeo
    have hXdef' : D.TKDef S (D.compFun c '' X) :=
      TKFunV.image' (tkFunV_compFun hc.def_locus hc.tkFun1_focus) hXdef
    have hslot' : ∀ z ∈ D.compFun c' '' Y, z ∉ D.compFun c '' X → ∀ c₂ ∈ cs, z c₂.slot = 0 := by
      rintro _ ⟨z, hzY, rfl⟩ hzX c₂ hc₂
      have hzX0 : z ∉ X := fun h => hzX ⟨z, h, (compFun_restrictComp_of_mem h).symm⟩
      have hzl : z ∉ c'.locus := fun h => hzX0 (hlocY z hzY h)
      have hne : c₂.slot ≠ c.slot := ((List.pairwise_cons.mp hdist).1 c₂ hc₂).symm
      by_cases hco : c₂.slot = c.coord
      · have h1 : D.compFun c' z c.coord = z c.coord := compFun_coord_of_not_mem c' hc.slot_ne hzl
        rw [hco, h1, ← hco]
        exact hslot z hzY hzX0 c₂ (List.mem_cons_of_mem _ hc₂)
      · rw [compFun_of_ne c' _ hco hne]
        exact hslot z hzY hzX0 c₂ (List.mem_cons_of_mem _ hc₂)
    obtain ⟨hv, hact, hsat, hQ⟩ := ih hXY' hXdef' hcs' hslot' (List.pairwise_cons.mp hdist).2
    refine ⟨⟨hcomp, hv⟩, fun x hx => ?_, ?_, fun Q hQY hQX hQpb => ?_⟩
    · show D.chainFun (D.restrictChain _ cs) (D.compFun c' x) = D.chainFun cs (D.compFun c x)
      rw [compFun_restrictComp_of_mem hx]
      exact hact _ ⟨x, hx, rfl⟩
    · have e1 : D.chainFun (c :: cs) '' X = D.chainFun cs '' (D.compFun c '' X) :=
        image_chainFun_cons c cs X
      have e2 : D.chainFun (D.restrictChain X (c :: cs)) '' Y =
          D.chainFun (D.restrictChain (D.compFun c '' X) cs) '' (D.compFun c' '' Y) :=
        image_chainFun_cons c' _ Y
      rw [e1, e2]
      exact hsat
    · have hQc : ∀ z ∈ Q, z ∉ c'.locus := fun z hz hzl =>
        (Set.eq_empty_iff_forall_notMem.mp hQX) z ⟨hz, hlocY z (hQY.1 hz) hzl⟩
      obtain ⟨hQpb', hQsat'⟩ := isRVPullback_image_inert hgeo hQY hQpb hQc
      have hQX' : D.compFun c' '' Q ∩ D.compFun c '' X = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr ?_
        rintro _ ⟨⟨q, hq, rfl⟩, ⟨x, hx, he⟩⟩
        rw [← compFun_restrictComp_of_mem hx] at he
        have := hgeo.injOn (hXY.1 hx) (hQY.1 hq) he
        exact (Set.eq_empty_iff_forall_notMem.mp hQX) q ⟨hq, this ▸ hx⟩
      have e2 : D.chainFun (D.restrictChain X (c :: cs)) '' Y =
          D.chainFun (D.restrictChain (D.compFun c '' X) cs) '' (D.compFun c' '' Y) :=
        image_chainFun_cons c' _ Y
      have e3 : D.chainFun (D.restrictChain X (c :: cs)) '' Q =
          D.chainFun (D.restrictChain (D.compFun c '' X) cs) '' (D.compFun c' '' Q) :=
        image_chainFun_cons c' _ Q
      rw [e2, e3]
      exact hQ _ hQsat' hQX' hQpb'

theorem appendForm_restrictChain {K ℓ : ℕ} (X : Set (Fin (K + ℓ) → M))
    {cs : List (SComp M (K + ℓ))} (h : AppendForm cs) : AppendForm (D.restrictChain X cs) := by
  obtain ⟨hlen, hslot⟩ := h
  refine ⟨by rw [restrictChain_length]; exact hlen, fun k hk => ?_⟩
  rw [restrictChain_getElem_slot]
  exact hslot k _

theorem AppendForm.pairwise_slot {K ℓ : ℕ} {cs : List (SComp M (K + ℓ))} (h : AppendForm cs) :
    cs.Pairwise fun c c' => c.slot ≠ c'.slot := by
  obtain ⟨hlen, hslot⟩ := h
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij he
  rw [hslot i hi, hslot j hj] at he
  have := congrArg Fin.val he
  simp at this
  omega

end TKVFModel

end PseudoExp.Section2
