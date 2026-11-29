module

public import PseudoExpSection3.Special

/-!
# Self-correcting components

The proofs of Section 3 build special bijections "by compactness": for each `RV`-polydisc there is
a local special bijection, finitely many uniform families of them cover all polydiscs, and these
are put together. To make the result a special bijection without checking the conditions of
Definition 3.2 family by family, each component is corrected against the current image `X`.

* `normz i s z`: `z` with the targeted coordinate `i` replaced by its `lg` and the slot `s` by `0`.
* `corrComp X i s L F`: the locus is the set of points of `L` at which, on their polydisc of
  `RVH(X)`, the conditions of Definition 3.2 hold (the polydisc lies in `L`, the coordinate `i` is
  not frozen, the focus lies in the right `rv`-fiber); the focus is `F ∘ normz i s`, so it depends
  only on the other coordinates and on `lg` of the targeted one.

`geoComp_corrComp`: a corrected component satisfies the geometric conditions of Definition 3.2 on
`X`, as soon as its slot is a zero coordinate of `X` distinct from `i`. `compFun_corrComp_eqOn`: if
`L` and `F` already came from a component valid on `X`, the correction changes nothing on `X`.
`corrChain` corrects a list of raw components stage by stage (`geoValid_corrChain`).
-/

public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

/-- The raw data of a component, before correction. -/
structure RawComp (M : Type*) (N : ℕ) where
  coord : Fin N
  slot : Fin N
  locus : Set (Fin N → M)
  focus : (Fin N → M) → M

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] (D : SignedValuedData M)
  {N : ℕ}

open Classical

/-- `z` with the coordinate `i` replaced by its `lg` and the slot `s` by `0`. -/
@[expose] def normz (i s : Fin N) (z : Fin N → M) : Fin N → M :=
  Function.update (Function.update z i (D.lg (z i))) s 0

/-- A component corrected against the current image `X`. -/
@[expose] def corrComp (X : Set (Fin N → M)) (i s : Fin N) (L : Set (Fin N → M))
    (F : (Fin N → M) → M) : SComp M N where
  coord := i
  slot := s
  locus := {z | z ∈ L ∧ (z ∈ D.rvHull X → D.hullPolydisc X z ⊆ L ∧ i ∉ D.frozen X (D.lgv z) ∧
    ∀ z' ∈ D.hullPolydisc X z, D.lg (F (D.normz i s z')) = D.lg (z' i))}
  focus := fun z => F (D.normz i s z)

/-- A list of raw components, corrected stage by stage. -/
@[expose] noncomputable def corrChain : Set (Fin N → M) → List (RawComp M N) → List (SComp M N)
  | _, [] => []
  | X, r :: rs => D.corrComp X r.coord r.slot r.locus r.focus ::
      corrChain (D.compFun (D.corrComp X r.coord r.slot r.locus r.focus) '' X) rs

variable {D}

/-! ### Polydiscs of the hull -/

theorem hullPolydisc_congr (A : Set (Fin N → M)) {z z' : Fin N → M} (h : D.lgv z = D.lgv z') :
    D.hullPolydisc A z = D.hullPolydisc A z' := by
  simp only [hullPolydisc, h]

theorem mem_hullPolydisc_of_mem_rvHull {A : Set (Fin N → M)} {z : Fin N → M}
    (hz : z ∈ D.rvHull A) : z ∈ D.hullPolydisc A z := by
  obtain ⟨x, hx, hzx, hfr⟩ := hz
  rw [hullPolydisc_congr A hzx]
  exact ⟨hzx, hfr⟩

theorem hullPolydisc_subset_rvHull {A : Set (Fin N → M)} {z : Fin N → M}
    (hz : z ∈ D.rvHull A) : D.hullPolydisc A z ⊆ D.rvHull A := by
  obtain ⟨x, hx, hzx, -⟩ := hz
  rw [hullPolydisc_congr A hzx]
  exact hullPolydisc_subset hx

theorem lgv_eq_of_mem_hullPolydisc {A : Set (Fin N → M)} {z z' : Fin N → M}
    (h : z' ∈ D.hullPolydisc A z) : D.lgv z' = D.lgv z := h.1

/-- A coordinate that is `0` on `A` is frozen in every polydisc of the hull. -/
theorem mem_frozen_of_zero {A : Set (Fin N → M)} {q : Fin N} (hq : ∀ z ∈ A, z q = 0)
    (w : Fin N → M) (hw : ∃ x ∈ A, D.lgv x = w) : q ∈ D.frozen A w := by
  obtain ⟨x, hx, rfl⟩ := hw
  intro y hy _
  rw [hq y hy]
  simp only [lgv, hq x hx, D.lg_zero]

/-! ### The corrected component -/

theorem lgv_normz {i s : Fin N} (z : Fin N → M) (hz : z s = 0) : D.lgv (D.normz i s z) = D.lgv z := by
  funext j
  simp only [lgv, normz]
  by_cases hjs : j = s
  · subst hjs; rw [Function.update_self, hz]
  rw [Function.update_of_ne hjs]
  by_cases hji : j = i
  · subst hji; rw [Function.update_self, lg_lg]
  · rw [Function.update_of_ne hji]

theorem normz_eq_of_agree {i s : Fin N} {z z' : Fin N → M}
    (h : ∀ j, j ≠ i → j ≠ s → z j = z' j) (hl : D.lg (z i) = D.lg (z' i)) :
    D.normz i s z = D.normz i s z' := by
  funext j
  simp only [normz]
  by_cases hjs : j = s
  · subst hjs; rw [Function.update_self, Function.update_self]
  rw [Function.update_of_ne hjs, Function.update_of_ne hjs]
  by_cases hji : j = i
  · subst hji; rw [Function.update_self, Function.update_self, hl]
  · rw [Function.update_of_ne hji, Function.update_of_ne hji, h j hji hjs]

/-- `normz` keeps a point in its polydisc of the hull, if the slot is a zero coordinate and the
targeted coordinate is not frozen. -/
theorem normz_mem_hullPolydisc {A : Set (Fin N → M)} {i s : Fin N} (hsz : ∀ z ∈ A, z s = 0)
    {z z' : Fin N → M} (hz : z ∈ D.rvHull A) (hz' : z' ∈ D.hullPolydisc A z)
    (hi : i ∉ D.frozen A (D.lgv z)) : D.normz i s z' ∈ D.hullPolydisc A z := by
  have hz'H : z' ∈ D.rvHull A := hullPolydisc_subset_rvHull hz hz'
  obtain ⟨x, hx, hzx, -⟩ := hz
  have hs : s ∈ D.frozen A (D.lgv z) := by
    rw [hzx]; exact mem_frozen_of_zero hsz _ ⟨x, hx, rfl⟩
  have hz's : z' s = 0 := by
    have := hz'.2 s hs
    rw [this, hzx]; simp only [lgv, hsz x hx, D.lg_zero]
  refine ⟨(lgv_normz z' hz's).trans hz'.1, fun j hj => ?_⟩
  simp only [normz]
  by_cases hjs : j = s
  · subst hjs; rw [Function.update_self, ← hz'.2 j hj, hz's]
  rw [Function.update_of_ne hjs]
  by_cases hji : j = i
  · exact absurd (hji ▸ hj) hi
  · rw [Function.update_of_ne hji]; exact hz'.2 j hj

/-- A corrected component satisfies the geometric conditions of Definition 3.2. -/
theorem geoComp_corrComp {X : Set (Fin N → M)} {i s : Fin N} {L : Set (Fin N → M)}
    {F : (Fin N → M) → M} (hsi : s ≠ i) (hsz : ∀ z ∈ X, z s = 0) :
    D.GeoComp X (D.corrComp X i s L F) where
  slot_ne := hsi
  slot_zero := hsz
  locus_sat := by
    rintro z ⟨hzL, hcond⟩ hzH z' hz'
    obtain ⟨hsub, hnf, hfoc⟩ := hcond hzH
    have hz'H : z' ∈ D.rvHull X := hullPolydisc_subset_rvHull hzH hz'
    have he : D.hullPolydisc X z' = D.hullPolydisc X z := hullPolydisc_congr X hz'.1
    refine ⟨hsub hz', fun _ => ?_⟩
    rw [he, hz'.1]
    exact ⟨hsub, hnf, hfoc⟩
  not_frozen := fun z hz hzH => ((hz.2 hzH).2.1)
  focus_dep := fun z z' h hl => congrArg F (normz_eq_of_agree h hl)
  focus_mem := fun z hz hzH => (hz.2 hzH).2.2 z (mem_hullPolydisc_of_mem_rvHull hzH)

/-- If the raw data come from a component valid on `X`, the correction changes nothing on `X`. -/
theorem compFun_corrComp_eqOn {X : Set (Fin N → M)} {c : SComp M N} (hc : D.GeoComp X c)
    {L : Set (Fin N → M)} {F : (Fin N → M) → M}
    (hL : ∀ z ∈ D.rvHull X, z ∈ L ↔ z ∈ c.locus)
    (hF : ∀ z ∈ D.rvHull X, z ∈ c.locus → F z = c.focus z) :
    Set.EqOn (D.compFun (D.corrComp X c.coord c.slot L F)) (D.compFun c) X := by
  intro z hz
  have hzH := D.subset_rvHull X hz
  -- the corrected locus agrees with `c.locus` on the hull
  have hloc : ∀ y ∈ D.rvHull X, y ∈ (D.corrComp X c.coord c.slot L F).locus ↔ y ∈ c.locus := by
    intro y hyH
    constructor
    · rintro ⟨hyL, -⟩; exact (hL y hyH).mp hyL
    · intro hyc
      refine ⟨(hL y hyH).mpr hyc, fun _ => ⟨fun y' hy' => ?_, hc.not_frozen y hyc hyH,
        fun y' hy' => ?_⟩⟩
      · exact (hL y' (hullPolydisc_subset_rvHull hyH hy')).mpr (hc.locus_sat y hyc hyH hy')
      · have hn := normz_mem_hullPolydisc (i := c.coord) hc.slot_zero hyH hy'
          (hc.not_frozen y hyc hyH)
        have hnH := hullPolydisc_subset_rvHull hyH hn
        have hnc : D.normz c.coord c.slot y' ∈ c.locus := hc.locus_sat y hyc hyH hn
        rw [hF _ hnH hnc]
        have hy'H := hullPolydisc_subset_rvHull hyH hy'
        have hy'c : y' ∈ c.locus := hc.locus_sat y hyc hyH hy'
        have hdep : c.focus (D.normz c.coord c.slot y') = c.focus y' :=
          hc.focus_dep _ y' (fun j hj hs => by
            simp only [normz, Function.update_of_ne hs, Function.update_of_ne hj])
            (by simp only [normz, Function.update_of_ne hc.slot_ne.symm, Function.update_self,
              lg_lg])
        rw [hdep]
        exact hc.focus_mem y' hy'c hy'H
  have hfoc : ∀ y ∈ X, y ∈ c.locus →
      (D.corrComp X c.coord c.slot L F).focus y = c.focus y := by
    intro y hy hyc
    have hyH := D.subset_rvHull X hy
    show F (D.normz c.coord c.slot y) = c.focus y
    have hn := normz_mem_hullPolydisc (i := c.coord) hc.slot_zero hyH
      (mem_hullPolydisc_of_mem_rvHull hyH) (hc.not_frozen y hyc hyH)
    have hnH := hullPolydisc_subset_rvHull hyH hn
    have hnc : D.normz c.coord c.slot y ∈ c.locus :=
      hc.locus_sat y hyc hyH hn
    rw [hF _ hnH hnc]
    exact hc.focus_dep _ y (fun j hj hs => by
      simp only [normz, Function.update_of_ne hs, Function.update_of_ne hj])
      (by simp only [normz, Function.update_of_ne hc.slot_ne.symm, Function.update_self, lg_lg])
  funext j
  simp only [compFun, corrComp]
  by_cases hzc : z ∈ c.locus
  · have hz' : z ∈ (D.corrComp X c.coord c.slot L F).locus := (hloc z hzH).mpr hzc
    have := hfoc z hz hzc
    simp only [corrComp] at hz' this
    simp only [hz', hzc, ↓reduceIte, this]
  · have hz' : z ∉ (D.corrComp X c.coord c.slot L F).locus := fun h => hzc ((hloc z hzH).mp h)
    simp only [corrComp] at hz'
    simp only [hz', hzc, ↓reduceIte]

/-- A corrected component does not change the zero coordinates of `X` other than its slot. -/
theorem compFun_corrComp_zero {X : Set (Fin N → M)} {i s : Fin N} {L : Set (Fin N → M)}
    {F : (Fin N → M) → M} {q : Fin N} (hq : ∀ z ∈ X, z q = 0) (hqs : q ≠ s) :
    ∀ z ∈ D.compFun (D.corrComp X i s L F) '' X, z q = 0 := by
  rintro _ ⟨z, hz, rfl⟩
  by_cases hqi : q = i
  · subst hqi
    have hnot : z ∉ (D.corrComp X q s L F).locus := by
      rintro ⟨-, hcond⟩
      exact (hcond (D.subset_rvHull X hz)).2.1
        (mem_frozen_of_zero hq _ ⟨z, hz, rfl⟩)
    exact (compFun_coord_of_not_mem (D := D) (D.corrComp X q s L F) hqs.symm hnot).trans
      (hq z hz)
  · rw [compFun_of_ne _ z hqi hqs]
    exact hq z hz

/-- A corrected chain satisfies the geometric conditions of Definition 3.2, if the slots are
distinct zero coordinates of `X`, each distinct from its targeted coordinate. -/
theorem geoValid_corrChain {X : Set (Fin N → M)} {rs : List (RawComp M N)}
    (hnd : (rs.map RawComp.slot).Nodup) (hsi : ∀ r ∈ rs, r.slot ≠ r.coord)
    (hz : ∀ r ∈ rs, ∀ z ∈ X, z r.slot = 0) : D.GeoValid X (D.corrChain X rs) := by
  induction rs generalizing X with
  | nil => trivial
  | cons r rs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    refine ⟨geoComp_corrComp (hsi r (List.mem_cons_self ..)) (hz r (List.mem_cons_self ..)),
      ih hnd.2 (fun r' hr' => hsi r' (List.mem_cons_of_mem _ hr')) (fun r' hr' => ?_)⟩
    exact compFun_corrComp_zero (hz r' (List.mem_cons_of_mem _ hr'))
      (fun h => hnd.1 ⟨r', hr', h⟩)

end SignedValuedData

end PseudoExp.Section2
