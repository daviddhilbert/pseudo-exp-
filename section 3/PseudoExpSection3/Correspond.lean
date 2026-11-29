module

public import PseudoExpSection3.Correct

/-!
# Corrected chains on corresponding pieces

In the compactness arguments of Section 3 the same local special bijection is run in two places: on
one polydisc in a small ambient arity, and inside a chain built for all polydiscs, in a larger
ambient arity, where the points carry extra `KΔ`-coordinates (stored `lg`-data, slots of other
pieces). This file shows that corrected components built from corresponding raw data act the same
way on corresponding pieces.

* `FiberSat X X'`: `X' ⊆ X` is a union of fibers of `X` (points of `X` with the `lg`-data of a point
  of `X'` lie in `X'`). Hulls, frozen coordinates and polydiscs of the hull are then the same for
  `X` and `X'` on `X'` (`FiberSat.frozen_eq`, `FiberSat.hullPolydisc_eq`).
* `Corresp e X' Y'`: through the coordinate embedding `e`, `z ↦ z ∘ e` maps `X'` onto `Y'`, and the
  coordinates outside the range of `e` are `KΔ`-coordinates determined by the `lg`-data of `z ∘ e`.
* `Corresp.compFun_corrComp`: corrected components with corresponding raw data act the same.
-/

public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] {D : SignedValuedData M}

open Classical

/-! ### Unions of fibers -/

section FiberSat

variable {N : ℕ}

variable (D) in
/-- `X' ⊆ X` is a union of fibers of `X`. -/
@[expose] def FiberSat (X X' : Set (Fin N → M)) : Prop :=
  X' ⊆ X ∧ ∀ z ∈ X, ∀ x ∈ X', D.lgv z = D.lgv x → z ∈ X'

theorem FiberSat.frozen_eq {X X' : Set (Fin N → M)} (h : D.FiberSat X X') {x : Fin N → M}
    (hx : x ∈ X') : D.frozen X (D.lgv x) = D.frozen X' (D.lgv x) := by
  ext i
  exact ⟨fun hi y hy hyx => hi y (h.1 hy) hyx, fun hi y hy hyx => hi y (h.2 y hy x hx hyx) hyx⟩

theorem FiberSat.hullPolydisc_eq {X X' : Set (Fin N → M)} (h : D.FiberSat X X')
    {x z : Fin N → M} (hx : x ∈ X') (hz : D.lgv z = D.lgv x) :
    D.hullPolydisc X z = D.hullPolydisc X' z := by
  simp only [hullPolydisc, hz, h.frozen_eq hx]

theorem FiberSat.mem_rvHull_iff {X X' : Set (Fin N → M)} (h : D.FiberSat X X')
    {x z : Fin N → M} (hx : x ∈ X') (hz : D.lgv z = D.lgv x) :
    z ∈ D.rvHull X ↔ z ∈ D.rvHull X' := by
  constructor
  · rintro ⟨y, hy, hzy, hfr⟩
    have hyX' : y ∈ X' := h.2 y hy x hx (hzy.symm.trans hz)
    exact ⟨y, hyX', hzy, fun i hi => hfr i (by rwa [h.frozen_eq hyX'])⟩
  · rintro ⟨y, hy, hzy, hfr⟩
    exact ⟨y, h.1 hy, hzy, fun i hi => hfr i (by rwa [← h.frozen_eq hy])⟩

/-- A corrected component acts on a union of fibers as the component corrected against it. -/
theorem FiberSat.compFun_corrComp {X X' : Set (Fin N → M)} (h : D.FiberSat X X')
    (i s : Fin N) (Lr : Set (Fin N → M)) (F : (Fin N → M) → M) {z : Fin N → M} (hz : z ∈ X') :
    D.compFun (D.corrComp X i s Lr F) z = D.compFun (D.corrComp X' i s Lr F) z := by
  have hloc : z ∈ (D.corrComp X i s Lr F).locus ↔ z ∈ (D.corrComp X' i s Lr F).locus := by
    simp only [corrComp, Set.mem_ofPred_eq, h.mem_rvHull_iff hz rfl, h.hullPolydisc_eq hz rfl,
      h.frozen_eq hz]
  simp only [compFun]
  by_cases hzl : z ∈ (D.corrComp X i s Lr F).locus
  · have hzl' := hloc.mp hzl
    simp only [corrComp] at hzl hzl' ⊢
    simp only [hzl, hzl', ↓reduceIte]
  · have hzl' : z ∉ (D.corrComp X' i s Lr F).locus := fun h' => hzl (hloc.mpr h')
    simp only [corrComp] at hzl hzl' ⊢
    simp only [hzl, hzl', ↓reduceIte]

end FiberSat

/-! ### Corresponding pieces -/

section Corresp

variable {N₀ N : ℕ}

variable (D) in
/-- Through `e`, `X'` corresponds to `Y'`: `z ↦ z ∘ e` maps `X'` onto `Y'`, and the coordinates
outside the range of `e` are `KΔ`-coordinates determined by the `lg`-data of `z ∘ e`. -/
structure Corresp (e : Fin N₀ → Fin N) (X' : Set (Fin N → M)) (Y' : Set (Fin N₀ → M)) :
    Prop where
  inj : Function.Injective e
  maps : ∀ z ∈ X', z ∘ e ∈ Y'
  onto : ∀ y ∈ Y', ∃ z ∈ X', z ∘ e = y
  extra_kΔ : ∀ z ∈ X', ∀ q, q ∉ Set.range e → D.lg (z q) = z q
  extra_det : ∀ z ∈ X', ∀ z' ∈ X', D.lgv (z ∘ e) = D.lgv (z' ∘ e) →
    ∀ q, q ∉ Set.range e → z q = z' q

variable {e : Fin N₀ → Fin N} {X' : Set (Fin N → M)} {Y' : Set (Fin N₀ → M)}

theorem lgv_comp (e : Fin N₀ → Fin N) (z : Fin N → M) : D.lgv (z ∘ e) = D.lgv z ∘ e := rfl

theorem Corresp.lgv_eq_iff (h : D.Corresp e X' Y') {z z' : Fin N → M} (hz : z ∈ X')
    (hz' : z' ∈ X') : D.lgv z = D.lgv z' ↔ D.lgv (z ∘ e) = D.lgv (z' ∘ e) := by
  refine ⟨fun h' => by rw [lgv_comp, lgv_comp, h'], fun h' => ?_⟩
  funext q
  by_cases hq : q ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hq
    exact congrFun h' i
  · show D.lg (z q) = D.lg (z' q)
    rw [h.extra_det z hz z' hz' h' q hq]

theorem Corresp.frozen_iff (h : D.Corresp e X' Y') {x : Fin N → M} (hx : x ∈ X') (i : Fin N₀) :
    e i ∈ D.frozen X' (D.lgv x) ↔ i ∈ D.frozen Y' (D.lgv (x ∘ e)) := by
  constructor
  · intro hi y hy hyx
    obtain ⟨z, hz, rfl⟩ := h.onto y hy
    have hzx : D.lgv z = D.lgv x := (h.lgv_eq_iff hz hx).mpr hyx
    exact hi z hz hzx
  · intro hi z hz hzx
    exact hi (z ∘ e) (h.maps z hz) (by rw [lgv_comp, lgv_comp, hzx])

theorem Corresp.extra_frozen (h : D.Corresp e X' Y') {x : Fin N → M} (hx : x ∈ X') {q : Fin N}
    (hq : q ∉ Set.range e) : q ∈ D.frozen X' (D.lgv x) := by
  intro z hz hzx
  rw [h.extra_det z hz x hx (by rw [lgv_comp, lgv_comp, hzx]) q hq]
  show x q = D.lg (x q)
  exact (h.extra_kΔ x hx q hq).symm

/-- Polydiscs of the hull correspond. -/
theorem Corresp.mem_hullPolydisc_iff (h : D.Corresp e X' Y') {x : Fin N → M} (hx : x ∈ X')
    (z : Fin N → M) : z ∈ D.hullPolydisc X' x ↔
      z ∘ e ∈ D.hullPolydisc Y' (x ∘ e) ∧ ∀ q, q ∉ Set.range e → z q = x q := by
  constructor
  · rintro ⟨hzl, hfr⟩
    refine ⟨⟨by rw [lgv_comp, lgv_comp, hzl], fun i hi => ?_⟩, fun q hq => ?_⟩
    · exact hfr (e i) ((h.frozen_iff hx i).mpr hi)
    · rw [hfr q (h.extra_frozen hx hq)]
      exact (h.extra_kΔ x hx q hq)
  · rintro ⟨⟨hzl, hfr⟩, hext⟩
    refine ⟨funext fun q => ?_, fun q hq => ?_⟩
    · by_cases hqe : q ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hqe
        exact congrFun hzl i
      · show D.lg (z q) = D.lg (x q)
        rw [hext q hqe]
    · by_cases hqe : q ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hqe
        exact hfr i ((h.frozen_iff hx i).mp hq)
      · rw [hext q hqe]
        exact (h.extra_kΔ x hx q hqe).symm

/-- Raw data corresponding through `e`. -/
structure RawCorresp (e : Fin N₀ → Fin N) (X' : Set (Fin N → M)) (r' : RawComp M N)
    (r : RawComp M N₀) : Prop where
  coord : r'.coord = e r.coord
  slot : r'.slot = e r.slot
  locus : ∀ z ∈ D.rvHull X', z ∈ r'.locus ↔ z ∘ e ∈ r.locus
  focus : ∀ z ∈ D.rvHull X', r'.focus z = r.focus (z ∘ e)

theorem normz_comp (he : Function.Injective e) (i s : Fin N₀) (z : Fin N → M) :
    D.normz (e i) (e s) z ∘ e = D.normz i s (z ∘ e) := by
  funext j
  simp only [Function.comp_apply, normz]
  by_cases hjs : j = s
  · subst hjs; simp
  rw [Function.update_of_ne (fun h' => hjs (he h')), Function.update_of_ne hjs]
  by_cases hji : j = i
  · subst hji; simp
  · rw [Function.update_of_ne (fun h' => hji (he h')), Function.update_of_ne hji]
    rfl

theorem normz_extra (i s : Fin N) {q : Fin N} (hqi : q ≠ i) (hqs : q ≠ s) (z : Fin N → M) :
    D.normz i s z q = z q := by
  simp [normz, Function.update_of_ne hqi, Function.update_of_ne hqs]

/-- The point with `e`-part `y` and the other coordinates of `z`. -/
@[expose] noncomputable def extendPt (e : Fin N₀ → Fin N) (y : Fin N₀ → M) (z : Fin N → M) :
    Fin N → M := Function.extend e y z

theorem extendPt_comp (he : Function.Injective e) (y : Fin N₀ → M) (z : Fin N → M) :
    extendPt e y z ∘ e = y := by
  funext i; exact he.extend_apply y z i

theorem extendPt_extra (y : Fin N₀ → M) (z : Fin N → M) {q : Fin N} (hq : q ∉ Set.range e) :
    extendPt e y z q = z q :=
  Function.extend_apply' y z q (fun ⟨i, hi⟩ => hq ⟨i, hi⟩)

/-- Lifting a point of a polydisc of the hull of `Y'`. -/
theorem Corresp.extendPt_mem (h : D.Corresp e X' Y') {x : Fin N → M} (hx : x ∈ X')
    {y : Fin N₀ → M} (hy : y ∈ D.hullPolydisc Y' (x ∘ e)) :
    extendPt e y x ∈ D.hullPolydisc X' x :=
  (h.mem_hullPolydisc_iff hx _).mpr ⟨by rwa [extendPt_comp h.inj], fun q hq => extendPt_extra y x hq⟩

/-- **Corrected components with corresponding raw data act the same on corresponding pieces.** -/
theorem Corresp.compFun_corrComp (h : D.Corresp e X' Y') {r' : RawComp M N} {r : RawComp M N₀}
    (hr : D.RawCorresp e X' r' r) (hs' : ∀ z ∈ X', z r'.slot = 0) (hs : ∀ y ∈ Y', y r.slot = 0)
    (hsi : r.slot ≠ r.coord) {z : Fin N → M} (hz : z ∈ X') :
    D.compFun (D.corrComp X' r'.coord r'.slot r'.locus r'.focus) z ∘ e =
      D.compFun (D.corrComp Y' r.coord r.slot r.locus r.focus) (z ∘ e) ∧
    ∀ q, q ∉ Set.range e → D.compFun (D.corrComp X' r'.coord r'.slot r'.locus r'.focus) z q = z q := by
  set c' := D.corrComp X' r'.coord r'.slot r'.locus r'.focus
  set c := D.corrComp Y' r.coord r.slot r.locus r.focus
  have hzH : z ∈ D.rvHull X' := D.subset_rvHull X' hz
  have hyH : z ∘ e ∈ D.rvHull Y' := D.subset_rvHull Y' (h.maps z hz)
  have hfr : r'.coord ∈ D.frozen X' (D.lgv z) ↔ r.coord ∈ D.frozen Y' (D.lgv (z ∘ e)) := by
    rw [hr.coord]; exact h.frozen_iff hz r.coord
  -- the normalized points stay in the hull, when the coordinate is not frozen
  have hnorm : ∀ z' ∈ D.hullPolydisc X' z, r'.coord ∉ D.frozen X' (D.lgv z) →
      D.normz r'.coord r'.slot z' ∈ D.rvHull X' := fun z' hz' hnf =>
    hullPolydisc_subset_rvHull hzH (normz_mem_hullPolydisc hs' hzH hz' hnf)
  have hfoc : ∀ z' ∈ D.hullPolydisc X' z, r'.coord ∉ D.frozen X' (D.lgv z) →
      r'.focus (D.normz r'.coord r'.slot z') = r.focus (D.normz r.coord r.slot (z' ∘ e)) := by
    intro z' hz' hnf
    rw [hr.focus _ (hnorm z' hz' hnf), hr.coord, hr.slot, normz_comp h.inj]
  have hloc : z ∈ c'.locus ↔ z ∘ e ∈ c.locus := by
    simp only [c', c, corrComp, Set.mem_ofPred_eq]
    rw [← hr.locus z hzH]
    refine and_congr_right fun _ => ?_
    simp only [hzH, hyH, true_imp_iff]
    by_cases hnf : r'.coord ∈ D.frozen X' (D.lgv z)
    · simp only [hnf, not_true_eq_false, false_and, and_false, (hfr.mp hnf)]
    · have hnf' : r.coord ∉ D.frozen Y' (D.lgv (z ∘ e)) := fun h' => hnf (hfr.mpr h')
      simp only [hnf, hnf', not_false_eq_true, true_and]
      constructor
      · rintro ⟨hsub, hfm⟩
        refine ⟨fun y hy => ?_, fun y hy => ?_⟩
        · have hl := h.extendPt_mem hz hy
          have := (hr.locus _ (hullPolydisc_subset_rvHull hzH hl)).mp (hsub hl)
          rwa [extendPt_comp h.inj] at this
        · have hl := h.extendPt_mem hz hy
          have := hfm _ hl
          rw [hfoc _ hl hnf, extendPt_comp h.inj, hr.coord] at this
          rwa [show extendPt e y z (e r.coord) = y r.coord from by
            rw [← Function.comp_apply (f := extendPt e y z), extendPt_comp h.inj]] at this
      · rintro ⟨hsub, hfm⟩
        refine ⟨fun z' hz' => ?_, fun z' hz' => ?_⟩
        · have hc := (h.mem_hullPolydisc_iff hz z').mp hz'
          exact (hr.locus _ (hullPolydisc_subset_rvHull hzH hz')).mpr (hsub hc.1)
        · have hc := (h.mem_hullPolydisc_iff hz z').mp hz'
          rw [hfoc _ hz' hnf, hr.coord]
          exact hfm _ hc.1
  refine ⟨funext fun j => ?_, fun q hq => ?_⟩
  · simp only [Function.comp_apply]
    by_cases hjs : j = r.slot
    · rw [hjs]
      have e1 : e r.slot = c'.slot := by simp [c', corrComp, hr.slot]
      have e2 : D.compFun c (z ∘ e) r.slot = D.lg ((z ∘ e) c.coord) := compFun_slot c (z ∘ e)
      rw [e1, compFun_slot, e2]
      simp [c', c, corrComp, hr.coord]
    have hjs' : e j ≠ c'.slot := by
      simp only [c', corrComp, hr.slot]; exact fun h' => hjs (h.inj h')
    by_cases hjc : j = r.coord
    · rw [hjc]
      have e1 : e r.coord = c'.coord := by simp [c', corrComp, hr.coord]
      have hsl : c'.slot ≠ c'.coord := by
        simp only [c', corrComp, hr.slot, hr.coord]; exact fun h' => hsi (h.inj h')
      have e2 : D.compFun c (z ∘ e) r.coord =
          if z ∘ e ∈ c.locus then (z ∘ e) c.coord - c.focus (z ∘ e) else (z ∘ e) c.coord :=
        compFun_coord c hsi (z ∘ e)
      rw [e1, compFun_coord c' hsl, e2]
      by_cases hin : z ∘ e ∈ c.locus
      · have hin' := hloc.mpr hin
        simp only [hin, hin', ↓reduceIte]
        have hnf : r'.coord ∉ D.frozen X' (D.lgv z) := (hin'.2 hzH).2.1
        simp only [c', c, corrComp]
        rw [hfoc z (mem_hullPolydisc_of_mem_rvHull hzH) hnf, hr.coord]
        rfl
      · have hin' : z ∉ c'.locus := fun h' => hin (hloc.mp h')
        simp only [hin, hin', ↓reduceIte]
        simp only [c', c, corrComp, hr.coord]
        rfl
    · have hjc' : e j ≠ c'.coord := by
        simp only [c', corrComp, hr.coord]; exact fun h' => hjc (h.inj h')
      rw [compFun_of_ne c' z hjc' hjs', compFun_of_ne c (z ∘ e) hjc hjs]
      rfl
  · have hqc : q ≠ c'.coord := by
      simp only [c', corrComp, hr.coord]; exact fun h' => hq ⟨_, h'.symm⟩
    have hqs : q ≠ c'.slot := by
      simp only [c', corrComp, hr.slot]; exact fun h' => hq ⟨_, h'.symm⟩
    exact compFun_of_ne c' z hqc hqs

/-- The correspondence passes to the images. -/
theorem Corresp.image_corrComp (h : D.Corresp e X' Y') {r' : RawComp M N} {r : RawComp M N₀}
    (hr : D.RawCorresp e X' r' r) (hs' : ∀ z ∈ X', z r'.slot = 0) (hs : ∀ y ∈ Y', y r.slot = 0)
    (hsi : r.slot ≠ r.coord) :
    D.Corresp e (D.compFun (D.corrComp X' r'.coord r'.slot r'.locus r'.focus) '' X')
      (D.compFun (D.corrComp Y' r.coord r.slot r.locus r.focus) '' Y') where
  inj := h.inj
  maps := by
    rintro _ ⟨z, hz, rfl⟩
    rw [(h.compFun_corrComp hr hs' hs hsi hz).1]
    exact Set.mem_image_of_mem _ (h.maps z hz)
  onto := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := h.onto y hy
    exact ⟨_, Set.mem_image_of_mem _ hz, (h.compFun_corrComp hr hs' hs hsi hz).1⟩
  extra_kΔ := by
    rintro _ ⟨z, hz, rfl⟩ q hq
    rw [(h.compFun_corrComp hr hs' hs hsi hz).2 q hq]
    exact h.extra_kΔ z hz q hq
  extra_det := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ hl q hq
    rw [(h.compFun_corrComp hr hs' hs hsi hz).2 q hq, (h.compFun_corrComp hr hs' hs hsi hz').2 q hq]
    refine h.extra_det z hz z' hz' ?_ q hq
    rw [(h.compFun_corrComp hr hs' hs hsi hz).1, (h.compFun_corrComp hr hs' hs hsi hz').1] at hl
    exact (geoComp_corrComp hsi hs).lgv_eq_of_lgv_compFun_eq (h.maps z hz) (h.maps z' hz') hl

end Corresp

end SignedValuedData

end PseudoExp.Section2
