module

public import PseudoExpSection3.Definability

/-!
# Definition 3.2: special bijections

A component of a special bijection moves one coordinate by a centripetal transformation on its
locus and then regularizes (Convention 3.1). Regularization appends `lg` of the moved coordinate.
To compose, restrict and glue special bijections without changing arities, a component works in a
fixed ambient arity `N` and writes `lg` of the moved coordinate into a designated coordinate, its
slot, which is `0` on the current set. A special bijection of length `ℓ` on `A ⊆ VF^n` in the sense
of the paper is a chain on `A × {0}^ℓ ⊆ VF^{n+ℓ}` whose slots are `n, n+1, …, n+ℓ-1` in this order:
the same map as appending (`AppendForm`, in `Cited`). Slot coordinates are `0` before they are
written and in `KΔ` afterwards, so they are frozen in every polydisc and are never moved.

* `SComp`: the data of a component: the targeted coordinate, the slot, the locus, the focus.
* `compFun`: `z ↦ z` with `z_i` replaced by `z_i - λ(z)` on the locus, and `lg(z_i)` written into
  the slot.
* `GeoComp A c`: the geometric conditions of Definition 3.2 on `A`. The locus of the paper is
  `c.locus ∩ RVH(A)` (the field `locus` may contain other points, which play no role on `A`); it is
  a union of polydiscs of `RVH(A)` in which the targeted coordinate is not frozen. The focus
  depends only on the other coordinates and on `lg` of the targeted one, and lies in the same
  `rv`-fiber.
* Definition 3.2 quantifies over the `RV`-polydiscs `𝔭 ⊆ RVH(A)`. This is read as: over the
  polydiscs *of* `RVH(A)`, its traces on the `rv`-fibers (`hullPolydisc A z`, `z ∈ RVH(A)`). Over every `RV`-polydisc
  contained in `RVH(A)`, a point of `A` whose targeted coordinate lies in `KΔ` would sit in one in
  which that coordinate is frozen, and no component could act on its trace; see the README.
* `IsComp S A c`: in addition, the locus and the focus are definable over `S`, and on each polydisc
  `𝔭` of the locus the component agrees on `𝔭 ∩ A` with a centripetal transformation on all of `𝔭`
  whose focus is `L_TRV`-definable over `S ∪ KΔ(𝔭)`.
* `Valid S A cs`: `cs` is a chain of components, each valid on the image of `A` under the previous
  ones.

Remark 3.3, first sentence: the image of an `RV`-pullback is an `RV`-pullback
(`GeoComp.isRVPullback_image`, `GeoValid.isRVPullback_image`).
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u

/-- The data of a component of a special bijection, in the ambient arity `N`. -/
structure SComp (M : Type*) (N : ℕ) where
  /-- The targeted coordinate. -/
  coord : Fin N
  /-- The coordinate that receives `lg` of the targeted coordinate (regularization). -/
  slot : Fin N
  /-- The locus. -/
  locus : Set (Fin N → M)
  /-- The focus map. -/
  focus : (Fin N → M) → M

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] (D : SignedValuedData M)
  {N : ℕ}

open Classical

/-- The map of a component: the centripetal transformation on the locus, the identity elsewhere,
followed by regularization into the slot. -/
@[expose] noncomputable def compFun (c : SComp M N) (z : Fin N → M) : Fin N → M :=
  Function.update
    (Function.update z c.coord (if z ∈ c.locus then z c.coord - c.focus z else z c.coord))
    c.slot (D.lg (z c.coord))

/-- The map of a chain of components, applied from the head of the list. -/
@[expose] noncomputable def chainFun : List (SComp M N) → (Fin N → M) → (Fin N → M)
  | [], z => z
  | c :: cs, z => chainFun cs (compFun D c z)

/-- The geometric conditions of Definition 3.2 for a component on `A`. -/
structure GeoComp (A : Set (Fin N → M)) (c : SComp M N) : Prop where
  slot_ne : c.slot ≠ c.coord
  slot_zero : ∀ z ∈ A, z c.slot = 0
  locus_sat : ∀ z ∈ c.locus, z ∈ D.rvHull A → D.hullPolydisc A z ⊆ c.locus
  not_frozen : ∀ z ∈ c.locus, z ∈ D.rvHull A → c.coord ∉ D.frozen A (D.lgv z)
  focus_dep : ∀ z z' : Fin N → M, (∀ j, j ≠ c.coord → j ≠ c.slot → z j = z' j) →
    D.lg (z c.coord) = D.lg (z' c.coord) → c.focus z = c.focus z'
  focus_mem : ∀ z ∈ c.locus, z ∈ D.rvHull A → D.lg (c.focus z) = D.lg (z c.coord)

variable {D}

/-! ### The map of a component -/

section CompFun

variable (c : SComp M N)

theorem compFun_slot (z : Fin N → M) : D.compFun c z c.slot = D.lg (z c.coord) := by
  simp [compFun]

theorem compFun_coord (hc : c.slot ≠ c.coord) (z : Fin N → M) :
    D.compFun c z c.coord = if z ∈ c.locus then z c.coord - c.focus z else z c.coord := by
  simp [compFun, Function.update_of_ne hc.symm]

theorem compFun_of_ne (z : Fin N → M) {j : Fin N} (hj : j ≠ c.coord) (hs : j ≠ c.slot) :
    D.compFun c z j = z j := by
  simp [compFun, Function.update_of_ne hj, Function.update_of_ne hs]

theorem compFun_coord_of_mem (hc : c.slot ≠ c.coord) {z : Fin N → M} (hz : z ∈ c.locus) :
    D.compFun c z c.coord = z c.coord - c.focus z := by
  simp only [compFun_coord c hc, hz, ↓reduceIte]

theorem compFun_coord_of_not_mem (hc : c.slot ≠ c.coord) {z : Fin N → M} (hz : z ∉ c.locus) :
    D.compFun c z c.coord = z c.coord := by
  simp only [compFun_coord c hc, hz, ↓reduceIte]

end CompFun

/-! ### `lg` and the size of the moved coordinate -/

theorem abs_vv_lg (x : M) : |D.vv (D.lg x)| = |D.vv x| := by
  by_cases hx : x = 0
  · rw [hx, D.lg_zero]
  · have h := D.abs_vv_lg_div_sub_one_lt hx
    have hv : D.vv (D.lg x / x) = 1 := D.abs_vv_lt_of_one_add h
    rw [D.vv_div hx] at hv
    have hvx : D.vv x ≠ 0 := D.vv_ne_zero x hx
    have : D.vv (D.lg x) = D.vv x := by
      field_simp at hv
      exact hv
    rw [this]

theorem abs_vv_eq_of_lg_eq {x y : M} (h : D.lg x = D.lg y) : |D.vv x| = |D.vv y| := by
  rw [← abs_vv_lg, h, abs_vv_lg]

/-- After a centripetal transformation, the moved coordinate is strictly smaller than before. -/
theorem abs_vv_sub_focus_lt {x l : M} (hx : x ≠ 0) (h : D.lg l = D.lg x) :
    |D.vv (x - l)| < |D.vv x| := by
  have := (D.lg_eq_lg_iff hx).mp h
  rwa [show l - x = -(x - l) by ring, D.vv_neg, abs_neg] at this

/-- An element strictly smaller than `x` does not have the same `lg` as `x`. -/
theorem lg_ne_of_abs_vv_lt {x u : M} (h : |D.vv u| < |D.vv x|) : D.lg u ≠ D.lg x := by
  intro e
  have := abs_vv_eq_of_lg_eq e
  exact absurd this (ne_of_lt h)

/-! ### Recovering the `lg`-data -/

section Recover

variable {A : Set (Fin N → M)} {c : SComp M N}

/-- The `lg`-data of the image determine the `lg`-data of the point (on `A`, where the slot is
`0`). -/
theorem GeoComp.lgv_eq_of_lgv_compFun_eq (hc : D.GeoComp A c) {z z' : Fin N → M} (hz : z ∈ A)
    (hz' : z' ∈ A) (h : D.lgv (D.compFun c z) = D.lgv (D.compFun c z')) : D.lgv z = D.lgv z' := by
  funext j
  simp only [lgv]
  by_cases hjs : j = c.slot
  · rw [hjs, hc.slot_zero z hz, hc.slot_zero z' hz']
  by_cases hjc : j = c.coord
  · have := congrFun h c.slot
    simp only [lgv, compFun_slot, lg_lg] at this
    rw [hjc]
    exact this
  · have := congrFun h j
    simp only [lgv, compFun_of_ne c _ hjc hjs] at this
    exact this

/-- A point of the hull with the `lg`-data of a point of the locus lies in the locus. -/
theorem GeoComp.mem_locus_of_lgv_eq (hc : D.GeoComp A c) {z z' : Fin N → M} (hz : z ∈ c.locus)
    (hzH : z ∈ D.rvHull A) (hz' : z' ∈ D.rvHull A) (h : D.lgv z' = D.lgv z) : z' ∈ c.locus := by
  apply hc.locus_sat z hz hzH
  obtain ⟨x, hx, hzx, hfr⟩ := hzH
  obtain ⟨x', hx', hzx', hfr'⟩ := hz'
  refine ⟨h, fun i hi => ?_⟩
  have e : D.lgv x' = D.lgv z := hzx'.symm.trans h
  rw [← e]
  exact hfr' i (e ▸ hi)

/-- A component is injective on `A`. -/
theorem GeoComp.injOn (hc : D.GeoComp A c) : Set.InjOn (D.compFun c) A := by
  intro z hz z' hz' h
  have hl : D.lgv z = D.lgv z' := hc.lgv_eq_of_lgv_compFun_eq hz hz' (congrArg D.lgv h)
  have hother : ∀ j, j ≠ c.coord → j ≠ c.slot → z j = z' j := by
    intro j hj hs
    have := congrFun h j
    rwa [compFun_of_ne c _ hj hs, compFun_of_ne c _ hj hs] at this
  have hlc : D.lg (z c.coord) = D.lg (z' c.coord) := congrFun hl c.coord
  have hfoc : c.focus z = c.focus z' := hc.focus_dep z z' hother hlc
  have hcoord := congrFun h c.coord
  funext j
  by_cases hjs : j = c.slot
  · rw [hjs, hc.slot_zero z hz, hc.slot_zero z' hz']
  by_cases hjc : j = c.coord
  · subst hjc
    rw [compFun_coord c hc.slot_ne, compFun_coord c hc.slot_ne] at hcoord
    by_cases hzC : z ∈ c.locus
    · have hz'C : z' ∈ c.locus :=
        hc.mem_locus_of_lgv_eq hzC (D.subset_rvHull A hz) (D.subset_rvHull A hz') hl.symm
      simp only [hzC, hz'C, ↓reduceIte, hfoc] at hcoord
      linarith
    · have hz'C : z' ∉ c.locus := fun h' =>
        hzC (hc.mem_locus_of_lgv_eq h' (D.subset_rvHull A hz') (D.subset_rvHull A hz) hl)
      simpa only [hzC, hz'C, ↓reduceIte] using hcoord
  · exact hother j hjc hjs

end Recover

/-! ### The image of an `RV`-pullback (Remark 3.3, first sentence) -/

section Image

variable {A : Set (Fin N → M)} {c : SComp M N}

/-- The `lg`-data of the image of a point of the locus. -/
theorem lgv_compFun_of_mem (hc : D.GeoComp A c) {z : Fin N → M} (hz : z ∈ c.locus) :
    D.lgv (D.compFun c z) = Function.update (Function.update (D.lgv z) c.coord
      (D.lg (z c.coord - c.focus z))) c.slot (D.lg (z c.coord)) := by
  funext j
  simp only [lgv]
  by_cases hjs : j = c.slot
  · subst hjs
    rw [compFun_slot, Function.update_self, lg_lg]
  rw [Function.update_of_ne hjs]
  by_cases hjc : j = c.coord
  · subst hjc
    rw [compFun_coord_of_mem c hc.slot_ne hz, Function.update_self]
  · rw [Function.update_of_ne hjc, compFun_of_ne c _ hjc hjs]; rfl

/-- The `lg`-data of the image of a point outside the locus. -/
theorem lgv_compFun_of_not_mem (hc : D.GeoComp A c) {z : Fin N → M} (hz : z ∉ c.locus) :
    D.lgv (D.compFun c z) = Function.update (D.lgv z) c.slot (D.lg (z c.coord)) := by
  funext j
  simp only [lgv]
  by_cases hjs : j = c.slot
  · subst hjs
    rw [compFun_slot, Function.update_self, lg_lg]
  rw [Function.update_of_ne hjs]
  by_cases hjc : j = c.coord
  · subst hjc
    rw [compFun_coord_of_not_mem c hc.slot_ne hz]; rfl
  · rw [compFun_of_ne c _ hjc hjs]; rfl

/-- Points of `A` whose images have the same `lg`-data lie in the same polydisc of `A`, and
both or neither lie in the locus. -/
theorem GeoComp.same_fiber (hc : D.GeoComp A c) {z z' : Fin N → M} (hz : z ∈ A) (hz' : z' ∈ A)
    (h : D.lgv (D.compFun c z') = D.lgv (D.compFun c z)) :
    D.lgv z' = D.lgv z ∧ (z' ∈ c.locus ↔ z ∈ c.locus) := by
  have hl := hc.lgv_eq_of_lgv_compFun_eq hz' hz h
  refine ⟨hl, fun h' => hc.mem_locus_of_lgv_eq h' (D.subset_rvHull A hz') (D.subset_rvHull A hz) hl.symm,
    fun h' => hc.mem_locus_of_lgv_eq h' (D.subset_rvHull A hz) (D.subset_rvHull A hz') hl⟩

/-- The targeted coordinate of a point of the locus is not `0`. -/
theorem GeoComp.coord_ne_zero (hc : D.GeoComp A c) {z : Fin N → M} (hz : z ∈ c.locus)
    (hzH : z ∈ D.rvHull A) :
    z c.coord ≠ 0 := by
  intro h0
  apply hc.not_frozen z hz hzH
  intro y _ hyz
  have h1 : D.lg (y c.coord) = D.lg (z c.coord) := congrFun hyz c.coord
  rw [h0, D.lg_zero] at h1
  have hy0 : y c.coord = 0 := D.lg_eq_zero_iff.mp h1
  simp only [lgv, h0, D.lg_zero, hy0]

/-- On the image, the value of a coordinate in `KΔ` is its `lg`. -/
theorem lg_compFun_slot (c : SComp M N) (z : Fin N → M) :
    D.lg (D.compFun c z c.slot) = D.compFun c z c.slot := by
  rw [compFun_slot, lg_lg]

/-- **Remark 3.3, first sentence (one component).** The image of an `RV`-pullback under a
component is an `RV`-pullback. -/
theorem GeoComp.isRVPullback_image (hc : D.GeoComp A c) (hA : D.IsRVPullback A) :
    D.IsRVPullback (D.compFun c '' A) := by
  classical
  rintro y ⟨z, hz, rfl⟩
  have hfibA := hA.lgFiber_eq hz
  have hzs : z c.slot = 0 := hc.slot_zero z hz
  -- a point with the `lg`-data of `z` and the frozen coordinates of `z` lies in `A`
  have memA : ∀ x : Fin N → M, D.lgv x = D.lgv z → (∀ j ∈ D.frozen A (D.lgv z), x j = D.lgv z j) →
      x ∈ A := by
    intro x hx hfr
    have : x ∈ D.lgFiber A (D.lgv z) := by rw [hfibA]; exact ⟨hx, hfr⟩
    exact this.1
  by_cases hzC : z ∈ c.locus
  · have hz0 : z c.coord ≠ 0 := hc.coord_ne_zero hzC (D.subset_rvHull A hz)
    refine ⟨{j | j ≠ c.coord ∧ j ∈ D.frozen A (D.lgv z)} ∪
      {j | j = c.coord ∧ D.lg (z c.coord - c.focus z) = 0} ∪ {c.slot}, ?_⟩
    ext y
    constructor
    · rintro ⟨⟨z', hz', rfl⟩, hy⟩
      obtain ⟨hl, hC⟩ := hc.same_fiber hz hz' hy
      have hz'C : z' ∈ c.locus := hC.mpr hzC
      refine ⟨hy, ?_⟩
      -- every frozen coordinate is equal to its `lg`
      suffices key : ∀ j, j ∈ ({j | j ≠ c.coord ∧ j ∈ D.frozen A (D.lgv z)} ∪
          {j | j = c.coord ∧ D.lg (z c.coord - c.focus z) = 0} ∪ {c.slot} : Set (Fin N)) →
          D.compFun c z' j = D.lg (D.compFun c z' j) by
        intro j hj
        rw [key j hj, ← hy]
        rfl
      rintro j ((⟨hjc, hjfr⟩ | ⟨rfl, hj0⟩) | hjs)
      · by_cases hjs : j = c.slot
        · subst hjs
          exact (lg_compFun_slot c z').symm
        · rw [compFun_of_ne c _ hjc hjs]
          have : z' j = D.lgv z j := hjfr z' hz' hl
          rw [this]
          exact (D.lg_lg _).symm
      · have hyc : D.lg (D.compFun c z' c.coord) = 0 := by
          have := congrFun hy c.coord
          simp only [lgv] at this
          rw [this, compFun_coord_of_mem c hc.slot_ne hzC, hj0]
        rw [hyc]
        exact D.lg_eq_zero_iff.mp hyc
      · rw [Set.mem_singleton_iff.mp hjs]
        exact (lg_compFun_slot c z').symm
    · rintro ⟨hy, hfr⟩
      -- the preimage point
      let z'' : Fin N → M := Function.update (Function.update y c.coord (z c.coord)) c.slot 0
      have hz''l : D.lgv z'' = D.lgv z := by
        funext j
        simp only [lgv, z'']
        by_cases hjs : j = c.slot
        · subst hjs; rw [Function.update_self, hzs]
        rw [Function.update_of_ne hjs]
        by_cases hjc : j = c.coord
        · subst hjc; rw [Function.update_self]
        rw [Function.update_of_ne hjc]
        have := congrFun hy j
        simp only [lgv] at this
        rw [this, compFun_of_ne c _ hjc hjs]
      have hz''fr : ∀ j ∈ D.frozen A (D.lgv z), z'' j = D.lgv z j := by
        intro j hj
        simp only [z'']
        by_cases hjs : j = c.slot
        · subst hjs; rw [Function.update_self, lgv, hzs, D.lg_zero]
        rw [Function.update_of_ne hjs]
        by_cases hjc : j = c.coord
        · exact absurd (hjc ▸ hj) (hc.not_frozen z hzC (D.subset_rvHull A hz))
        rw [Function.update_of_ne hjc, hfr j (Or.inl (Or.inl ⟨hjc, hj⟩))]
        simp only [lgv, compFun_of_ne c _ hjc hjs]
      have hz''A : z'' ∈ A := memA z'' hz''l hz''fr
      have hz''C : z'' ∈ c.locus := hc.mem_locus_of_lgv_eq hzC (D.subset_rvHull A hz) (D.subset_rvHull A hz''A) hz''l
      set μ := c.focus z'' with hμ
      have hμl : D.lg μ = D.lg (z c.coord) := by
        rw [hμ, hc.focus_mem z'' hz''C (D.subset_rvHull A hz''A)]
        simp only [z'', Function.update_of_ne hc.slot_ne.symm, Function.update_self]
      have hμ0 : μ ≠ 0 := by
        intro h0; rw [h0, D.lg_zero] at hμl; exact D.lg_ne_zero hz0 hμl.symm
      have hyc : |D.vv (y c.coord)| < |D.vv μ| := by
        have h1 := congrFun hy c.coord
        simp only [lgv] at h1
        rw [compFun_coord_of_mem c hc.slot_ne hzC] at h1
        rw [abs_vv_eq_of_lg_eq h1, abs_vv_eq_of_lg_eq hμl]
        exact abs_vv_sub_focus_lt hz0 (hc.focus_mem z hzC (D.subset_rvHull A hz))
      let z' : Fin N → M := Function.update z'' c.coord (y c.coord + μ)
      have hz'l : D.lgv z' = D.lgv z := by
        funext j
        simp only [lgv, z']
        by_cases hjc : j = c.coord
        · subst hjc
          rw [Function.update_self, (D.lg_add_eq_iff hμ0).mpr hyc, hμl]
        · rw [Function.update_of_ne hjc]
          exact congrFun hz''l j
      have hz'fr : ∀ j ∈ D.frozen A (D.lgv z), z' j = D.lgv z j := by
        intro j hj
        have hjc : j ≠ c.coord := fun e => hc.not_frozen z hzC (D.subset_rvHull A hz) (e ▸ hj)
        simp only [z', Function.update_of_ne hjc]
        exact hz''fr j hj
      have hz'A : z' ∈ A := memA z' hz'l hz'fr
      have hz'C : z' ∈ c.locus := hc.mem_locus_of_lgv_eq hzC (D.subset_rvHull A hz) (D.subset_rvHull A hz'A) hz'l
      have hfoc : c.focus z' = μ := by
        refine hc.focus_dep z' z'' (fun j hjc _ => ?_) ?_
        · simp only [z', Function.update_of_ne hjc]
        · rw [show D.lg (z' c.coord) = D.lgv z' c.coord from rfl, hz'l]
          simp only [lgv, z'', Function.update_of_ne hc.slot_ne.symm, Function.update_self]
      refine ⟨⟨z', hz'A, ?_⟩, hy⟩
      funext j
      by_cases hjs : j = c.slot
      · subst hjs
        rw [compFun_slot]
        rw [show D.lg (z' c.coord) = D.lgv z' c.coord from rfl, hz'l,
          hfr c.slot (Or.inr rfl)]
        simp only [lgv, compFun_slot, lg_lg]
      by_cases hjc : j = c.coord
      · subst hjc
        rw [compFun_coord_of_mem c hc.slot_ne hz'C, hfoc]
        simp only [z', Function.update_self]
        ring
      · rw [compFun_of_ne c _ hjc hjs]
        simp only [z', z'', Function.update_of_ne hjc, Function.update_of_ne hjs]
  · refine ⟨D.frozen A (D.lgv z) ∪ {c.slot}, ?_⟩
    ext y
    constructor
    · rintro ⟨⟨z', hz', rfl⟩, hy⟩
      obtain ⟨hl, hC⟩ := hc.same_fiber hz hz' hy
      have hz'C : z' ∉ c.locus := fun h => hzC (hC.mp h)
      refine ⟨hy, ?_⟩
      rintro j (hj | hjs)
      · by_cases hjs : j = c.slot
        · subst hjs
          rw [← hy]
          exact (lg_compFun_slot c z').symm
        · rw [← hy]
          simp only [lgv]
          have hval : D.compFun c z' j = z' j := by
            by_cases hjc : j = c.coord
            · subst hjc; exact compFun_coord_of_not_mem c hc.slot_ne hz'C
            · exact compFun_of_ne c _ hjc hjs
          rw [hval, hj z' hz' hl]
          exact (D.lg_lg _).symm
      · rw [Set.mem_singleton_iff.mp hjs, ← hy]
        exact (lg_compFun_slot c z').symm
    · rintro ⟨hy, hfr⟩
      let z' : Fin N → M := Function.update y c.slot 0
      have hval : ∀ j, j ≠ c.slot → D.lg (y j) = D.lg (z j) := by
        intro j hjs
        have := congrFun hy j
        simp only [lgv] at this
        rw [this]
        by_cases hjc : j = c.coord
        · subst hjc; rw [compFun_coord_of_not_mem c hc.slot_ne hzC]
        · rw [compFun_of_ne c _ hjc hjs]
      have hz'l : D.lgv z' = D.lgv z := by
        funext j
        simp only [lgv, z']
        by_cases hjs : j = c.slot
        · subst hjs; rw [Function.update_self, hzs]
        · rw [Function.update_of_ne hjs]; exact hval j hjs
      have hz'fr : ∀ j ∈ D.frozen A (D.lgv z), z' j = D.lgv z j := by
        intro j hj
        simp only [z']
        by_cases hjs : j = c.slot
        · subst hjs; rw [Function.update_self, lgv, hzs, D.lg_zero]
        · rw [Function.update_of_ne hjs, hfr j (Or.inl hj)]
          simp only [lgv]
          by_cases hjc : j = c.coord
          · subst hjc; rw [compFun_coord_of_not_mem c hc.slot_ne hzC]
          · rw [compFun_of_ne c _ hjc hjs]
      have hz'A : z' ∈ A := memA z' hz'l hz'fr
      have hz'C : z' ∉ c.locus := fun h =>
        hzC (hc.mem_locus_of_lgv_eq h (D.subset_rvHull A hz'A) (D.subset_rvHull A hz) hz'l.symm)
      refine ⟨⟨z', hz'A, ?_⟩, hy⟩
      funext j
      by_cases hjs : j = c.slot
      · subst hjs
        rw [compFun_slot, show D.lg (z' c.coord) = D.lgv z' c.coord from rfl, hz'l,
          hfr c.slot (Or.inr rfl)]
        simp only [lgv, compFun_slot, lg_lg]
      by_cases hjc : j = c.coord
      · subst hjc
        rw [compFun_coord_of_not_mem c hc.slot_ne hz'C]
        simp only [z', Function.update_of_ne hc.slot_ne.symm]
      · rw [compFun_of_ne c _ hjc hjs]
        simp only [z', Function.update_of_ne hjs]

end Image

/-! ### Chains -/

section Chains

/-- The geometric conditions for a chain of components on `A`. -/
@[expose] def GeoValid : Set (Fin N → M) → List (SComp M N) → Prop
  | _, [] => True
  | A, c :: cs => D.GeoComp A c ∧ GeoValid (D.compFun c '' A) cs

@[simp] theorem chainFun_nil (z : Fin N → M) : D.chainFun [] z = z := rfl

@[simp] theorem chainFun_cons (c : SComp M N) (cs : List (SComp M N)) (z : Fin N → M) :
    D.chainFun (c :: cs) z = D.chainFun cs (D.compFun c z) := rfl

@[simp] theorem image_chainFun_nil (A : Set (Fin N → M)) : D.chainFun [] '' A = A :=
  Set.image_id' A

theorem chainFun_append (cs cs' : List (SComp M N)) (z : Fin N → M) :
    D.chainFun (cs ++ cs') z = D.chainFun cs' (D.chainFun cs z) := by
  induction cs generalizing z with
  | nil => rfl
  | cons c cs ih => exact ih _

theorem image_chainFun_cons (c : SComp M N) (cs : List (SComp M N)) (A : Set (Fin N → M)) :
    D.chainFun (c :: cs) '' A = D.chainFun cs '' (D.compFun c '' A) := by
  rw [Set.image_image]
  rfl

theorem image_chainFun_append (cs cs' : List (SComp M N)) (A : Set (Fin N → M)) :
    D.chainFun (cs ++ cs') '' A = D.chainFun cs' '' (D.chainFun cs '' A) := by
  rw [Set.image_image]
  exact Set.image_congr fun z _ => chainFun_append cs cs' z

theorem geoValid_append {A : Set (Fin N → M)} (cs cs' : List (SComp M N)) :
    D.GeoValid A (cs ++ cs') ↔ D.GeoValid A cs ∧ D.GeoValid (D.chainFun cs '' A) cs' := by
  induction cs generalizing A with
  | nil => simp [GeoValid, image_chainFun_nil]
  | cons c cs ih =>
    simp only [List.cons_append, GeoValid, ih, image_chainFun_cons, and_assoc]

/-- A chain is injective on a set on which it is valid. -/
theorem GeoValid.injOn {A : Set (Fin N → M)} {cs : List (SComp M N)} (h : D.GeoValid A cs) :
    Set.InjOn (D.chainFun cs) A := by
  induction cs generalizing A with
  | nil => exact Set.injOn_id A
  | cons c cs ih =>
    obtain ⟨hc, hcs⟩ := h
    exact (ih hcs).comp hc.injOn (Set.mapsTo_image _ _)

/-- The `lg`-data of the image determine the `lg`-data of the point. -/
theorem GeoValid.lgv_eq_of_lgv_eq {A : Set (Fin N → M)} {cs : List (SComp M N)}
    (h : D.GeoValid A cs) {z z' : Fin N → M} (hz : z ∈ A) (hz' : z' ∈ A)
    (he : D.lgv (D.chainFun cs z) = D.lgv (D.chainFun cs z')) : D.lgv z = D.lgv z' := by
  induction cs generalizing A z z' with
  | nil => exact he
  | cons c cs ih =>
    obtain ⟨hc, hcs⟩ := h
    exact hc.lgv_eq_of_lgv_compFun_eq hz hz'
      (ih hcs (Set.mem_image_of_mem _ hz) (Set.mem_image_of_mem _ hz') he)

/-- **Remark 3.3, first sentence.** The image of an `RV`-pullback under a chain is an
`RV`-pullback. -/
theorem GeoValid.isRVPullback_image {A : Set (Fin N → M)} {cs : List (SComp M N)}
    (h : D.GeoValid A cs) (hA : D.IsRVPullback A) : D.IsRVPullback (D.chainFun cs '' A) := by
  induction cs generalizing A with
  | nil => rwa [image_chainFun_nil]
  | cons c cs ih =>
    obtain ⟨hc, hcs⟩ := h
    rw [image_chainFun_cons]
    exact ih hcs (hc.isRVPullback_image hA)

end Chains

/-! ### `rv`-contractibility -/

/-- `h ∘ T⁻¹` is `rv`-contractible on `T(A)`: points of `A` whose images under `T` have the same
`lg`-data have values of `h` with the same `lg`. -/
@[expose] def RvContr {N' : ℕ} (A : Set (Fin N → M)) (T : (Fin N → M) → (Fin N' → M))
    (h : (Fin N → M) → M) : Prop :=
  ∀ z ∈ A, ∀ z' ∈ A, D.lgv (T z) = D.lgv (T z') → D.lg (h z) = D.lg (h z')

end SignedValuedData

namespace TKVFModel

open SignedValuedData

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M] (D : TKVFModel hT hexp M) {N : ℕ}

/-- **Definition 3.2**, one component, over the base `S`. In addition to the geometric conditions,
the locus and the focus are definable over `S`, and on each polydisc `𝔭` of the locus the component
agrees on `𝔭 ∩ A` with a centripetal transformation `T_𝔭` on all of `𝔭` whose focus `μ` is
`L_TRV`-definable over `S ∪ KΔ(𝔭)`. -/
structure IsComp (S : Set M) (A : Set (Fin N → M)) (c : SComp M N) : Prop
    extends D.GeoComp A c where
  def_locus : D.TKDef S c.locus
  def_focus : D.TKDef S {w : Fin (N + 1) → M | w (Fin.last N) = c.focus (Fin.init w)}
  local_def : ∀ z ∈ c.locus, z ∈ D.rvHull A → ∃ μ : (Fin N → M) → M,
    (∀ y ∈ D.hullPolydisc A z ∩ A, μ y = c.focus y) ∧
    (∀ y ∈ D.hullPolydisc A z, D.lg (μ y) = D.lg (y c.coord)) ∧
    (∀ y ∈ D.hullPolydisc A z, ∀ y' ∈ D.hullPolydisc A z,
      (∀ j, j ≠ c.coord → y j = y' j) → μ y = μ y') ∧
    D.CDefOn (S ∪ D.KΔof S (D.lgv z))
      {w : Fin (N + 1) → M | Fin.init w ∈ D.hullPolydisc A z ∧ w (Fin.last N) = μ (Fin.init w)}

/-- A chain of components valid on `A` over the base `S`. -/
@[expose] def Valid (S : Set M) : Set (Fin N → M) → List (SComp M N) → Prop
  | _, [] => True
  | A, c :: cs => D.IsComp S A c ∧ Valid S (D.compFun c '' A) cs

variable {D} {S : Set M}

theorem Valid.geoValid {A : Set (Fin N → M)} {cs : List (SComp M N)} (h : D.Valid S A cs) :
    D.GeoValid A cs := by
  induction cs generalizing A with
  | nil => trivial
  | cons c cs ih => exact ⟨h.1.toGeoComp, ih h.2⟩

theorem valid_append {A : Set (Fin N → M)} (cs cs' : List (SComp M N)) :
    D.Valid S A (cs ++ cs') ↔ D.Valid S A cs ∧ D.Valid S (D.chainFun cs '' A) cs' := by
  induction cs generalizing A with
  | nil => simp [Valid, image_chainFun_nil]
  | cons c cs ih =>
    simp only [List.cons_append, Valid, ih, image_chainFun_cons, and_assoc]

end TKVFModel

end PseudoExp.Section2
