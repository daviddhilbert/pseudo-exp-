module

public import PseudoExpSection2.KDelta
public import PseudoExpSection2.TKVFModel

/-!
# `RV`-polydiscs, `RV`-pullbacks and `RV`-hulls

The paragraph before Convention 3.1 of the paper. `RV` is not a sort of `L_TK`; its elements are
represented in `VF` by the section `sn`, with `lg = sn ∘ rv` (Notation 2.16). Two points have the
same `rv` exactly when they have the same `lg` (`lg_eq_lg_iff`), so the `rv`-fibers are the
`lg`-fibers.

* An `RV`-polydisc in `VF^n` is `sn(𝔭)` for an `RV`-polydisc `𝔭 ⊆ VF^m × RV^{n-m}` of Yin I. Here:
  `rvPolydisc w F`, the points `x` with `lg ∘ x = w` and `x i = w i` for the coordinates `i ∈ F`.
  The coordinates in `F` are frozen at the point `w i = sn(t_i)`; they are the `KΔ`-coordinates of
  the polydisc.
* `A` is an `RV`-pullback if its trace on every `rv`-fiber that it meets is an `RV`-polydisc
  (`IsRVPullback`).
* The `RV`-hull of `A` is the intersection of all `RV`-pullbacks containing `A`
  (`rvHull_eq_sInter`). It is defined fiber by fiber (`rvHull`): over `w`, the coordinates that are
  constant at `w i` on the trace of `A` stay frozen.

Claims of the paper: the hull is an `RV`-pullback (`isRVPullback_rvHull`), the hull of an
`RV`-pullback is itself (`rvHull_eq_self_iff`), the hull of a set in `KΔ` is itself
(`rvHull_of_subset_KΔ`), the hull is the intersection of the `RV`-pullbacks containing the set
(`rvHull_eq_sInter`), and an `rv`-fiber over nonzero `lg`-data contains more than one `RV`-polydisc
(`rvPolydisc_ne_of_mem_diff`, in any arity; `rvPolydisc_empty_ne_univ` for `n = 1`).
-/

public section

namespace PseudoExp.Section2

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] (D : SignedValuedData M)

/-! ### `lg` and the valuation -/

theorem lg_lg (x : M) : D.lg (D.lg x) = D.lg x := D.lg_of_mem_KΔ (D.lg_mem_KΔ x)

theorem lg_eq_zero_iff {x : M} : D.lg x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ D.lg_zero⟩
  by_contra hx
  exact D.lg_ne_zero hx h

theorem abs_vv_lt_of_one_add {u : M} (hu : |D.vv (u - 1)| < 1) : D.vv u = 1 := by
  have : u = 1 + (u - 1) := by ring
  rw [this, D.vv_one_add hu]

/-- Two points have the same `lg` (equivalently, the same `rv`) exactly when they are close
relative to the size of one of them. -/
theorem lg_eq_lg_iff {c y : M} (hc : c ≠ 0) : D.lg y = D.lg c ↔ |D.vv (y - c)| < |D.vv c| := by
  have hvc : D.vv c ≠ 0 := D.vv_ne_zero c hc
  have hvc' : 0 < |D.vv c| := abs_pos.mpr hvc
  have key : |D.vv (y - c)| = |D.vv (y / c - 1)| * |D.vv c| := by
    rw [← D.abs_vv_mul]
    congr 2
    field_simp
  constructor
  · intro h
    by_cases hy : y = 0
    · rw [hy, D.lg_zero] at h
      exact absurd h.symm (D.lg_ne_zero hc)
    · have h1 := D.abs_vv_lg_div_sub_one_lt hy
      have h2 := D.abs_vv_lg_div_sub_one_lt hc
      rw [h] at h1
      -- `y / c = (lg c / c) / (lg c / y)`, a quotient of two elements of `1 + 𝔪`
      have hl : D.lg c ≠ 0 := D.lg_ne_zero hc
      have hq : y / c - 1 = ((D.lg c / c - 1) - (D.lg c / y - 1)) / (D.lg c / y) := by
        field_simp
        ring
      have hv1 : D.vv (D.lg c / y) = 1 := D.abs_vv_lt_of_one_add h1
      rw [key, hq, D.vv_div (by rw [div_ne_zero_iff]; exact ⟨hl, hy⟩), hv1, div_one]
      have : |D.vv ((D.lg c / c - 1) - (D.lg c / y - 1))| < 1 := by
        rw [sub_eq_add_neg]
        refine lt_of_le_of_lt (D.abs_vv_add_le _ _) (max_lt h2 ?_)
        rwa [D.vv_neg, abs_neg]
      nlinarith
  · intro h
    have : |D.vv (y / c - 1)| < 1 := by
      rw [key] at h
      nlinarith
    exact D.lg_eq_of_abs_vv_div_sub_one_lt hc this

/-- The `rv`-fiber of `c ≠ 0`, moved by `c`, is the open disc of radius `|vv c|` around `0`. -/
theorem lg_add_eq_iff {c u : M} (hc : c ≠ 0) : D.lg (u + c) = D.lg c ↔ |D.vv u| < |D.vv c| := by
  rw [D.lg_eq_lg_iff hc, add_sub_cancel_right]

/-! ### Polydiscs -/

variable {n : ℕ}

/-- `lg` coordinatewise. -/
@[expose] def lgv (x : Fin n → M) : Fin n → M := fun i => D.lg (x i)

theorem lgv_lgv (x : Fin n → M) : D.lgv (D.lgv x) = D.lgv x := funext fun i => D.lg_lg (x i)

theorem lgv_mem_KΔ (x : Fin n → M) (i : Fin n) : D.lgv x i ∈ D.KΔ := D.lg_mem_KΔ (x i)

/-- An `RV`-polydisc in `VF^n`: the points with `lg`-data `w` whose coordinates in `F` are frozen
at `w`. -/
@[expose] def rvPolydisc (w : Fin n → M) (F : Set (Fin n)) : Set (Fin n → M) :=
  {x | D.lgv x = w ∧ ∀ i ∈ F, x i = w i}

/-- `P ⊆ VF^n` is an `RV`-polydisc. -/
@[expose] def IsRVPolydisc (P : Set (Fin n → M)) : Prop :=
  ∃ w : Fin n → M, (∀ i, w i ∈ D.KΔ) ∧ ∃ F : Set (Fin n), P = D.rvPolydisc w F

/-- The trace of `A` on the `rv`-fiber over the `lg`-data `w`. -/
@[expose] def lgFiber (A : Set (Fin n → M)) (w : Fin n → M) : Set (Fin n → M) :=
  {y | y ∈ A ∧ D.lgv y = w}

/-- `A` is an `RV`-pullback: its trace on each `rv`-fiber that it meets is an `RV`-polydisc. -/
@[expose] def IsRVPullback (A : Set (Fin n → M)) : Prop :=
  ∀ x ∈ A, ∃ F : Set (Fin n), D.lgFiber A (D.lgv x) = D.rvPolydisc (D.lgv x) F

/-- The coordinates frozen in the trace of `A` over `w`. -/
@[expose] def frozen (A : Set (Fin n → M)) (w : Fin n → M) : Set (Fin n) :=
  {i | ∀ y ∈ A, D.lgv y = w → y i = w i}

/-- The `RV`-hull of `A`, fiber by fiber. -/
@[expose] def rvHull (A : Set (Fin n → M)) : Set (Fin n → M) :=
  {y | ∃ x ∈ A, D.lgv y = D.lgv x ∧ ∀ i ∈ D.frozen A (D.lgv x), y i = D.lgv x i}

/-- The polydisc of the hull of `A` through `x`. -/
@[expose] def hullPolydisc (A : Set (Fin n → M)) (x : Fin n → M) : Set (Fin n → M) :=
  D.rvPolydisc (D.lgv x) (D.frozen A (D.lgv x))

variable {D}

theorem mem_rvPolydisc {w x : Fin n → M} {F : Set (Fin n)} :
    x ∈ D.rvPolydisc w F ↔ D.lgv x = w ∧ ∀ i ∈ F, x i = w i := Iff.rfl

theorem mem_lgFiber {A : Set (Fin n → M)} {w y : Fin n → M} :
    y ∈ D.lgFiber A w ↔ y ∈ A ∧ D.lgv y = w := Iff.rfl

/-- A coordinate where `w` vanishes is frozen in every polydisc over `w`. -/
theorem rvPolydisc_coord_of_zero {w x : Fin n → M} {F : Set (Fin n)} (hx : x ∈ D.rvPolydisc w F)
    {i : Fin n} (hi : w i = 0) : x i = 0 := by
  have := congrFun hx.1 i
  simp only [lgv] at this
  exact D.lg_eq_zero_iff.mp (this.trans hi)

theorem self_mem_frozen_iff {A : Set (Fin n → M)} {x : Fin n → M} (hx : x ∈ A) {i : Fin n}
    (hi : i ∈ D.frozen A (D.lgv x)) : x i = D.lgv x i := hi x hx rfl

theorem subset_rvHull (A : Set (Fin n → M)) : A ⊆ D.rvHull A :=
  fun x hx => ⟨x, hx, rfl, fun _ hi => hi x hx rfl⟩

theorem lgv_mem_rvHull {A : Set (Fin n → M)} {y : Fin n → M} (hy : y ∈ D.rvHull A) :
    ∃ x ∈ A, D.lgv y = D.lgv x := by
  obtain ⟨x, hx, h, -⟩ := hy
  exact ⟨x, hx, h⟩

theorem lgv_image_rvHull (A : Set (Fin n → M)) : D.lgv '' D.rvHull A = D.lgv '' A := by
  ext w
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, h⟩ := lgv_mem_rvHull hy
    exact ⟨x, hx, h.symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, subset_rvHull A hx, rfl⟩

/-- The frozen coordinates of the hull are those of the set. -/
theorem frozen_rvHull (A : Set (Fin n → M)) (w : Fin n → M) :
    D.frozen (D.rvHull A) w = D.frozen A w := by
  ext i
  constructor
  · intro hi y hy hyx
    exact hi y (subset_rvHull A hy) hyx
  · intro hi y hy hyx
    obtain ⟨x', hx', hyx', hfr⟩ := hy
    rw [hyx] at hyx'
    rw [hyx']
    exact hfr i (hyx' ▸ hi)

theorem lgFiber_rvHull {A : Set (Fin n → M)} {x : Fin n → M} (hx : x ∈ A) :
    D.lgFiber (D.rvHull A) (D.lgv x) = D.hullPolydisc A x := by
  ext y
  constructor
  · rintro ⟨⟨x', hx', hyx', hfr⟩, hyx⟩
    refine ⟨hyx, fun i hi => ?_⟩
    rw [hyx] at hyx'
    rw [hyx']
    exact hfr i (hyx' ▸ hi)
  · rintro ⟨hyx, hfr⟩
    exact ⟨⟨x, hx, hyx, hfr⟩, hyx⟩

theorem hullPolydisc_subset {A : Set (Fin n → M)} {x : Fin n → M} (hx : x ∈ A) :
    D.hullPolydisc A x ⊆ D.rvHull A := by
  rw [← lgFiber_rvHull hx]
  exact fun y hy => hy.1

theorem mem_hullPolydisc_self {A : Set (Fin n → M)} {x : Fin n → M} (hx : x ∈ A) :
    x ∈ D.hullPolydisc A x :=
  ⟨rfl, fun _ hi => hi x hx rfl⟩

/-- The hull is an `RV`-pullback. -/
theorem isRVPullback_rvHull (A : Set (Fin n → M)) : D.IsRVPullback (D.rvHull A) := by
  intro y hy
  obtain ⟨x, hx, hyx, -⟩ := hy
  rw [hyx]
  exact ⟨_, lgFiber_rvHull hx⟩

/-- In an `RV`-pullback, the trace on a fiber is the polydisc of its frozen coordinates. -/
theorem IsRVPullback.lgFiber_eq {A : Set (Fin n → M)} (hA : D.IsRVPullback A) {x : Fin n → M}
    (hx : x ∈ A) : D.lgFiber A (D.lgv x) = D.hullPolydisc A x := by
  obtain ⟨F, hF⟩ := hA x hx
  ext y
  constructor
  · intro hy
    refine ⟨hy.2, fun i hi => hi y hy.1 hy.2⟩
  · rintro ⟨hyx, hfr⟩
    rw [hF]
    refine ⟨hyx, fun i hi => ?_⟩
    have hxF : x ∈ D.rvPolydisc (D.lgv x) F := hF ▸ ⟨hx, rfl⟩
    refine hfr i fun z hz hzx => ?_
    have hzF : z ∈ D.rvPolydisc (D.lgv x) F := hF ▸ ⟨hz, hzx⟩
    exact hzF.2 i hi

/-- The hull of `A` is the least `RV`-pullback containing `A`. -/
theorem rvHull_subset_of_isRVPullback {A B : Set (Fin n → M)} (hAB : A ⊆ B)
    (hB : D.IsRVPullback B) : D.rvHull A ⊆ B := by
  rintro y ⟨x, hx, hyx, hfr⟩
  have hxB := hAB hx
  have hfib := hB.lgFiber_eq hxB
  have : y ∈ D.lgFiber B (D.lgv x) := by
    rw [hfib]
    refine ⟨hyx, fun i hi => hfr i fun z hz hzx => hi z (hAB hz) hzx⟩
  exact this.1

/-- The paper's definition: the intersection of all `RV`-pullbacks containing `A`. -/
theorem rvHull_eq_sInter (A : Set (Fin n → M)) :
    D.rvHull A = ⋂₀ {B | A ⊆ B ∧ D.IsRVPullback B} := by
  apply Set.Subset.antisymm
  · exact fun y hy B hB => rvHull_subset_of_isRVPullback hB.1 hB.2 hy
  · exact fun y hy => hy _ ⟨subset_rvHull A, isRVPullback_rvHull A⟩

/-- The hull of an `RV`-pullback is itself, and conversely. -/
theorem rvHull_eq_self_iff {A : Set (Fin n → M)} : D.rvHull A = A ↔ D.IsRVPullback A := by
  refine ⟨fun h => h ▸ isRVPullback_rvHull A, fun h => ?_⟩
  exact Set.Subset.antisymm (rvHull_subset_of_isRVPullback subset_rfl h) (subset_rvHull A)

theorem rvHull_mono {A B : Set (Fin n → M)} (h : A ⊆ B) : D.rvHull A ⊆ D.rvHull B :=
  rvHull_subset_of_isRVPullback (h.trans (subset_rvHull B)) (isRVPullback_rvHull B)

theorem rvHull_rvHull (A : Set (Fin n → M)) : D.rvHull (D.rvHull A) = D.rvHull A :=
  rvHull_eq_self_iff.mpr (isRVPullback_rvHull A)

/-- The hull of a set in `KΔ` is itself. -/
theorem rvHull_of_subset_KΔ {A : Set (Fin n → M)} (hA : ∀ x ∈ A, ∀ i, x i ∈ D.KΔ) :
    D.rvHull A = A := by
  refine Set.Subset.antisymm ?_ (subset_rvHull A)
  rintro y ⟨x, hx, hyx, hfr⟩
  have hxx : D.lgv x = x := funext fun i => D.lg_of_mem_KΔ (hA x hx i)
  have : y = x := funext fun i => by
    rw [hfr i (fun z hz hzx => ?_), hxx]
    have hzz : D.lgv z = z := funext fun j => D.lg_of_mem_KΔ (hA z hz j)
    rw [← hzz, hzx, hxx]
  rw [this]
  exact hx

/-- An `RV`-pullback is the union of the hull polydiscs of its points. -/
theorem IsRVPullback.hullPolydisc_subset {A : Set (Fin n → M)} (hA : D.IsRVPullback A)
    {x : Fin n → M} (hx : x ∈ A) : D.hullPolydisc A x ⊆ A := by
  rw [← hA.lgFiber_eq hx]
  exact fun y hy => hy.1

end SignedValuedData

/-! ### An `rv`-fiber contains several polydiscs -/

namespace TKVFModel

end TKVFModel

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] {D : SignedValuedData M}

/-- A nonzero element of the maximal ideal. -/
theorem exists_ne_zero_abs_vv_lt_one : ∃ e : M, e ≠ 0 ∧ |D.vv e| < 1 := by
  obtain ⟨m, hm0, hm1⟩ := D.exists_abs_vv_ne_one
  rcases lt_or_gt_of_ne hm1 with h | h
  · exact ⟨m, hm0, h⟩
  · refine ⟨m⁻¹, inv_ne_zero hm0, ?_⟩
    rw [D.vv_inv hm0, abs_inv]
    exact inv_lt_one_of_one_lt₀ h

theorem lg_one_add {e : M} (he : |D.vv e| < 1) : D.lg (1 + e) = 1 := by
  rw [lg, D.vv_one_add he, D.ac_one_add he, D.π_one, div_one, one_mul]

/-- The paper's remark that, unlike in a model of `TCVF`, an `rv`-fiber `rv⁻¹(t)` contains more than
one `RV`-polydisc, in any arity: if the coordinate `i` of the `lg`-data `w` is nonzero, a polydisc
over `w` in which `i` is free differs from one in which `i` is frozen. -/
theorem rvPolydisc_ne_of_mem_diff {n : ℕ} {w : Fin n → M} (hw : ∀ j, w j ∈ D.KΔ) {i : Fin n}
    (hw0 : w i ≠ 0) {F G : Set (Fin n)} (hiF : i ∉ F) (hiG : i ∈ G) :
    D.rvPolydisc w F ≠ D.rvPolydisc w G := by
  obtain ⟨e, he0, he⟩ := exists_ne_zero_abs_vv_lt_one (D := D)
  intro hEq
  let y : Fin n → M := Function.update w i (w i * (1 + e))
  have hy : y ∈ D.rvPolydisc w F := by
    refine ⟨funext fun j => ?_, fun j hj => ?_⟩
    · by_cases hij : j = i
      · subst hij
        simp only [lgv, y, Function.update_self]
        rw [D.lg_mul, lg_one_add he, mul_one, D.lg_of_mem_KΔ (hw j)]
      · simp only [lgv, y, Function.update_of_ne hij]
        exact D.lg_of_mem_KΔ (hw j)
    · have hij : j ≠ i := fun h => hiF (h ▸ hj)
      simp only [y, Function.update_of_ne hij]
  rw [hEq] at hy
  have h0 := hy.2 i hiG
  simp only [y, Function.update_self] at h0
  have : w i * e = 0 := by linear_combination h0
  rcases mul_eq_zero.mp this with h | h
  · exact hw0 h
  · exact he0 h

/-- The case `n = 1` of `rvPolydisc_ne_of_mem_diff`: for `w ∈ KΔ` with `w ≠ 0`, the full fiber
and the point `w` differ. -/
theorem rvPolydisc_empty_ne_univ {w : Fin 1 → M} (hw : w 0 ∈ D.KΔ) (hw0 : w 0 ≠ 0) :
    D.rvPolydisc w ∅ ≠ D.rvPolydisc w Set.univ :=
  rvPolydisc_ne_of_mem_diff (fun j => by rw [Fin.fin_one_eq_zero j]; exact hw) hw0
    (Set.notMem_empty 0) (Set.mem_univ 0)

end SignedValuedData

end PseudoExp.Section2
