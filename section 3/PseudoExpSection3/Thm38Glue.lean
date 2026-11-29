module

public import PseudoExpSection3.Thm38Hyp

/-!
# Gluing a family of special bijections over a product

In the proof of Theorem 3.8, a special bijection on the first coordinate is lifted to the
polydisc, and the special bijections `R_a` on the fibers are "glued together in the obvious way".
Both are instances of one construction. The ambient coordinates are split into two blocks
(`Decomp`); a family of components on the first block, indexed by the points `y` of the second
block (`FComp`), acts fiber by fiber (`FComp.glue`). If, on each polydisc of the parameter set `Y`,
the images of the fibers have the same polydiscs, frozen coordinates and loci (`Unif`), the glued
components satisfy the geometric conditions of Definition 3.2 on the product (`glue_geoValid`).

* `prodSet Y Xf`: the points whose second block is in `Y` and whose first block is in `Xf y`.
* `mem_hullPolydisc_prodSet`: a polydisc of the hull of the product is a product of polydiscs.
-/

public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

/-- A splitting of the coordinates `Fin K` into two blocks. -/
structure Decomp (K₁ K₂ K : ℕ) where
  e₁ : Fin K₁ → Fin K
  e₂ : Fin K₂ → Fin K
  inj₁ : Function.Injective e₁
  inj₂ : Function.Injective e₂
  disj : ∀ i j, e₁ i ≠ e₂ j
  cover : ∀ q, (∃ i, e₁ i = q) ∨ (∃ j, e₂ j = q)

/-- A family of components on the first block, indexed by points of the second block. -/
structure FComp (M : Type*) (K₁ K₂ : ℕ) where
  coord : Fin K₁
  slot : Fin K₁
  hne : slot ≠ coord
  locus : (Fin K₂ → M) → Set (Fin K₁ → M)
  focus : (Fin K₂ → M) → (Fin K₁ → M) → M

namespace FComp

variable {M : Type*} {K₁ K₂ K : ℕ}

/-- The member of the family at `y`. -/
@[expose] def inst (fc : FComp M K₁ K₂) (y : Fin K₂ → M) : SComp M K₁ :=
  ⟨fc.coord, fc.slot, fc.locus y, fc.focus y⟩

/-- The glued component on the whole ambient space. -/
@[expose] noncomputable def glue [Zero M] (dc : Decomp K₁ K₂ K) (Y : Set (Fin K₂ → M))
    (fc : FComp M K₁ K₂) : SComp M K :=
  ⟨dc.e₁ fc.coord, dc.e₁ fc.slot, {z | z ∘ dc.e₁ ∈ fc.locus (z ∘ dc.e₂)},
    fun z => by classical exact if z ∘ dc.e₂ ∈ Y then fc.focus (z ∘ dc.e₂) (z ∘ dc.e₁) else 0⟩

end FComp

namespace Decomp

variable {M : Type*} {K₁ K₂ K : ℕ} (dc : Decomp K₁ K₂ K)

theorem ext {z z' : Fin K → M} (h₁ : z ∘ dc.e₁ = z' ∘ dc.e₁) (h₂ : z ∘ dc.e₂ = z' ∘ dc.e₂) :
    z = z' := by
  funext q
  rcases dc.cover q with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact congrFun h₁ i
  · exact congrFun h₂ j

/-- The point with prescribed blocks. -/
@[expose] noncomputable def combine [Zero M] (x : Fin K₁ → M) (y : Fin K₂ → M) : Fin K → M :=
  fun q => by
    classical
    exact if h : ∃ i, dc.e₁ i = q then x h.choose else
      if h' : ∃ j, dc.e₂ j = q then y h'.choose else 0

theorem combine_e₁ [Zero M] (x : Fin K₁ → M) (y : Fin K₂ → M) : dc.combine x y ∘ dc.e₁ = x := by
  funext i
  have h : ∃ i', dc.e₁ i' = dc.e₁ i := ⟨i, rfl⟩
  simp only [Function.comp, combine, h, ↓reduceDIte]
  rw [dc.inj₁ h.choose_spec]

theorem combine_e₂ [Zero M] (x : Fin K₁ → M) (y : Fin K₂ → M) : dc.combine x y ∘ dc.e₂ = y := by
  funext j
  have h : ¬ ∃ i, dc.e₁ i = dc.e₂ j := fun ⟨i, hi⟩ => dc.disj i j hi
  have h' : ∃ j', dc.e₂ j' = dc.e₂ j := ⟨j, rfl⟩
  simp only [Function.comp, combine, h, h', ↓reduceDIte]
  rw [dc.inj₂ h'.choose_spec]

end Decomp

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] {D : SignedValuedData M}

open Classical

variable {K₁ K₂ K : ℕ} (dc : Decomp K₁ K₂ K)

theorem lgv_eq_iff_decomp {z z' : Fin K → M} :
    D.lgv z = D.lgv z' ↔
      D.lgv (z ∘ dc.e₁) = D.lgv (z' ∘ dc.e₁) ∧ D.lgv (z ∘ dc.e₂) = D.lgv (z' ∘ dc.e₂) := by
  refine ⟨fun h => ⟨by rw [lgv_comp, lgv_comp, h], by rw [lgv_comp, lgv_comp, h]⟩,
    fun ⟨h₁, h₂⟩ => ?_⟩
  rw [lgv_comp, lgv_comp] at h₁ h₂
  exact dc.ext h₁ h₂

/-- The points whose second block lies in `Y` and whose first block lies in the fiber `Xf y`. -/
@[expose] def prodSet (Y : Set (Fin K₂ → M)) (Xf : (Fin K₂ → M) → Set (Fin K₁ → M)) :
    Set (Fin K → M) :=
  {z | z ∘ dc.e₂ ∈ Y ∧ z ∘ dc.e₁ ∈ Xf (z ∘ dc.e₂)}

variable (D) in
/-- On each polydisc of `Y`, the fibers have the same polydiscs and frozen coordinates, and the
loci the same polydiscs of the hulls. -/
@[expose] def Unif (Y : Set (Fin K₂ → M)) (Xf : (Fin K₂ → M) → Set (Fin K₁ → M))
    (Lf : (Fin K₂ → M) → Set (Fin K₁ → M)) : Prop :=
  ∀ y ∈ Y, ∀ y' ∈ Y, D.lgv y = D.lgv y' →
    (∀ x ∈ Xf y, ∃ x' ∈ Xf y', D.lgv x' = D.lgv x) ∧
    (∀ w, D.frozen (Xf y) w = D.frozen (Xf y') w) ∧
    (∀ x x', x ∈ D.rvHull (Xf y) → x' ∈ D.rvHull (Xf y') → D.lgv x = D.lgv x' →
      (x ∈ Lf y ↔ x' ∈ Lf y'))

variable {Y : Set (Fin K₂ → M)} {Xf : (Fin K₂ → M) → Set (Fin K₁ → M)}
  {Lf : (Fin K₂ → M) → Set (Fin K₁ → M)}

theorem combine_mem_prodSet {x : Fin K₁ → M} {y : Fin K₂ → M} (hy : y ∈ Y) (hx : x ∈ Xf y) :
    dc.combine x y ∈ prodSet dc Y Xf := by
  refine ⟨?_, ?_⟩
  · rw [dc.combine_e₂]; exact hy
  · rw [dc.combine_e₂, dc.combine_e₁]; exact hx

/-- Polydiscs of the hulls of two fibers over the same polydisc of `Y` coincide. -/
theorem Unif.hull_transfer (hU : D.Unif Y Xf Lf) {y y₀ : Fin K₂ → M} (hy : y ∈ Y) (hy₀ : y₀ ∈ Y)
    (hl : D.lgv y = D.lgv y₀) {x₀ : Fin K₁ → M} (hx₀ : x₀ ∈ Xf y₀) :
    ∃ x₁ ∈ Xf y, D.lgv x₁ = D.lgv x₀ ∧ D.hullPolydisc (Xf y) x₁ = D.hullPolydisc (Xf y₀) x₀ := by
  obtain ⟨x₁, hx₁, hl₁⟩ := (hU y₀ hy₀ y hy hl.symm).1 x₀ hx₀
  refine ⟨x₁, hx₁, hl₁, ?_⟩
  simp only [hullPolydisc, hl₁, (hU y hy y₀ hy₀ hl).2.1]

theorem Unif.mem_rvHull (hU : D.Unif Y Xf Lf) {y y₀ : Fin K₂ → M} (hy : y ∈ Y) (hy₀ : y₀ ∈ Y)
    (hl : D.lgv y = D.lgv y₀) {x₀ x : Fin K₁ → M} (hx₀ : x₀ ∈ Xf y₀)
    (hx : x ∈ D.hullPolydisc (Xf y₀) x₀) : x ∈ D.rvHull (Xf y) := by
  obtain ⟨x₁, hx₁, -, he⟩ := hU.hull_transfer hy hy₀ hl hx₀
  rw [← he] at hx
  exact hullPolydisc_subset hx₁ hx

theorem frozen_e₂_iff (hU : D.Unif Y Xf Lf) {z : Fin K → M} (hz : z ∈ prodSet dc Y Xf)
    (j : Fin K₂) :
    dc.e₂ j ∈ D.frozen (prodSet dc Y Xf) (D.lgv z) ↔
      j ∈ D.frozen Y (D.lgv (z ∘ dc.e₂)) := by
  constructor
  · intro h y' hy' hl
    obtain ⟨x', hx', hl'⟩ := (hU _ hz.1 y' hy' hl.symm).1 _ hz.2
    have hm := combine_mem_prodSet dc hy' hx'
    have hlz : D.lgv (dc.combine x' y') = D.lgv z :=
      (lgv_eq_iff_decomp (D := D) dc).mpr ⟨by rw [dc.combine_e₁]; exact hl', by rw [dc.combine_e₂]; exact hl⟩
    have := h _ hm hlz
    have e : dc.combine x' y' (dc.e₂ j) = y' j := congrFun (dc.combine_e₂ x' y') j
    rw [e] at this
    exact this
  · intro h z' hz' hl
    have hl₂ : D.lgv (z' ∘ dc.e₂) = D.lgv (z ∘ dc.e₂) := ((lgv_eq_iff_decomp (D := D) dc).mp hl).2
    exact h _ hz'.1 hl₂

theorem frozen_e₁_iff (hU : D.Unif Y Xf Lf) {z : Fin K → M} (hz : z ∈ prodSet dc Y Xf)
    (i : Fin K₁) :
    dc.e₁ i ∈ D.frozen (prodSet dc Y Xf) (D.lgv z) ↔
      i ∈ D.frozen (Xf (z ∘ dc.e₂)) (D.lgv (z ∘ dc.e₁)) := by
  constructor
  · intro h x' hx' hl
    have hm := combine_mem_prodSet dc hz.1 hx'
    have hlz : D.lgv (dc.combine x' (z ∘ dc.e₂)) = D.lgv z :=
      (lgv_eq_iff_decomp (D := D) dc).mpr ⟨by rw [dc.combine_e₁]; exact hl, by rw [dc.combine_e₂]⟩
    have := h _ hm hlz
    have e : dc.combine x' (z ∘ dc.e₂) (dc.e₁ i) = x' i := congrFun (dc.combine_e₁ _ _) i
    rw [e] at this
    exact this
  · intro h z' hz' hl
    obtain ⟨hl₁, hl₂⟩ := (lgv_eq_iff_decomp (D := D) dc).mp hl
    have hfr : i ∈ D.frozen (Xf (z' ∘ dc.e₂)) (D.lgv (z ∘ dc.e₁)) := by
      rw [← (hU _ hz.1 _ hz'.1 hl₂.symm).2.1]; exact h
    exact hfr _ hz'.2 hl₁

/-- **A polydisc of the hull of the product is a product of polydiscs.** -/
theorem mem_hullPolydisc_prodSet (hU : D.Unif Y Xf Lf) {z : Fin K → M}
    (hz : z ∈ prodSet dc Y Xf) (z' : Fin K → M) :
    z' ∈ D.hullPolydisc (prodSet dc Y Xf) z ↔
      z' ∘ dc.e₂ ∈ D.hullPolydisc Y (z ∘ dc.e₂) ∧
        z' ∘ dc.e₁ ∈ D.hullPolydisc (Xf (z ∘ dc.e₂)) (z ∘ dc.e₁) := by
  constructor
  · rintro ⟨hl, hfr⟩
    obtain ⟨hl₁, hl₂⟩ := (lgv_eq_iff_decomp (D := D) dc).mp hl
    refine ⟨⟨hl₂, fun j hj => ?_⟩, ⟨hl₁, fun i hi => ?_⟩⟩
    · exact hfr _ ((frozen_e₂_iff dc hU hz j).mpr hj)
    · exact hfr _ ((frozen_e₁_iff dc hU hz i).mpr hi)
  · rintro ⟨⟨hl₂, hfr₂⟩, ⟨hl₁, hfr₁⟩⟩
    refine ⟨(lgv_eq_iff_decomp (D := D) dc).mpr ⟨hl₁, hl₂⟩, fun q hq => ?_⟩
    rcases dc.cover q with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact hfr₁ i ((frozen_e₁_iff dc hU hz i).mp hq)
    · exact hfr₂ j ((frozen_e₂_iff dc hU hz j).mp hq)

/-! ### The glued component -/

theorem compFun_glue_e₁ {fc : FComp M K₁ K₂} {z : Fin K → M} (hy : z ∘ dc.e₂ ∈ Y) :
    D.compFun (fc.glue dc Y) z ∘ dc.e₁ = D.compFun (fc.inst (z ∘ dc.e₂)) (z ∘ dc.e₁) := by
  funext i
  simp only [Function.comp, compFun, FComp.glue, FComp.inst]
  by_cases his : i = fc.slot
  · subst his; simp
  · have h1 : dc.e₁ i ≠ dc.e₁ fc.slot := fun h => his (dc.inj₁ h)
    rw [Function.update_of_ne h1, Function.update_of_ne his]
    by_cases hic : i = fc.coord
    · subst hic
      simp only [Function.update_self, Set.mem_ofPred_eq, hy, ↓reduceIte]
      rfl
    · have h2 : dc.e₁ i ≠ dc.e₁ fc.coord := fun h => hic (dc.inj₁ h)
      rw [Function.update_of_ne h2, Function.update_of_ne hic]
      rfl

theorem compFun_glue_e₂ {fc : FComp M K₁ K₂} (z : Fin K → M) :
    D.compFun (fc.glue dc Y) z ∘ dc.e₂ = z ∘ dc.e₂ := by
  funext j
  simp only [Function.comp, compFun, FComp.glue]
  rw [Function.update_of_ne (fun h => dc.disj _ _ h.symm),
    Function.update_of_ne (fun h => dc.disj _ _ h.symm)]

theorem image_glue {fc : FComp M K₁ K₂} :
    D.compFun (fc.glue dc Y) '' prodSet dc Y Xf =
      prodSet dc Y (fun y => D.compFun (fc.inst y) '' Xf y) := by
  ext z
  constructor
  · rintro ⟨z₀, hz₀, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [compFun_glue_e₂]; exact hz₀.1
    · rw [compFun_glue_e₂, compFun_glue_e₁ dc hz₀.1]
      exact ⟨_, hz₀.2, rfl⟩
  · rintro ⟨hy, x₀, hx₀, he⟩
    refine ⟨dc.combine x₀ (z ∘ dc.e₂), combine_mem_prodSet dc hy hx₀, dc.ext ?_ ?_⟩
    · rw [compFun_glue_e₁ dc (by rw [dc.combine_e₂]; exact hy), dc.combine_e₂, dc.combine_e₁, he]
    · rw [compFun_glue_e₂, dc.combine_e₂]

/-- **The glued component satisfies the geometric conditions of Definition 3.2.** -/
theorem geoComp_glue {fc : FComp M K₁ K₂} (hY : D.IsRVPullback Y)
    (hfib : ∀ y ∈ Y, D.GeoComp (Xf y) (fc.inst y)) (hU : D.Unif Y Xf fc.locus) :
    D.GeoComp (prodSet dc Y Xf) (fc.glue dc Y) := by
  -- a point of the hull and its fiber
  have hhull : ∀ z, z ∈ D.rvHull (prodSet dc Y Xf) → ∃ z₀ ∈ prodSet dc Y Xf,
      D.lgv z = D.lgv z₀ ∧ z ∘ dc.e₂ ∈ Y ∧ D.lgv (z ∘ dc.e₂) = D.lgv (z₀ ∘ dc.e₂) ∧
      z ∘ dc.e₁ ∈ D.hullPolydisc (Xf (z₀ ∘ dc.e₂)) (z₀ ∘ dc.e₁) := by
    intro z hz
    obtain ⟨z₀, hz₀, hl, hfr⟩ := hz
    have hmem : z ∈ D.hullPolydisc (prodSet dc Y Xf) z₀ := ⟨hl, hfr⟩
    obtain ⟨h₂, h₁⟩ := (mem_hullPolydisc_prodSet dc hU hz₀ z).mp hmem
    have hyY : z ∘ dc.e₂ ∈ Y := by
      have := (hY.lgFiber_eq hz₀.1).symm ▸ h₂
      exact this.1
    exact ⟨z₀, hz₀, hl, hyY, h₂.1, h₁⟩
  refine ⟨fun h => fc.hne (dc.inj₁ h), fun z hz => ?_, fun z hz hzH => ?_, fun z hz hzH => ?_,
    fun z z' hzz' hl => ?_, fun z hz hzH => ?_⟩
  · -- the slot is a zero coordinate
    exact (hfib _ hz.1).slot_zero _ hz.2
  · -- the locus is a union of polydiscs of the hull
    obtain ⟨z₀, hz₀, hl, hyY, hl₂, hx⟩ := hhull z hzH
    have hx₀H : z ∘ dc.e₁ ∈ D.rvHull (Xf (z₀ ∘ dc.e₂)) := hullPolydisc_subset hz₀.2 hx
    have hxH : z ∘ dc.e₁ ∈ D.rvHull (Xf (z ∘ dc.e₂)) := hU.mem_rvHull hyY hz₀.1 hl₂ hz₀.2 hx
    have hloc₀ : z ∘ dc.e₁ ∈ fc.locus (z₀ ∘ dc.e₂) :=
      ((hU _ hyY _ hz₀.1 hl₂).2.2 _ _ hxH hx₀H rfl).mp hz
    intro z' hz'
    rw [hullPolydisc_congr _ hl] at hz'
    obtain ⟨h₂', h₁'⟩ := (mem_hullPolydisc_prodSet dc hU hz₀ z').mp hz'
    have hy'Y : z' ∘ dc.e₂ ∈ Y := ((hY.lgFiber_eq hz₀.1).symm ▸ h₂').1
    have hsat := (hfib _ hz₀.1).locus_sat _ hloc₀ hx₀H
    have hx' : z' ∘ dc.e₁ ∈ fc.locus (z₀ ∘ dc.e₂) := by
      apply hsat
      rw [hullPolydisc_congr _ hx.1]
      exact h₁'
    have hx'H₀ : z' ∘ dc.e₁ ∈ D.rvHull (Xf (z₀ ∘ dc.e₂)) := hullPolydisc_subset hz₀.2 h₁'
    have hx'H : z' ∘ dc.e₁ ∈ D.rvHull (Xf (z' ∘ dc.e₂)) :=
      hU.mem_rvHull hy'Y hz₀.1 h₂'.1 hz₀.2 h₁'
    exact ((hU _ hz₀.1 _ hy'Y h₂'.1.symm).2.2 _ _ hx'H₀ hx'H rfl).mp hx'
  · -- the targeted coordinate is not frozen
    obtain ⟨z₀, hz₀, hl, hyY, hl₂, hx⟩ := hhull z hzH
    have hx₀H : z ∘ dc.e₁ ∈ D.rvHull (Xf (z₀ ∘ dc.e₂)) := hullPolydisc_subset hz₀.2 hx
    have hxH : z ∘ dc.e₁ ∈ D.rvHull (Xf (z ∘ dc.e₂)) := hU.mem_rvHull hyY hz₀.1 hl₂ hz₀.2 hx
    have hloc₀ : z ∘ dc.e₁ ∈ fc.locus (z₀ ∘ dc.e₂) :=
      ((hU _ hyY _ hz₀.1 hl₂).2.2 _ _ hxH hx₀H rfl).mp hz
    intro hfr
    rw [hl] at hfr
    have h1 := (frozen_e₁_iff dc hU hz₀ fc.coord).mp hfr
    rw [← hx.1] at h1
    exact (hfib _ hz₀.1).not_frozen _ hloc₀ hx₀H h1
  · -- the focus depends on the other coordinates and on `lg` of the targeted one
    have h₂ : z ∘ dc.e₂ = z' ∘ dc.e₂ := funext fun j =>
      hzz' _ (fun h => dc.disj _ _ h.symm) (fun h => dc.disj _ _ h.symm)
    show (if z ∘ dc.e₂ ∈ Y then fc.focus (z ∘ dc.e₂) (z ∘ dc.e₁) else 0) =
      (if z' ∘ dc.e₂ ∈ Y then fc.focus (z' ∘ dc.e₂) (z' ∘ dc.e₁) else 0)
    rw [← h₂]
    by_cases hy : z ∘ dc.e₂ ∈ Y
    · simp only [hy, ↓reduceIte]
      exact (hfib _ hy).focus_dep (z ∘ dc.e₁) (z' ∘ dc.e₁)
        (fun j hj hs => hzz' _ (fun h => hj (dc.inj₁ h)) (fun h => hs (dc.inj₁ h))) hl
    · simp only [hy, ↓reduceIte]
  · -- the focus lies in the right `rv`-fiber
    obtain ⟨z₀, hz₀, hl, hyY, hl₂, hx⟩ := hhull z hzH
    have hx₀H : z ∘ dc.e₁ ∈ D.rvHull (Xf (z₀ ∘ dc.e₂)) := hullPolydisc_subset hz₀.2 hx
    have hxH : z ∘ dc.e₁ ∈ D.rvHull (Xf (z ∘ dc.e₂)) := hU.mem_rvHull hyY hz₀.1 hl₂ hz₀.2 hx
    show D.lg (if z ∘ dc.e₂ ∈ Y then fc.focus (z ∘ dc.e₂) (z ∘ dc.e₁) else 0) =
      D.lg (z (dc.e₁ fc.coord))
    simp only [hyY, ↓reduceIte]
    exact (hfib _ hyY).focus_mem _ hz hxH

/-! ### Chains -/

variable (D) in
/-- Uniformity at every stage of a family of chains. -/
@[expose] def UnifChain (Y : Set (Fin K₂ → M)) :
    ((Fin K₂ → M) → Set (Fin K₁ → M)) → List (FComp M K₁ K₂) → Prop
  | _, [] => True
  | Xf, fc :: fcs => D.Unif Y Xf fc.locus ∧
      UnifChain Y (fun y => D.compFun (fc.inst y) '' Xf y) fcs

/-- **Gluing a family of chains.** -/
theorem glue_geoValid (hY : D.IsRVPullback Y) :
    ∀ (fcs : List (FComp M K₁ K₂)) (Xf : (Fin K₂ → M) → Set (Fin K₁ → M)),
      (∀ y ∈ Y, D.GeoValid (Xf y) (fcs.map (·.inst y))) → D.UnifChain Y Xf fcs →
      D.GeoValid (prodSet dc Y Xf) (fcs.map (·.glue dc Y)) ∧
      ∀ z ∈ prodSet dc Y Xf,
        D.chainFun (fcs.map (·.glue dc Y)) z ∘ dc.e₁ =
            D.chainFun (fcs.map (·.inst (z ∘ dc.e₂))) (z ∘ dc.e₁) ∧
          D.chainFun (fcs.map (·.glue dc Y)) z ∘ dc.e₂ = z ∘ dc.e₂
  | [], _, _, _ => ⟨trivial, fun z _ => ⟨rfl, rfl⟩⟩
  | fc :: fcs, Xf, hfib, ⟨hU, hUs⟩ => by
    have hc := geoComp_glue dc hY (fun y hy => (hfib y hy).1) hU
    obtain ⟨hv, hf⟩ := glue_geoValid hY fcs (fun y => D.compFun (fc.inst y) '' Xf y)
      (fun y hy => (hfib y hy).2) hUs
    refine ⟨⟨hc, ?_⟩, fun z hz => ?_⟩
    · rw [image_glue]; exact hv
    · have hz' : D.compFun (fc.glue dc Y) z ∈
          prodSet dc Y (fun y => D.compFun (fc.inst y) '' Xf y) := by
        rw [← image_glue]; exact ⟨z, hz, rfl⟩
      obtain ⟨h₁, h₂⟩ := hf _ hz'
      simp only [List.map_cons, chainFun_cons]
      rw [compFun_glue_e₂] at h₁ h₂
      rw [compFun_glue_e₁ dc hz.1] at h₁
      exact ⟨h₁, h₂⟩

end SignedValuedData

end PseudoExp.Section2
