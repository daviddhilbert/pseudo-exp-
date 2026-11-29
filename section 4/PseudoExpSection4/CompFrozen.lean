module

public import PseudoExpSection4.Prop46

/-!
# The frozen coordinates of the image of a component

For a component `c` (coordinate `i`, slot `s`, focus `λ`) valid on an `RV`-pullback `X`, and
`x ∈ X`, the frozen coordinates of `c(X)` over `lgv (c x)` are those of `X` over `lgv x`, together
with `i` when `x` lies in the locus and `x_i − λ(x) = 0` (`GeoComp.frozen_image_eq`).
Section 3 proves the inclusion `⊇` (`GeoComp.frozen_image`); the other inclusion is shown by
moving a point of the polydisc in one coordinate while keeping the image in the same fiber.
-/

@[expose] public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 PseudoExp.Section4
  Polynomial SignedValuedData

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace SignedValuedData

variable {M' : Type*} [Field M'] [LinearOrder M'] [IsStrictOrderedRing M'] (D : SignedValuedData M')

/-- There is a unit `u ∈ 1 + 𝔪` with `u ≠ 1`. -/
theorem exists_oneAdd_ne_one : ∃ u : M', |D.vv (u - 1)| < 1 ∧ u ≠ 1 := by
  obtain ⟨x, hx0, hx⟩ := D.exists_abs_vv_ne_one
  rcases lt_or_gt_of_ne hx with h | h
  · exact ⟨1 + x, by rw [add_sub_cancel_left]; exact h, by intro e; apply hx0; linarith⟩
  · refine ⟨1 + x⁻¹, ?_, ?_⟩
    · rw [add_sub_cancel_left, D.vv_inv]
      rw [abs_inv]; exact inv_lt_one_of_one_lt₀ h
      exact hx0
    · intro e; apply inv_ne_zero hx0; linarith

/-- A nonzero element has another element with the same `lg`. -/
theorem exists_ne_lg_eq {x : M'} (hx : x ≠ 0) : ∃ t, D.lg t = D.lg x ∧ t ≠ x := by
  obtain ⟨u, hu, hu1⟩ := D.exists_oneAdd_ne_one
  refine ⟨x * u, by rw [D.lg_mul, D.lg_eq_one_of hu, mul_one], fun e => hu1 ?_⟩
  have : x * u = x * 1 := by rw [e, mul_one]
  exact mul_left_cancel₀ hx this

end SignedValuedData

namespace TKVFModel

variable {D : TKVFModel hT hexp M} {N : ℕ}

open SignedValuedData in
/-- **The frozen coordinates of the image of a component.** -/
theorem _root_.PseudoExp.Section2.SignedValuedData.GeoComp.frozen_image_eq {X : Set (Fin N → M)} {c : SComp M N}
    (hc : D.GeoComp X c) (hX : D.IsRVPullback X) {x : Fin N → M} (hx : x ∈ X) :
    D.frozen (D.compFun c '' X) (D.lgv (D.compFun c x)) =
      D.frozen X (D.lgv x) ∪ {j | j = c.coord ∧ x ∈ c.locus ∧ x c.coord - c.focus x = 0} := by
  classical
  apply le_antisymm
  · intro j hj
    by_contra hno
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and] at hno
    obtain ⟨hjX, hjc⟩ := hno
    have hjs : j ≠ c.slot := fun h => hjX (by
      rw [h]; intro y hy _
      simp only [lgv, hc.slot_zero y hy, hc.slot_zero x hx, D.lg_zero])
    -- a point of the polydisc of `x` whose image differs from `c x` only in `j`
    have hpoly : ∀ x' : Fin N → M, D.lgv x' = D.lgv x →
        (∀ k ∈ D.frozen X (D.lgv x), x' k = D.lgv x k) → x' ∈ X := fun x' h1 h2 =>
      hX.hullPolydisc_subset hx ⟨h1, h2⟩
    by_cases hjc' : j = c.coord
    · subst hjc'
      -- coordinate `i` is not frozen in the image
      by_cases hxl : x ∈ c.locus
      · have hd : x c.coord - c.focus x ≠ 0 := fun h0 => hjc rfl hxl h0
        obtain ⟨u, hu, hu1⟩ := D.toSignedValuedData.exists_oneAdd_ne_one
        set x' := Function.update x c.coord (c.focus x + (x c.coord - c.focus x) * u)
        have hfoc : D.lg (c.focus x) = D.lg (x c.coord) :=
          hc.focus_mem x hxl (D.subset_rvHull X hx)
        have hx0 := hc.coord_ne_zero hxl (D.subset_rvHull X hx)
        have hlt := abs_vv_sub_focus_lt (D := D.toSignedValuedData) hx0 hfoc
        have hlgx' : D.lg (x' c.coord) = D.lg (x c.coord) := by
          simp only [x', Function.update_self]
          rw [← hfoc]
          have hf0 : c.focus x ≠ 0 := by
            intro h0; rw [h0, D.lg_zero] at hfoc
            exact hx0 (D.lg_eq_zero_iff.mp hfoc.symm)
          rw [add_comm]
          refine (D.toSignedValuedData.lg_add_eq_iff hf0).mpr ?_
          rw [D.vv_mul, D.toSignedValuedData.vv_eq_one_of hu, mul_one,
            abs_vv_eq_of_lg_eq (D := D.toSignedValuedData) hfoc]
          exact hlt
        have hlv : D.lgv x' = D.lgv x := by
          funext k
          by_cases hk : k = c.coord
          · subst hk; exact hlgx'
          · simp [lgv, x', Function.update_of_ne hk]
        have hx'X : x' ∈ X := hpoly x' hlv fun k hk => by
          have hkc : k ≠ c.coord := fun h => hc.not_frozen x hxl (D.subset_rvHull X hx) (h ▸ hk)
          simp only [x', Function.update_of_ne hkc]
          exact hk x hx rfl
        have hx'l : x' ∈ c.locus :=
          hc.mem_locus_of_lgv_eq hxl (D.subset_rvHull X hx) (D.subset_rvHull X hx'X) hlv
        have hfoc' : c.focus x' = c.focus x :=
          hc.focus_dep x' x (fun k hk _ => by simp [x', Function.update_of_ne hk]) hlgx'
        have hy' := hj (D.compFun c x') ⟨x', hx'X, rfl⟩ (by
          rw [lgv_compFun_of_mem hc hx'l, lgv_compFun_of_mem hc hxl, hfoc', hlgx']
          congr 2
          simp only [x', Function.update_self]
          rw [show c.focus x + (x c.coord - c.focus x) * u - c.focus x =
            (x c.coord - c.focus x) * u by ring, D.lg_mul,
            D.toSignedValuedData.lg_eq_one_of hu, mul_one])
        rw [compFun_coord_of_mem c hc.slot_ne hx'l, hfoc'] at hy'
        simp only [lgv, compFun_coord_of_mem c hc.slot_ne hxl, x', Function.update_self] at hy'
        rw [show c.focus x + (x c.coord - c.focus x) * u - c.focus x =
          (x c.coord - c.focus x) * u by ring] at hy'
        -- `y'_i = (x_i − λ) u` and `lg` of it is `x_i − λ` up to `lg`; compare with `c x`
        have hfr := hj (D.compFun c x) ⟨x, hx, rfl⟩ rfl
        simp only [lgv, compFun_coord_of_mem c hc.slot_ne hxl] at hfr
        rw [← hfr] at hy'
        exact hu1 (mul_left_cancel₀ hd (by rw [hy', mul_one]))
      · have hxc0 : x c.coord ≠ 0 := by
          intro h0; apply hjX
          intro y hy hyx
          have : D.lg (y c.coord) = D.lg (x c.coord) := congrFun hyx c.coord
          rw [h0, D.lg_zero] at this
          simp only [lgv, h0, D.lg_zero]
          exact D.lg_eq_zero_iff.mp this
        obtain ⟨t, ht, htx⟩ := D.toSignedValuedData.exists_ne_lg_eq hxc0
        set x' := Function.update x c.coord t
        have hlv : D.lgv x' = D.lgv x := by
          funext k
          by_cases hk : k = c.coord
          · subst hk; simp [lgv, x', ht]
          · simp [lgv, x', Function.update_of_ne hk]
        have hx'X : x' ∈ X := hpoly x' hlv fun k hk => by
          by_cases hkc : k = c.coord
          · exact absurd (hkc ▸ hk) hjX
          · simp only [x', Function.update_of_ne hkc]; exact hk x hx rfl
        have hx'l : x' ∉ c.locus := fun h =>
          hxl (hc.mem_locus_of_lgv_eq h (D.subset_rvHull X hx'X) (D.subset_rvHull X hx) hlv.symm)
        have hy' := hj (D.compFun c x') ⟨x', hx'X, rfl⟩ (by
          rw [lgv_compFun_of_not_mem hc hx'l, lgv_compFun_of_not_mem hc hxl, hlv]
          simp [x', ht])
        rw [compFun_coord_of_not_mem c hc.slot_ne hx'l] at hy'
        have hfr := hj (D.compFun c x) ⟨x, hx, rfl⟩ rfl
        rw [compFun_coord_of_not_mem c hc.slot_ne hxl] at hfr
        simp only [x', Function.update_self] at hy'
        exact htx (hy'.trans hfr.symm)
    · -- a coordinate `j ∉ {i, s}` not frozen in `X` is not frozen in the image
      have hxj0 : x j ≠ 0 := by
        intro h0; apply hjX
        intro y hy hyx
        have : D.lg (y j) = D.lg (x j) := congrFun hyx j
        rw [h0, D.lg_zero] at this
        simp only [lgv, h0, D.lg_zero]
        exact D.lg_eq_zero_iff.mp this
      obtain ⟨t, ht, htx⟩ := D.toSignedValuedData.exists_ne_lg_eq hxj0
      set x₁ := Function.update x j t
      have hlv₁ : D.lgv x₁ = D.lgv x := by
        funext k
        by_cases hk : k = j
        · subst hk; simp [lgv, x₁, ht]
        · simp [lgv, x₁, Function.update_of_ne hk]
      by_cases hxl : x ∈ c.locus
      · -- correct the coordinate `i` so that the image stays in the fiber
        set x' := Function.update x₁ c.coord (x c.coord - c.focus x + c.focus x₁)
        have hfoc : D.lg (c.focus x) = D.lg (x c.coord) :=
          hc.focus_mem x hxl (D.subset_rvHull X hx)
        have hx₁X : x₁ ∈ X := hpoly x₁ hlv₁ fun k hk => by
          by_cases hkj : k = j
          · exact absurd (hkj ▸ hk) hjX
          · simp only [x₁, Function.update_of_ne hkj]; exact hk x hx rfl
        have hx₁l : x₁ ∈ c.locus :=
          hc.mem_locus_of_lgv_eq hxl (D.subset_rvHull X hx) (D.subset_rvHull X hx₁X) hlv₁
        have hfoc₁ : D.lg (c.focus x₁) = D.lg (x c.coord) := by
          rw [hc.focus_mem x₁ hx₁l (D.subset_rvHull X hx₁X)]
          exact congrFun hlv₁ c.coord
        have hx0 := hc.coord_ne_zero hxl (D.subset_rvHull X hx)
        have hlt := abs_vv_sub_focus_lt (D := D.toSignedValuedData) hx0 hfoc
        have hlgx' : D.lg (x' c.coord) = D.lg (x c.coord) := by
          simp only [x', Function.update_self]
          rw [← hfoc₁]
          have hf0 : c.focus x₁ ≠ 0 := by
            intro h0; rw [h0, D.lg_zero] at hfoc₁; exact hx0 (D.lg_eq_zero_iff.mp hfoc₁.symm)
          refine (D.toSignedValuedData.lg_add_eq_iff hf0).mpr ?_
          rw [abs_vv_eq_of_lg_eq (D := D.toSignedValuedData) hfoc₁]
          exact hlt
        have hlv : D.lgv x' = D.lgv x := by
          funext k
          by_cases hk : k = c.coord
          · subst hk; exact hlgx'
          · simp only [lgv, x', Function.update_of_ne hk]; exact congrFun hlv₁ k
        have hx'X : x' ∈ X := hpoly x' hlv fun k hk => by
          have hkc : k ≠ c.coord := fun h => hc.not_frozen x hxl (D.subset_rvHull X hx) (h ▸ hk)
          by_cases hkj : k = j
          · exact absurd (hkj ▸ hk) hjX
          · simp only [x', x₁, Function.update_of_ne hkc, Function.update_of_ne hkj]
            exact hk x hx rfl
        have hx'l : x' ∈ c.locus :=
          hc.mem_locus_of_lgv_eq hxl (D.subset_rvHull X hx) (D.subset_rvHull X hx'X) hlv
        have hfoc' : c.focus x' = c.focus x₁ :=
          hc.focus_dep x' x₁ (fun k hk _ => by simp [x', Function.update_of_ne hk])
            (hlgx'.trans (congrFun hlv₁ c.coord).symm)
        have hcoord' : D.compFun c x' c.coord = D.compFun c x c.coord := by
          rw [compFun_coord_of_mem c hc.slot_ne hx'l, compFun_coord_of_mem c hc.slot_ne hxl,
            hfoc']
          simp [x']
        have hy' := hj (D.compFun c x') ⟨x', hx'X, rfl⟩ (by
          rw [lgv_compFun_of_mem hc hx'l, lgv_compFun_of_mem hc hxl, hlv, hlgx']
          rw [← compFun_coord_of_mem c hc.slot_ne hx'l, ← compFun_coord_of_mem c hc.slot_ne hxl,
            hcoord'])
        have hfr := hj (D.compFun c x) ⟨x, hx, rfl⟩ rfl
        rw [compFun_of_ne c _ hjc' hjs] at hy' hfr
        simp only [x', x₁, Function.update_of_ne hjc', Function.update_self] at hy'
        exact htx (hy'.trans hfr.symm)
      · have hx₁X : x₁ ∈ X := hpoly x₁ hlv₁ fun k hk => by
          by_cases hkj : k = j
          · exact absurd (hkj ▸ hk) hjX
          · simp only [x₁, Function.update_of_ne hkj]; exact hk x hx rfl
        have hx₁l : x₁ ∉ c.locus := fun h =>
          hxl (hc.mem_locus_of_lgv_eq h (D.subset_rvHull X hx₁X) (D.subset_rvHull X hx)
            hlv₁.symm)
        have hy' := hj (D.compFun c x₁) ⟨x₁, hx₁X, rfl⟩ (by
          rw [lgv_compFun_of_not_mem hc hx₁l, lgv_compFun_of_not_mem hc hxl, hlv₁]
          simp [x₁, Function.update_of_ne (Ne.symm hjc')])
        have hfr := hj (D.compFun c x) ⟨x, hx, rfl⟩ rfl
        rw [compFun_of_ne c _ hjc' hjs] at hy' hfr
        simp only [x₁, Function.update_self] at hy'
        exact htx (hy'.trans hfr.symm)
  · intro j hj
    rcases hj with hj | ⟨rfl, hxl, h0⟩
    · exact hc.frozen_image hx hj
    · rintro _ ⟨x', hx', rfl⟩ hl
      obtain ⟨hl', hC⟩ := hc.same_fiber hx hx' hl
      have hx'l := hC.mpr hxl
      have := congrFun hl c.coord
      simp only [lgv, compFun_coord_of_mem c hc.slot_ne hx'l,
        compFun_coord_of_mem c hc.slot_ne hxl, h0, D.lg_zero] at this ⊢
      exact D.lg_eq_zero_iff.mp this

end TKVFModel

end PseudoExp.Section2
