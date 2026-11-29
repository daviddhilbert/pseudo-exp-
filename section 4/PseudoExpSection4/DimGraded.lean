module

public import PseudoExpSection4.RelUnary
public import PseudoExpSection2.DimensionUpper

/-!
# Dimension of `RV`-pullbacks; Proposition 4.6 for `VF_n`

With Section 2's dimension theory (Remark 2.21, under `DimHyp`):

* `card_compl_frozenFS_le_dimDef`: in an `RV`-pullback `X`, a polydisc with `d` coordinates not
  frozen gives `d ≤ dim X`. The polydisc projects onto the coordinates not frozen with image
  containing an open box, since each open disc `{t | lg t = lg c}`, `c ≠ 0`, contains an open
  interval around `c`.
* `Hyp4.prop_4_6_graded`: every object of `VF_n` is isomorphic to `𝕃U` with `U ∈ Λ[≤ n]`.
-/

@[expose] public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 PseudoExp.Section4
  SignedValuedData

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

variable {D : TKVFModel hT hexp M} {S : Set M}

/-- An open disc `{t | lg t = lg c}`, `c ≠ 0`, contains an open interval around `c`. -/
theorem exists_Ioo_subset_disc {c : M} (hc : c ≠ 0) :
    ∃ ε > 0, Set.Ioo (c - ε) (c + ε) ⊆ {t | D.lg t = D.lg c} := by
  obtain ⟨u, hu, hu1⟩ := D.toSignedValuedData.exists_oneAdd_ne_one
  have hm : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  refine ⟨|c * (u - 1)|, abs_pos.mpr (mul_ne_zero hc hm), fun t ht => ?_⟩
  have ht' : |t - c| < |c * (u - 1)| := by
    rw [abs_sub_lt_iff]; constructor <;> linarith [ht.1, ht.2]
  show D.lg t = D.lg c
  refine (D.lg_eq_lg_iff hc).mpr (lt_of_le_of_lt (D.abs_vv_le_of_abs_le ht'.le) ?_)
  rw [D.vv_mul, abs_mul]
  exact mul_lt_of_lt_one_right (abs_pos.mpr (D.vv_ne_zero _ hc)) hu

/-- **A polydisc with `d` coordinates not frozen has projection dimension at least `d`.** -/
theorem card_le_projectionDimension_hull {N : ℕ} {X : Set (Fin N → M)} {x : Fin N → M}
    (hx : x ∈ X) :
    (frozenFS D X x)ᶜ.card ≤ projectionDimension (D.hullPolydisc X x) := by
  classical
  set F := frozenFS D X x
  -- the coordinates not frozen are nonzero
  have hnz : ∀ l, l ∉ F → x l ≠ 0 := by
    intro l hl h0
    apply hl
    rw [mem_frozenFS]
    intro y hy hyx
    have : D.lg (y l) = D.lg (x l) := congrFun hyx l
    rw [h0, D.lg_zero] at this
    simp only [lgv, h0, D.lg_zero]
    exact D.lg_eq_zero_iff.mp this
  choose ε hε hsub using fun r : Fin Fᶜ.card =>
    D.exists_Ioo_subset_disc (hnz _ (enumC_mem F r))
  let e : Fin Fᶜ.card ↪ Fin N := (Fᶜ.orderEmbOfFin rfl).toEmbedding
  have he : ∀ r, e r = enumC F r := fun r => rfl
  refine le_projectionDimension ⟨e, ?_⟩
  let B : Set (Fin Fᶜ.card → M) :=
    Set.pi Set.univ fun r => Set.Ioo (x (enumC F r) - ε r) (x (enumC F r) + ε r)
  have hBo : IsOpen B := isOpen_set_pi Set.finite_univ fun r _ => isOpen_Ioo
  have hBx : (fun r => x (enumC F r)) ∈ B := fun r _ =>
    ⟨by linarith [hε r], by linarith [hε r]⟩
  refine ⟨_, interior_mono ?_ (hBo.interior_eq.symm ▸ hBx)⟩
  intro t ht
  -- the point with coordinates `t` off `F` and `x` on `F`
  let y : Fin N → M := fun l =>
    if hl : l ∉ F then t (Classical.choose (exists_enumC F hl)) else x l
  have hyF : ∀ l, l ∈ F → y l = x l := fun l hl => by simp [y, hl]
  have hye : ∀ r, y (enumC F r) = t r := fun r => by
    have hl := enumC_mem F r
    simp only [y, hl, not_false_eq_true, dite_true]
    congr 1
    exact enumC_injective F (Classical.choose_spec (exists_enumC F hl))
  refine ⟨y, ⟨funext fun l => ?_, fun l hl => ?_⟩, funext fun r => by
    simp only [coordinateProjection, Function.comp_apply, he, hye]⟩
  · by_cases hl : l ∈ F
    · simp only [lgv, hyF l hl]
    · obtain ⟨r, rfl⟩ := exists_enumC F hl
      simp only [lgv, hye]
      exact hsub r (ht r (Set.mem_univ _))
  · have hlF : l ∈ F := mem_frozenFS.mpr hl
    rw [hyF l hlF]
    exact hl x hx rfl

/-- **In an `RV`-pullback, the number of coordinates not frozen is at most the dimension.** -/
theorem card_compl_frozenFS_le_dimDef (H : D.DimHyp) {N : ℕ} {X : Set (Fin N → M)}
    (hX : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) X)
    (hpb : D.IsRVPullback X) {x : Fin N → M} (hx : x ∈ X) :
    ((frozenFS D X x)ᶜ.card : WithBot ℕ) ≤ D.dimDef X := by
  rw [dimDef_eq_projectionDimension H hX ⟨x, hx⟩]
  exact WithBot.coe_le_coe.mpr ((card_le_projectionDimension_hull hx).trans
    (projectionDimension_mono (hpb.hullPolydisc_subset hx)))

end TKVFModel

end PseudoExp.Section2
