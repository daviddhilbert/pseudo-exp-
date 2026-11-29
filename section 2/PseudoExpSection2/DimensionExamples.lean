module

public import PseudoExpSection2.DimensionTheory

/-!
# Dimensions of `RV`-polydiscs and of sets in `KΔ`

In the setting `DimHyp`:

* `dimDef_rvPolydisc`: for `w ∈ KΔ^n` and `F ⊆ {1, …, n}`, the `RV`-polydisc
  `{x | lg(x_i) = w_i for all i, x_i = w_i for i ∈ F}` (Section 3's `rvPolydisc w F`) has dimension
  the number of coordinates `j ∉ F` with `w_j ≠ 0`. It contains `w`, so it is nonempty. The
  coordinates not frozen and not `0` range over open discs `lg⁻¹(w_j)`, which contain open
  intervals; the other coordinates are determined (`x_j = w_j`, since `lg(x) = 0` only at `0`).
* `dimDef_eq_zero_of_KΔ`: a nonempty definable set of tuples in `KΔ` has dimension `0`
  (`dimDef_le_zero_of_KΔ` without nonemptiness): its points lie in `dcl_T(K ∪ Δ)`.
* `definable_rvPolydisc`: the polydisc is `L_TK`-definable over `w`.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

variable {D : TKVFModel hT hexp M} {n : ℕ}

/-! ### Sets in `KΔ` -/

/-- A set of tuples in `KΔ` has projection dimension `0`. -/
theorem projectionDimension_eq_zero_of_KΔ (H : D.DimHyp) {A : Set (Fin n → M)}
    (hA : ∀ x ∈ A, ∀ j, x j ∈ D.KΔ) : projectionDimension A = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine projectionDimension_le_of_span H Set.finite_empty fun x hx =>
    ⟨0, Fin.elim0, le_rfl, fun i => D.KΔ_subset_dclKΔ _ (hA x hx i)⟩

/-- A definable set of tuples in `KΔ` has dimension at most `0`. -/
theorem dimDef_le_zero_of_KΔ (H : D.DimHyp) {A : Set (Fin n → M)}
    (hAd : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) A)
    (hA : ∀ x ∈ A, ∀ j, x j ∈ D.KΔ) : D.dimDef A ≤ 0 := by
  rcases A.eq_empty_or_nonempty with h | hne
  · rw [dimDef_eq_bot_of_eq_empty h]
    exact bot_le
  · rw [dimDef_eq_projectionDimension H hAd hne, projectionDimension_eq_zero_of_KΔ H hA]
    rfl

/-- A nonempty definable set of tuples in `KΔ` has dimension `0`. -/
theorem dimDef_eq_zero_of_KΔ (H : D.DimHyp) {A : Set (Fin n → M)}
    (hAd : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) A)
    (hne : A.Nonempty) (hA : ∀ x ∈ A, ∀ j, x j ∈ D.KΔ) : D.dimDef A = 0 := by
  rw [dimDef_eq_projectionDimension H hAd hne, projectionDimension_eq_zero_of_KΔ H hA]
  rfl

/-! ### `RV`-polydiscs -/

variable (D) in
/-- The `RV`-polydisc with `lg`-data `w` and frozen coordinates `F`; this is Section 3's
`rvPolydisc w F`. -/
@[expose] def rvPolydiscSet (w : Fin n → M) (F : Set (Fin n)) : Set (Fin n → M) :=
  {x | (fun i => D.lg (x i)) = w ∧ ∀ i ∈ F, x i = w i}

/-- The polydisc is `L_TK`-definable (over `w`). -/
theorem definable_rvPolydisc (w : Fin n → M) (F : Set (Fin n)) :
    letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) (D.rvPolydiscSet w F) := by
  classical
  let _ := D.toLTKStructure
  have hlg : ∀ i, (Set.univ : Set M).Definable (LTK L) {x : Fin n → M | D.lg (x i) = w i} := by
    intro i
    let t : (LTK L).Term (Fin n) := mulT hT.terms (appT .π (appT .vv (Term.var i)))
      (mulT hT.terms (appT .ac (Term.var i)) (invT hT.terms (appT .vv (Term.var i))))
    have ht : ∀ x : Fin n → M, t.realize x = D.lg (x i) := by
      intro x
      simp only [t, realize_mulT D.interprets_terms, realize_invT D.interprets_terms,
        realize_appT, Term.realize_var]
      rw [SignedValuedData.lg, div_eq_mul_inv]
      rfl
    have h1 := (t.definableFun_realize (M := M)).of_empty (A := Set.univ)
    have h2 := h1.ofPred_eq_const (Set.mem_univ (w i))
    simpa only [ht] using h2
  have hfr : ∀ i, (Set.univ : Set M).Definable (LTK L) {x : Fin n → M | i ∈ F → x i = w i} := by
    intro i
    by_cases hi : i ∈ F
    · simpa only [hi, true_imp_iff] using
        (Set.DefinableFun.proj (LTK L) (i := i)).ofPred_eq_const (Set.mem_univ (w i))
    · simpa only [hi, false_imp_iff, Set.ofPred_true] using
        (Set.definable_univ : (Set.univ : Set M).Definable (LTK L) (Set.univ : Set (Fin n → M)))
  convert (Set.definable_iInter_of_finite hlg).inter (Set.definable_iInter_of_finite hfr) using 1
  ext x
  simp only [rvPolydiscSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, funext_iff]

/-- There is `t > 0` with `|vv t| < 1`. -/
theorem exists_pos_abs_vv_lt_one (D : TKVFModel hT hexp M) : ∃ t : M, 0 < t ∧ |D.vv t| < 1 := by
  obtain ⟨x, hx, hx1⟩ := D.toSignedValuedData.exists_abs_vv_ne_one
  have hax : 0 < |x| := abs_pos.mpr hx
  have hvx : 0 < |D.vv x| := abs_pos.mpr (D.vv_ne_zero x hx)
  rcases lt_or_gt_of_ne hx1 with h | h
  · refine ⟨|x|, hax, ?_⟩
    rw [← D.toSignedValuedData.vv_abs, abs_abs, D.toSignedValuedData.vv_abs]
    exact h
  · refine ⟨|x|⁻¹, inv_pos.mpr hax, ?_⟩
    rw [D.toSignedValuedData.vv_inv hax.ne', D.toSignedValuedData.vv_abs, abs_inv]
    exact inv_lt_one_of_one_lt₀ (by rwa [abs_abs])

/-- Near `w ≠ 0` in `KΔ`, `lg` is constant: there is `δ > 0` with `lg y = w` when
`|y - w| < δ`. -/
theorem exists_lg_eq_of_near {w : M} (hw : w ∈ D.KΔ) (hw0 : w ≠ 0) :
    ∃ δ : M, 0 < δ ∧ ∀ y, |y - w| < δ → D.lg y = w := by
  obtain ⟨t, ht, htv⟩ := exists_pos_abs_vv_lt_one D
  have haw : 0 < |w| := abs_pos.mpr hw0
  refine ⟨t * |w|, mul_pos ht haw, fun y hy => ?_⟩
  rw [← D.toSignedValuedData.lg_of_mem_KΔ hw]
  refine D.toSignedValuedData.lg_eq_of_abs_vv_div_sub_one_lt hw0 ?_
  have h1 : |y / w - 1| ≤ t := by
    rw [show y / w - 1 = (y - w) / w by field_simp, abs_div]
    rw [div_le_iff₀ haw]
    exact hy.le
  have h2 : D.vv |y / w - 1| ≤ D.vv t := D.vv_mono h1
  rw [D.toSignedValuedData.vv_abs] at h2
  have h3 : D.vv t = |D.vv t| := by
    rw [← D.toSignedValuedData.vv_abs, abs_of_pos ht]
  rw [h3] at h2
  exact lt_of_le_of_lt h2 htv

/-- The projection dimension of an `RV`-polydisc is the number of coordinates `j ∉ F` with
`w_j ≠ 0`. -/
theorem projectionDimension_rvPolydisc (H : D.DimHyp) {w : Fin n → M} (hw : ∀ j, w j ∈ D.KΔ)
    (F : Set (Fin n)) :
    projectionDimension (D.rvPolydiscSet w F) = {j | j ∉ F ∧ w j ≠ 0}.ncard := by
  classical
  set G : Set (Fin n) := {j | j ∉ F ∧ w j ≠ 0} with hG
  let eqv : G ≃ Fin (Nat.card G) := Finite.equivFin G
  let e : Fin (Nat.card G) → Fin n := fun k => (eqv.symm k).val
  have he : Function.Injective e := fun k k' h => eqv.symm.injective (Subtype.ext h)
  have hncard : G.ncard = Nat.card G := (Nat.card_coe_set_eq G).symm
  rw [hncard]
  apply le_antisymm
  · -- the coordinates outside `G` are `w_i ∈ KΔ`
    refine projectionDimension_le_of_span H Set.finite_empty fun x hx =>
      ⟨Nat.card G, x ∘ e, le_rfl, fun i => ?_⟩
    by_cases hi : i ∈ G
    · refine D.subset_dclKΔ _ (Or.inr ⟨eqv ⟨i, hi⟩, ?_⟩)
      show x (eqv.symm (eqv ⟨i, hi⟩)).val = x i
      rw [Equiv.symm_apply_apply]
    · have hxi : x i = w i := by
        simp only [hG, Set.mem_ofPred_eq, not_and, not_not] at hi
        by_cases hF : i ∈ F
        · exact hx.2 i hF
        · have hw0 := hi hF
          have hlg : D.lg (x i) = 0 := by rw [← hw0]; exact congrFun hx.1 i
          by_contra hne
          exact D.toSignedValuedData.lg_ne_zero (fun h => hne (by rw [h, hw0])) hlg
      rw [hxi]
      exact D.KΔ_subset_dclKΔ _ (hw i)
  · -- the projection to `G` contains a box around `w`
    have hδ : ∀ k, ∃ δ : M, 0 < δ ∧ ∀ y, |y - w (e k)| < δ → D.lg y = w (e k) :=
      fun k => exists_lg_eq_of_near (hw (e k)) (eqv.symm k).2.2
    choose δ hδpos hδ using hδ
    let box : Set (Fin (Nat.card G) → M) := {v | ∀ k, w (e k) - δ k < v k ∧ v k < w (e k) + δ k}
    have hopen : IsOpen box := by
      have : box = ⋂ k, (fun v : Fin (Nat.card G) → M => v k) ⁻¹' Set.Ioo (w (e k) - δ k) (w (e k) + δ k) := by
        ext v
        simp only [box, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioo]
      rw [this]
      exact isOpen_iInter_of_finite fun k => isOpen_Ioo.preimage (continuous_apply k)
    have hsub : box ⊆ coordinateProjection ⟨e, he⟩ '' D.rvPolydiscSet w F := by
      intro v hv
      let x : Fin n → M := fun i => if hi : i ∈ G then v (eqv ⟨i, hi⟩) else w i
      refine ⟨x, ⟨funext fun i => ?_, fun i hi => ?_⟩, funext fun k => ?_⟩
      · by_cases hiG : i ∈ G
        · simp only [x, hiG, ↓reduceDIte]
          have hk : e (eqv ⟨i, hiG⟩) = i := by
            show (eqv.symm (eqv ⟨i, hiG⟩)).val = i
            rw [Equiv.symm_apply_apply]
          have hb := hv (eqv ⟨i, hiG⟩)
          have := hδ (eqv ⟨i, hiG⟩) (v (eqv ⟨i, hiG⟩)) (by
            rw [abs_sub_lt_iff]
            constructor <;> linarith [hb.1, hb.2])
          rwa [hk] at this
        · simp only [x, hiG, ↓reduceDIte]
          exact D.toSignedValuedData.lg_of_mem_KΔ (hw i)
      · have hiG : i ∉ G := fun h => h.1 hi
        simp only [x, hiG, ↓reduceDIte]
      · simp only [coordinateProjection, Function.comp_apply, Function.Embedding.coeFn_mk, x, e,
          Subtype.coe_prop, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
    have hw0 : (fun k => w (e k)) ∈ box := fun k => ⟨by linarith [hδpos k], by linarith [hδpos k]⟩
    exact le_projectionDimension ⟨⟨e, he⟩, ⟨_, interior_maximal hsub hopen hw0⟩⟩

/-- **The dimension of an `RV`-polydisc**: for `w ∈ KΔ^n`, the polydisc with `lg`-data `w` and
frozen coordinates `F` (Section 3's `rvPolydisc w F`) has dimension the number of coordinates
`j ∉ F` with `w_j ≠ 0`. -/
theorem dimDef_rvPolydisc (H : D.DimHyp) {w : Fin n → M} (hw : ∀ j, w j ∈ D.KΔ)
    (F : Set (Fin n)) :
    D.dimDef (D.rvPolydiscSet w F) = ({j | j ∉ F ∧ w j ≠ 0}.ncard : ℕ) := by
  have hne : (D.rvPolydiscSet w F).Nonempty :=
    ⟨w, funext fun i => D.toSignedValuedData.lg_of_mem_KΔ (hw i), fun _ _ => rfl⟩
  rw [dimDef_eq_projectionDimension H (definable_rvPolydisc w F) hne,
    projectionDimension_rvPolydisc H hw F]

end TKVFModel

end PseudoExp.Section2
