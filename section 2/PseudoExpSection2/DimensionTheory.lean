module

public import PseudoExpSection2.DimensionRank
public import PseudoExpSection2.NewPointExtension

/-!
# Remark 2.21: dimension of definable sets

The setting is an `ω`-saturated model of `TKVF` with the cited hypotheses of Lemma 2.20, bundled
as `DimHyp`. "Definable" is `L_TK`-definable with parameters. All results rest on the rank toolkit
(`DimensionRank`).

* **`dim = dim_VF`** (`dimDef_eq_projectionDimension`). For a nonempty definable `A ⊆ VF^n`,
  `dim(A)` is the projection dimension of `A` itself: the fibers of a `K`-partition lie in `A`,
  and a generic point of `A` (from (*)) gives a fiber of that dimension (`VFDimRankBound`).
  `dim(∅) = ⊥` (`dimDef_eq_bot_of_eq_empty`).
* **Remark 2.21 (b), lower bound** (`dimDef_le_of_isDefInj`). A definable injection
  `A → VF^k × K^l` (`IsDefInj`) gives `dim(A) ≤ k`: a generic point of `A` lies in `cl_S` of the
  `k` field coordinates of its image.
* **Behaviour of `dim`**:
  `dimDef_image_le` (`dim f(A) ≤ dim A` for a definable map `f`),
  `dimDef_le_of_injOn` (`dim A ≤ dim B` if a definable map is injective on `A` with image in `B`),
  `dimDef_eq_of_bijOn` (invariance under definable bijections),
  `dimDef_mono`, `dimDef_union`,
  `dimDef_fibration_le` (if `pr(C) ⊆ A` and every fiber of `C` over `A` has dimension `≤ k`, then
  `dim C ≤ dim A + k`), `dimDef_fibration_eq` (fibers of dimension exactly `k`), and
  `dimDef_prod`.

The definable maps are total maps `f : VF^n → VF^n'` with `L_TK`-definable graph
`{(x, y) | y = f(x)}`, written with `Fin n ⊕ Fin n'` coordinates.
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

variable (D : TKVFModel hT hexp M)

/-- The setting of the dimension theory: an `ω`-saturated model of `TKVF`, and the cited
hypotheses of Lemma 2.20 (those of Theorem 2.13, the monotonicity theorem `TermContinuity` and
the rank characterization `VFDimRankBound`). -/
structure DimHyp : Prop where
  sat : letI := D.toLTKStructure; SaturatedExtension.IsSat (L := LTK L) M Cardinal.aleph0
  qe : ∃ Tconvex : (convexLanguage L).Theory, TConvexQE hT Tconvex
  res : ResidualStep hT hexp
  val : ValuationalStep hT hexp
  cont : TermContinuity hT
  rank : D.VFDimRankBound

variable {D}

/-- Statement (*) holds under `DimHyp`. -/
theorem DimHyp.star (H : D.DimHyp) : D.MaxIdealNotInDcl := by
  obtain ⟨_, hTc⟩ := H.qe
  exact D.maxIdealNotInDcl_saturated H.sat hTc H.res H.val H.cont

/-- The claim about `K ∪ Δ` holds under `DimHyp`. -/
theorem DimHyp.genericPointKΔ (H : D.DimHyp) : D.GenericPointKΔ :=
  D.genericPointKΔ_of_maxIdealNotInDcl H.star H.rank

/-- A set definable with parameters is definable over a finite set of parameters. -/
theorem exists_finite_of_definable {α : Type*} {s : Set (α → M)}
    (h : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) s) :
    ∃ A0 : Set M, A0.Finite ∧ (letI := D.toLTKStructure; A0.Definable (LTK L) s) := by
  let _ := D.toLTKStructure
  obtain ⟨A0, -, h0⟩ := Set.definable_iff_finitely_definable.mp h
  exact ⟨A0, A0.finite_toSet, h0⟩

variable {n n' : ℕ}

/-! ### Spans bound the projection dimension -/

/-- If every point of `A` lies in `cl_S` of at most `k` points, then `dim_VF(A) ≤ k`: a generic
point (from (*)) and Steinitz. -/
theorem projectionDimension_le_of_span (H : D.DimHyp) {S : Set M} (hS : S.Finite) {k : ℕ}
    {A : Set (Fin n → M)}
    (h : ∀ x ∈ A, ∃ (k' : ℕ) (w : Fin k' → M), k' ≤ k ∧ ∀ i, x i ∈ D.dclKΔ (S ∪ Set.range w)) :
    projectionDimension A ≤ k := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · rw [projectionDimension_eq_zero_of_subsingleton Set.subsingleton_empty]
    exact Nat.zero_le _
  obtain ⟨x, hx, e, he⟩ := exists_indep H.star hS hne
  obtain ⟨k', w, hk', hw⟩ := h x hx
  exact (D.indep_le H.rank he fun j => hw (e j)).trans hk'

/-- A point of a set definable over a finite `A0 ⊆ S` lies in `cl_S` of at most `dim_VF(A)` of
its coordinates. -/
theorem exists_span_of_hyp (H : D.DimHyp) {A0 : Set M} (hA0 : A0.Finite) {A : Set (Fin n → M)}
    (hA : letI := D.toLTKStructure; A0.Definable (LTK L) A) {x : Fin n → M} (hx : x ∈ A)
    {S : Set M} (hS : A0 ⊆ S) :
    ∃ (d : ℕ) (w : Fin d → M), d ≤ projectionDimension A ∧
      ∀ i, x i ∈ D.dclKΔ (S ∪ Set.range w) := by
  obtain ⟨_, hTc⟩ := H.qe
  obtain ⟨d, e, hd, he⟩ := exists_span hTc H.res H.val H.rank hA0 hA hx hS
  exact ⟨d, x ∘ e, hd, he⟩

/-- `cl_S(X) ⊆ cl_S(Y)` when `X ⊆ cl_S(Y)`. -/
theorem dclKΔ_union_le {S X Y : Set M} (h : X ⊆ D.dclKΔ (S ∪ Y)) :
    D.dclKΔ (S ∪ X) ≤ D.dclKΔ (S ∪ Y) := by
  refine D.dclKΔ_le ?_
  rintro z (hz | hz)
  · exact D.subset_dclKΔ _ (Or.inl hz)
  · exact h hz

/-! ### `dim = dim_VF` -/

/-- `dim(∅) = ⊥`. -/
theorem dimDef_eq_bot_of_eq_empty {A : Set (Fin n → M)} (h : A = ∅) : D.dimDef A = ⊥ := by
  subst h
  unfold dimDef
  split_ifs with hP
  · unfold KPartition.dim maxDim
    simp
  · rfl

/-- **`dim = dim_VF`**: in the setting `DimHyp`, the dimension of a nonempty definable set
`A ⊆ VF^n` (Remark 2.21 (a)) is the projection dimension of `A`. -/
theorem dimDef_eq_projectionDimension (H : D.DimHyp) {A : Set (Fin n → M)}
    (hA : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) A) (hne : A.Nonempty) :
    D.dimDef A = projectionDimension A := by
  classical
  obtain ⟨_, hTc⟩ := H.qe
  obtain ⟨A0, hA0, hA0d⟩ := D.exists_finite_of_definable hA
  obtain ⟨P, hP⟩ := D.exists_kPartition_of_definable hTc H.res H.val hA0 hA0d
  rw [remark_2_21_a H.genericPointKΔ P]
  apply le_antisymm
  · unfold KPartition.dim maxDim
    refine Finset.max_le fun k hk => ?_
    obtain ⟨-, x, -, rfl⟩ := Finset.mem_filter.mp hk
    exact WithBot.coe_le_coe.mpr (projectionDimension_mono fun _ h => h.1)
  · obtain ⟨x, hx, e, he⟩ := exists_indep H.star hA0 hne
    have h1 := P.indep_le_fiber H.rank hx (hP.trans (D.subset_dclKΔ A0)) e he
    refine le_trans (WithBot.coe_le_coe.mpr h1) ?_
    unfold KPartition.dim maxDim
    exact Finset.le_max (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (projectionDimension_le_arity _)), x, hx, rfl⟩)

/-- For definable `A`: `dim(A) = ⊥` if and only if `A` is empty. -/
theorem dimDef_eq_bot_iff (H : D.DimHyp) {A : Set (Fin n → M)}
    (hA : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) A) :
    D.dimDef A = ⊥ ↔ A = ∅ := by
  refine ⟨fun h => ?_, dimDef_eq_bot_of_eq_empty⟩
  by_contra hne
  rw [dimDef_eq_projectionDimension H hA (Set.nonempty_iff_ne_empty.mpr hne)] at h
  exact WithBot.coe_ne_bot h

/-! ### Definable maps and definable closure -/

section Maps

variable {α β : Type*} [Finite α] [Finite β]

omit [Finite β] in
/-- The image of a set definable over `A0` under a map with graph definable over `A0`. -/
theorem definable_image {A0 : Set M} {A : Set (α → M)} {f : (α → M) → β → M}
    (hA : letI := D.toLTKStructure; A0.Definable (LTK L) A)
    (hf : letI := D.toLTKStructure; A0.Definable (LTK L) {v : α ⊕ β → M | v ∘ Sum.inr = f (v ∘ Sum.inl)}) :
    letI := D.toLTKStructure; A0.Definable (LTK L) (f '' A) := by
  let _ := D.toLTKStructure
  have hS : A0.Definable (LTK L)
      ({v : β ⊕ α → M | v ∘ Sum.swap ∈ {v : α ⊕ β → M | v ∘ Sum.inr = f (v ∘ Sum.inl)}} ∩
        {v : β ⊕ α → M | v ∘ Sum.inr ∈ A}) :=
    (hf.preimage_comp Sum.swap).inter (hA.preimage_comp Sum.inr)
  convert hS.exists_of_finite using 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, rfl, hx⟩
  · rintro ⟨x, hxy, hx⟩
    exact ⟨x, hx, hxy.symm⟩

/-- The coordinates of `f(x)` lie in `cl_S(x)` when the graph of `f` is definable over a finite
`S`. -/
theorem mem_dclKΔ_of_graph (H : D.DimHyp) {S : Set M} (hS : S.Finite) {k : ℕ}
    {f : (α → M) → Fin k → M}
    (hf : letI := D.toLTKStructure; S.Definable (LTK L) {v : α ⊕ Fin k → M | v ∘ Sum.inr = f (v ∘ Sum.inl)})
    (x : α → M) (j : Fin k) : f x j ∈ D.dclKΔ (S ∪ Set.range x) := by
  obtain ⟨_, hTc⟩ := H.qe
  exact mem_dclKΔ_of_unique hTc H.res H.val H.rank hS hf (fun y' => by
    simp only [Set.mem_ofPred_eq, Sum.elim_comp_inr, Sum.elim_comp_inl]) j

/-- The coordinates of `x ∈ A` lie in `cl_S(f(x))` when `f` is injective on `A`, and `A` and the
graph of `f` are definable over a finite `S`. -/
theorem mem_dclKΔ_of_injOn (H : D.DimHyp) {S : Set M} (hS : S.Finite) {k : ℕ}
    {A : Set (Fin k → M)} {f : (Fin k → M) → β → M}
    (hA : letI := D.toLTKStructure; S.Definable (LTK L) A)
    (hf : letI := D.toLTKStructure; S.Definable (LTK L) {v : Fin k ⊕ β → M | v ∘ Sum.inr = f (v ∘ Sum.inl)})
    (hinj : Set.InjOn f A) {x : Fin k → M} (hx : x ∈ A) (i : Fin k) :
    x i ∈ D.dclKΔ (S ∪ Set.range (f x)) := by
  let _ := D.toLTKStructure
  obtain ⟨_, hTc⟩ := H.qe
  let G : Set (β ⊕ Fin k → M) :=
    {v | v ∘ Sum.swap ∈ {v : Fin k ⊕ β → M | v ∘ Sum.inr = f (v ∘ Sum.inl)}} ∩ {v | v ∘ Sum.inr ∈ A}
  have hG : S.Definable (LTK L) G := (hf.preimage_comp Sum.swap).inter (hA.preimage_comp Sum.inr)
  refine mem_dclKΔ_of_unique hTc H.res H.val H.rank hS hG (fun y' => ?_) i
  simp only [G, Set.mem_inter_iff, Set.mem_ofPred_eq]
  have e1 : Sum.elim (f x) y' ∘ Sum.swap ∘ Sum.inr = f x := rfl
  have e2 : Sum.elim (f x) y' ∘ Sum.swap ∘ Sum.inl = y' := rfl
  rw [Function.comp_assoc, Function.comp_assoc, e1, e2, Sum.elim_comp_inr]
  constructor
  · rintro ⟨h, hy'⟩
    exact hinj hy' hx h.symm
  · rintro rfl
    exact ⟨rfl, hx⟩

end Maps

/-! ### Remark 2.21 (b), lower bound -/

variable (D) in
/-- `f` is a **definable injection** of `A ⊆ VF^n` into `VF^k × K^l`: the graph of
`f : VF^n → VF^k × VF^l` is `L_TK`-definable, `f` is injective on `A`, and the last `l`
coordinates of `f(x)`, `x ∈ A`, are in `K`. -/
@[expose] def IsDefInj (A : Set (Fin n → M)) (k l : ℕ) (f : (Fin n → M) → Fin k ⊕ Fin l → M) :
    Prop :=
  (letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L)
    {v : Fin n ⊕ (Fin k ⊕ Fin l) → M | v ∘ Sum.inr = f (v ∘ Sum.inl)}) ∧
  Set.InjOn f A ∧ ∀ x ∈ A, ∀ j, f x (Sum.inr j) ∈ D.K

/-- **Remark 2.21 (b), lower bound**, for the projection dimension. -/
theorem projectionDimension_le_of_isDefInj (H : D.DimHyp) {A : Set (Fin n → M)}
    (hA : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) A) {k l : ℕ}
    {f : (Fin n → M) → Fin k ⊕ Fin l → M} (hf : D.IsDefInj A k l f) :
    projectionDimension A ≤ k := by
  let _ := D.toLTKStructure
  obtain ⟨hgraph, hinj, hK⟩ := hf
  obtain ⟨A0, hA0, hA0d⟩ := D.exists_finite_of_definable hA
  obtain ⟨A1, hA1, hA1d⟩ := D.exists_finite_of_definable hgraph
  have hS : (A0 ∪ A1).Finite := hA0.union hA1
  refine projectionDimension_le_of_span H hS fun x hx => ⟨k, f x ∘ Sum.inl, le_rfl, fun i => ?_⟩
  have h := mem_dclKΔ_of_injOn H hS (hA0d.mono Set.subset_union_left)
    (hA1d.mono Set.subset_union_right) hinj hx i
  refine D.dclKΔ_union_le ?_ h
  rintro _ ⟨j | j, rfl⟩
  · exact D.subset_dclKΔ _ (Or.inr ⟨j, rfl⟩)
  · exact D.K_subset_dclKΔ _ (hK x hx j)

/-- **Remark 2.21 (b), lower bound**: a definable injection `A → VF^k × K^l` gives
`dim(A) ≤ k`. -/
theorem dimDef_le_of_isDefInj (H : D.DimHyp) {A : Set (Fin n → M)}
    (hA : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) A) {k l : ℕ}
    {f : (Fin n → M) → Fin k ⊕ Fin l → M} (hf : D.IsDefInj A k l f) : D.dimDef A ≤ k := by
  rcases A.eq_empty_or_nonempty with h | hne
  · rw [dimDef_eq_bot_of_eq_empty h]
    exact bot_le
  · rw [dimDef_eq_projectionDimension H hA hne]
    exact WithBot.coe_le_coe.mpr (projectionDimension_le_of_isDefInj H hA hf)

/-! ### Behaviour of `dim` -/

/-- `dim_VF f(A) ≤ dim_VF A` for a definable map `f`. -/
theorem projectionDimension_image_le (H : D.DimHyp) {A : Set (Fin n → M)}
    (hA : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) A)
    {f : (Fin n → M) → Fin n' → M}
    (hf : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L)
      {v : Fin n ⊕ Fin n' → M | v ∘ Sum.inr = f (v ∘ Sum.inl)}) :
    projectionDimension (f '' A) ≤ projectionDimension A := by
  let _ := D.toLTKStructure
  obtain ⟨A0, hA0, hA0d⟩ := D.exists_finite_of_definable hA
  obtain ⟨A1, hA1, hA1d⟩ := D.exists_finite_of_definable hf
  have hS : (A0 ∪ A1).Finite := hA0.union hA1
  refine projectionDimension_le_of_span H hS ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨d, w, hd, hw⟩ := exists_span_of_hyp H hA0 hA0d hx Set.subset_union_left
  refine ⟨d, w, hd, fun j => ?_⟩
  refine D.dclKΔ_union_le ?_ (mem_dclKΔ_of_graph H hS (hA1d.mono Set.subset_union_right) x j)
  rintro _ ⟨i, rfl⟩
  exact hw i

/-- `dim_VF A ≤ dim_VF B` if a definable map is injective on `A` with image in `B`. -/
theorem projectionDimension_le_of_injOn (H : D.DimHyp) {A : Set (Fin n → M)}
    {B : Set (Fin n' → M)}
    (hA : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) A)
    (hB : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) B)
    {f : (Fin n → M) → Fin n' → M}
    (hf : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L)
      {v : Fin n ⊕ Fin n' → M | v ∘ Sum.inr = f (v ∘ Sum.inl)})
    (hmaps : Set.MapsTo f A B) (hinj : Set.InjOn f A) :
    projectionDimension A ≤ projectionDimension B := by
  let _ := D.toLTKStructure
  obtain ⟨A0, hA0, hA0d⟩ := D.exists_finite_of_definable hA
  obtain ⟨B0, hB0, hB0d⟩ := D.exists_finite_of_definable hB
  obtain ⟨A1, hA1, hA1d⟩ := D.exists_finite_of_definable hf
  set S := A0 ∪ B0 ∪ A1
  have hS : S.Finite := (hA0.union hB0).union hA1
  refine projectionDimension_le_of_span H hS fun x hx => ?_
  obtain ⟨d, w, hd, hw⟩ := exists_span_of_hyp H hB0 hB0d (hmaps hx)
    (Set.subset_union_right.trans Set.subset_union_left : B0 ⊆ S)
  refine ⟨d, w, hd, fun i => ?_⟩
  have h := mem_dclKΔ_of_injOn H hS
    (hA0d.mono (Set.subset_union_left.trans Set.subset_union_left))
    (hA1d.mono Set.subset_union_right) hinj hx i
  refine D.dclKΔ_union_le ?_ h
  rintro _ ⟨j, rfl⟩
  exact hw j

/-- Under a definable map, `dim f(A) ≤ dim A`. -/
theorem dimDef_image_le (H : D.DimHyp) {A : Set (Fin n → M)}
    (hA : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) A)
    {f : (Fin n → M) → Fin n' → M}
    (hf : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L)
      {v : Fin n ⊕ Fin n' → M | v ∘ Sum.inr = f (v ∘ Sum.inl)}) :
    D.dimDef (f '' A) ≤ D.dimDef A := by
  rcases A.eq_empty_or_nonempty with h | hne
  · rw [dimDef_eq_bot_of_eq_empty (by rw [h, Set.image_empty])]
    exact bot_le
  rw [dimDef_eq_projectionDimension H hA hne,
    dimDef_eq_projectionDimension H (D.definable_image hA hf) (hne.image f)]
  exact WithBot.coe_le_coe.mpr (projectionDimension_image_le H hA hf)

/-- `dim A ≤ dim B` if a definable map is injective on `A` with image in `B`. -/
theorem dimDef_le_of_injOn (H : D.DimHyp) {A : Set (Fin n → M)} {B : Set (Fin n' → M)}
    (hA : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) A)
    (hB : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) B)
    {f : (Fin n → M) → Fin n' → M}
    (hf : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L)
      {v : Fin n ⊕ Fin n' → M | v ∘ Sum.inr = f (v ∘ Sum.inl)})
    (hmaps : Set.MapsTo f A B) (hinj : Set.InjOn f A) : D.dimDef A ≤ D.dimDef B := by
  rcases A.eq_empty_or_nonempty with h | hne
  · rw [dimDef_eq_bot_of_eq_empty h]
    exact bot_le
  obtain ⟨x, hx⟩ := hne
  rw [dimDef_eq_projectionDimension H hA ⟨x, hx⟩, dimDef_eq_projectionDimension H hB ⟨f x, hmaps hx⟩]
  exact WithBot.coe_le_coe.mpr (projectionDimension_le_of_injOn H hA hB hf hmaps hinj)

/-- `dim` is invariant under definable bijections. -/
theorem dimDef_eq_of_bijOn (H : D.DimHyp) {A : Set (Fin n → M)} {B : Set (Fin n' → M)}
    (hA : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) A)
    (hB : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) B)
    {f : (Fin n → M) → Fin n' → M}
    (hf : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L)
      {v : Fin n ⊕ Fin n' → M | v ∘ Sum.inr = f (v ∘ Sum.inl)})
    (hbij : Set.BijOn f A B) : D.dimDef A = D.dimDef B := by
  refine le_antisymm (dimDef_le_of_injOn H hA hB hf hbij.mapsTo hbij.injOn) ?_
  rw [← hbij.image_eq]
  exact dimDef_image_le H hA hf

/-- `dim` is monotone on definable sets. -/
theorem dimDef_mono (H : D.DimHyp) {A B : Set (Fin n → M)}
    (hA : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) A)
    (hB : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) B) (h : A ⊆ B) :
    D.dimDef A ≤ D.dimDef B := by
  rcases A.eq_empty_or_nonempty with h' | hne
  · rw [dimDef_eq_bot_of_eq_empty h']
    exact bot_le
  rw [dimDef_eq_projectionDimension H hA hne, dimDef_eq_projectionDimension H hB (hne.mono h)]
  exact WithBot.coe_le_coe.mpr (projectionDimension_mono h)

/-- `dim_VF(A ∪ B) = max(dim_VF A, dim_VF B)` for definable `A`, `B`. -/
theorem projectionDimension_union (H : D.DimHyp) {A B : Set (Fin n → M)}
    (hA : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) A)
    (hB : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) B) :
    projectionDimension (A ∪ B) = max (projectionDimension A) (projectionDimension B) := by
  refine le_antisymm ?_ (max_le (projectionDimension_mono Set.subset_union_left)
    (projectionDimension_mono Set.subset_union_right))
  obtain ⟨A0, hA0, hA0d⟩ := D.exists_finite_of_definable hA
  obtain ⟨B0, hB0, hB0d⟩ := D.exists_finite_of_definable hB
  refine projectionDimension_le_of_span H (hA0.union hB0) ?_
  rintro x (hx | hx)
  · obtain ⟨d, w, hd, hw⟩ := exists_span_of_hyp H hA0 hA0d hx Set.subset_union_left
    exact ⟨d, w, hd.trans (le_max_left _ _), hw⟩
  · obtain ⟨d, w, hd, hw⟩ := exists_span_of_hyp H hB0 hB0d hx Set.subset_union_right
    exact ⟨d, w, hd.trans (le_max_right _ _), hw⟩

/-- `dim(A ∪ B) = max(dim A, dim B)` for definable `A`, `B`. -/
theorem dimDef_union (H : D.DimHyp) {A B : Set (Fin n → M)}
    (hA : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) A)
    (hB : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) B) :
    D.dimDef (A ∪ B) = max (D.dimDef A) (D.dimDef B) := by
  have hAB : (letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) (A ∪ B)) := by
    let _ := D.toLTKStructure
    exact hA.union hB
  rcases A.eq_empty_or_nonempty with hA' | hAne <;> rcases B.eq_empty_or_nonempty with hB' | hBne
  · rw [dimDef_eq_bot_of_eq_empty hA', dimDef_eq_bot_of_eq_empty hB',
      dimDef_eq_bot_of_eq_empty (by rw [hA', hB', Set.union_empty]), max_self]
  · rw [dimDef_eq_bot_of_eq_empty hA', hA', Set.empty_union, max_eq_right bot_le]
  · rw [dimDef_eq_bot_of_eq_empty hB', hB', Set.union_empty, max_eq_left bot_le]
  · rw [dimDef_eq_projectionDimension H hAB (hAne.mono Set.subset_union_left),
      dimDef_eq_projectionDimension H hA hAne, dimDef_eq_projectionDimension H hB hBne,
      projectionDimension_union H hA hB]
    exact WithBot.coe_max _ _

/-! ### Fibrations -/

/-- The fiber `C_a = {b | (a, b) ∈ C}` of `C ⊆ VF^(n + n')` over `a ∈ VF^n`. -/
@[expose] def fiberSet (C : Set (Fin (n + n') → M)) (a : Fin n → M) : Set (Fin n' → M) :=
  {b | Fin.append a b ∈ C}

/-- The fibers of a set definable over `A0` are definable over `A0` and the base point. -/
theorem definable_fiberSet {A0 : Set M} {C : Set (Fin (n + n') → M)}
    (hC : letI := D.toLTKStructure; A0.Definable (LTK L) C) (a : Fin n → M) :
    letI := D.toLTKStructure; (A0 ∪ Set.range a).Definable (LTK L) (fiberSet C a) := by
  let _ := D.toLTKStructure
  have hF : (A0 ∪ Set.range a).DefinableMap (LTK L)
      (fun b : Fin n' → M => (Fin.append a b : Fin (n + n') → M)) := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact (LTK L).definableFun_const (Fin n' ) (Or.inr ⟨i, rfl⟩)
    · simp only [Fin.append_right]
      exact Set.DefinableFun.proj (LTK L)
  exact (hC.mono Set.subset_union_left).preimage_map hF

theorem definable_fiberSet_univ {C : Set (Fin (n + n') → M)}
    (hC : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) C) (a : Fin n → M) :
    letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) (fiberSet C a) := by
  let _ := D.toLTKStructure
  exact (D.definable_fiberSet hC a).mono (Set.subset_univ _)

/-- **Fibration bound**, for the projection dimension. -/
theorem projectionDimension_fibration_le (H : D.DimHyp) {C : Set (Fin (n + n') → M)}
    {A : Set (Fin n → M)}
    (hC : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) C)
    (hA : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) A)
    (hCA : ∀ z ∈ C, (fun i => z (Fin.castAdd n' i)) ∈ A) {k : ℕ}
    (hfib : ∀ a ∈ A, projectionDimension (fiberSet C a) ≤ k) :
    projectionDimension C ≤ projectionDimension A + k := by
  obtain ⟨A0, hA0, hA0d⟩ := D.exists_finite_of_definable hA
  obtain ⟨C0, hC0, hC0d⟩ := D.exists_finite_of_definable hC
  set S := A0 ∪ C0
  have hS : S.Finite := hA0.union hC0
  refine projectionDimension_le_of_span H hS fun z hz => ?_
  set a : Fin n → M := fun i => z (Fin.castAdd n' i)
  set b : Fin n' → M := fun j => z (Fin.natAdd n j)
  have hzab : z = Fin.append a b := (Fin.append_castAdd_natAdd).symm
  obtain ⟨da, wa, hda, hwa⟩ := exists_span_of_hyp H hA0 hA0d (hCA z hz) Set.subset_union_left
  have hb : b ∈ fiberSet C a := by
    show Fin.append a b ∈ C
    rw [← hzab]
    exact hz
  obtain ⟨db, wb, hdb, hwb⟩ := exists_span_of_hyp H (hC0.union (Set.finite_range a))
    (D.definable_fiberSet hC0d a) hb
    (Set.union_subset_union_left _ Set.subset_union_right : C0 ∪ Set.range a ⊆ S ∪ Set.range a)
  refine ⟨da + db, Fin.append wa wb, Nat.add_le_add hda (hdb.trans (hfib a (hCA z hz))),
    fun i => ?_⟩
  have hwa' : D.dclKΔ (S ∪ Set.range wa) ≤ D.dclKΔ (S ∪ Set.range (Fin.append wa wb)) :=
    D.dclKΔ_mono (Set.union_subset_union_right _ (by
      rintro _ ⟨j, rfl⟩
      exact ⟨Fin.castAdd db j, Fin.append_left _ _ _⟩))
  rw [hzab]
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact hwa' (hwa i)
  · rw [Fin.append_right]
    refine D.dclKΔ_le ?_ (hwb j)
    rintro y ((hy | ⟨i, rfl⟩) | ⟨j, rfl⟩)
    · exact D.subset_dclKΔ _ (Or.inl hy)
    · exact hwa' (hwa i)
    · exact D.subset_dclKΔ _ (Or.inr ⟨Fin.natAdd da j, Fin.append_right _ _ _⟩)

/-- **Fibration bound**: if `C ⊆ VF^(n + n')` lies over `A` and every fiber of `C` over `A` has
dimension at most `k`, then `dim C ≤ dim A + k`. -/
theorem dimDef_fibration_le (H : D.DimHyp) {C : Set (Fin (n + n') → M)} {A : Set (Fin n → M)}
    (hC : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) C)
    (hA : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) A)
    (hCA : ∀ z ∈ C, (fun i => z (Fin.castAdd n' i)) ∈ A) {k : ℕ}
    (hfib : ∀ a ∈ A, D.dimDef (fiberSet C a) ≤ k) : D.dimDef C ≤ D.dimDef A + k := by
  rcases C.eq_empty_or_nonempty with h | ⟨z, hz⟩
  · rw [dimDef_eq_bot_of_eq_empty h]
    exact bot_le
  rw [dimDef_eq_projectionDimension H hC ⟨z, hz⟩, dimDef_eq_projectionDimension H hA ⟨_, hCA z hz⟩]
  refine WithBot.coe_le_coe.mpr (projectionDimension_fibration_le H hC hA hCA fun a ha => ?_)
  rcases (fiberSet C a).eq_empty_or_nonempty with h | hne
  · rw [h, projectionDimension_eq_zero_of_subsingleton Set.subsingleton_empty]
    exact Nat.zero_le _
  · have h := hfib a ha
    rw [dimDef_eq_projectionDimension H (D.definable_fiberSet_univ hC a) hne] at h
    exact WithBot.coe_le_coe.mp h

/-- **Fibration, additivity**: if `C ⊆ VF^(n + n')` lies over `A` and every fiber of `C` over a
point of `A` has dimension exactly `k`, then `dim C = dim A + k`. -/
theorem dimDef_fibration_eq (H : D.DimHyp) {C : Set (Fin (n + n') → M)} {A : Set (Fin n → M)}
    (hC : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) C)
    (hA : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) A)
    (hCA : ∀ z ∈ C, (fun i => z (Fin.castAdd n' i)) ∈ A) {k : ℕ}
    (hfib : ∀ a ∈ A, D.dimDef (fiberSet C a) = k) : D.dimDef C = D.dimDef A + k := by
  refine le_antisymm (dimDef_fibration_le H hC hA hCA fun a ha => (hfib a ha).le) ?_
  rcases A.eq_empty_or_nonempty with h | hAne
  · rw [dimDef_eq_bot_of_eq_empty h]
    exact bot_le
  -- nonempty fibers have projection dimension `k`
  have hfib' : ∀ a ∈ A, (fiberSet C a).Nonempty ∧ projectionDimension (fiberSet C a) = k := by
    intro a ha
    have h := hfib a ha
    have hne : (fiberSet C a).Nonempty := by
      by_contra hne
      rw [dimDef_eq_bot_of_eq_empty (Set.not_nonempty_iff_eq_empty.mp hne)] at h
      exact WithBot.bot_ne_coe h
    rw [dimDef_eq_projectionDimension H (D.definable_fiberSet_univ hC a) hne] at h
    exact ⟨hne, WithBot.coe_injective h⟩
  obtain ⟨_, hTc⟩ := H.qe
  obtain ⟨A0, hA0, hA0d⟩ := D.exists_finite_of_definable hA
  obtain ⟨C0, hC0, hC0d⟩ := D.exists_finite_of_definable hC
  set S := A0 ∪ C0
  have hS : S.Finite := hA0.union hC0
  obtain ⟨a, ha, ea, hea⟩ := exists_indep H.star hS hAne
  obtain ⟨hne, hk⟩ := hfib' a ha
  obtain ⟨b, hb, eb, heb⟩ := exists_indep H.star (hS.union (Set.finite_range a)) hne
  have hz : Fin.append a b ∈ C := hb
  let e : Fin (projectionDimension A + projectionDimension (fiberSet C a)) → Fin (n + n') :=
    Fin.append (fun i => Fin.castAdd n' (ea i)) (fun j => Fin.natAdd n (eb j))
  have hze : Fin.append a b ∘ e = Fin.append (a ∘ ea) (b ∘ eb) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [Function.comp_apply, e, Fin.append_left]
    · simp only [Function.comp_apply, e, Fin.append_right]
  have hind : D.Indep S (Fin.append a b ∘ e) := by
    rw [hze]
    exact hea.append heb (by rintro _ ⟨i, rfl⟩; exact ⟨ea i, rfl⟩)
  have h1 := indep_le_projectionDimension hTc H.res H.val H.rank hC0 hC0d hz
    Set.subset_union_right e hind
  rw [hk] at h1
  rw [dimDef_eq_projectionDimension H hC ⟨_, hz⟩, dimDef_eq_projectionDimension H hA hAne]
  exact_mod_cast h1

/-- The product `A × B ⊆ VF^(n + n')`. -/
@[expose] def prodSet (A : Set (Fin n → M)) (B : Set (Fin n' → M)) : Set (Fin (n + n') → M) :=
  {z | (fun i => z (Fin.castAdd n' i)) ∈ A ∧ (fun j => z (Fin.natAdd n j)) ∈ B}

/-- `dim(A × B) = dim A + dim B` for definable `A`, `B`. -/
theorem dimDef_prod (H : D.DimHyp) {A : Set (Fin n → M)} {B : Set (Fin n' → M)}
    (hA : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) A)
    (hB : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) B) :
    D.dimDef (prodSet A B) = D.dimDef A + D.dimDef B := by
  have hAB : (letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) (prodSet A B)) := by
    let _ := D.toLTKStructure
    exact (hA.preimage_comp (Fin.castAdd n')).inter (hB.preimage_comp (Fin.natAdd n))
  rcases B.eq_empty_or_nonempty with hB' | hBne
  · rw [dimDef_eq_bot_of_eq_empty hB', WithBot.add_bot]
    refine dimDef_eq_bot_of_eq_empty (Set.eq_empty_of_forall_notMem fun z hz => ?_)
    rw [hB'] at hz
    exact hz.2
  have hfib : ∀ a ∈ A, D.dimDef (fiberSet (prodSet A B) a) = projectionDimension B := by
    intro a ha
    have hfa : fiberSet (prodSet A B) a = B := by
      ext b
      simp only [fiberSet, prodSet, Set.mem_ofPred_eq, Fin.append_left, Fin.append_right]
      exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩
    rw [hfa, dimDef_eq_projectionDimension H hB hBne]
  rw [dimDef_fibration_eq H hAB hA (fun z hz => hz.1) hfib, dimDef_eq_projectionDimension H hB hBne]

end TKVFModel

end PseudoExp.Section2
