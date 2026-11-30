module

public import PseudoExpSection3.CCalc
public import PseudoExpSection3.Special

/-!
# Remark 3.3

Let `T` be a special bijection on `A` with components `T_i`.

1. If `A` is an `RV`-pullback then so is `T(A)` (`GeoValid.isRVPullback_image`, in `Special`).
2. Each component is the restriction of one on `RVH(dom T_i)`, extended by the identity outside,
   and the composite is a special bijection on `RVH(A)`. With the identity extension this fails
   (`remark_3_3_two_counterexample`); with the extension to whole polydiscs that resets the frozen
   coordinates it holds (`remark_3_3_two`), both in `Remark33Hull`. The formal proofs do not need it:
   a component is a map on all of `VF^N`, and its validity conditions refer to the hull of its
   domain (`GeoComp.locus_sat`, read on `c.locus ∩ RVH(A)`).
3. Regularization keeps the `lg`-data of the earlier stages, so `KΔ(𝔮) ⊆ KΔ(𝔭)` whenever
   `𝔭 ⊆ T_i(𝔮)` (`KΔof_mono_compFun`, `KΔof_mono_chainFun`).
4. For every `RV`-polydisc `𝔭` of `T(A)`, the inverse of `T` on `𝔭` is `L_TRV`-definable over
   `S ∪ KΔ(𝔭)` (`Valid.cDefOn_stepGraph`), and `T⁻¹(B)` lies in one `RV`-polydisc of `A` and is
   `L_TRV`-definable over `S ∪ KΔ(𝔭)` for `B ⊆ 𝔭` definable there
   (`GeoValid.preimage_subset_hullPolydisc`, `Valid.cDefOn_preimage`, in `Remark33Inv`). The
   remaining claim, that `T ↾ T⁻¹(B)` is a `KΔ(𝔭)`-`L_TRV`-definable special bijection, concerns
   special bijections in the sense of [Yin I, Definition 5.2]; it is not formalized and not used
   (see `Remark33Inv`).

Item 4 is stated for `RV`-pullbacks `A`, the case the proofs of Section 3 use. The graph of `T`
between the polydisc `𝔮` of `A` and the polydisc `𝔭 ⊆ T(𝔮)` is definable over `S ∪ KΔ(𝔭)`: each
component, on the polydisc it acts on, is a centripetal transformation whose focus is `L_TRV`-definable
over `KΔ` of that polydisc (Definition 3.2), and these sets of parameters grow along the chain.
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

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M} {N : ℕ}

open Classical

/-! ### `KΔ` of a polydisc -/

theorem zero_mem_dclK (A : Set M) : (0 : M) ∈ dclK D A :=
  LClosed.zero_mem D.interprets_terms (expClosed_dclK (DN := D) A).closed

/-- The `lg`-data of a polydisc lie in its `KΔ`. -/
theorem mem_KΔof {S : Set M} {w : Fin N → M} (hw : ∀ i, w i ∈ D.KΔ) (i : Fin N) :
    w i ∈ D.KΔof S w := by
  have hcl : LClosed L (dclK D (S ∪ Set.range w)) := (expClosed_dclK (DN := D) _).closed
  have hv : D.vv (w i) ∈ dclK D (S ∪ Set.range w) :=
    subset_dclK _ (Or.inl ⟨w i, Or.inr ⟨i, rfl⟩, rfl⟩)
  have ha : D.ac (w i) ∈ dclK D (S ∪ Set.range w) :=
    subset_dclK _ (Or.inr ⟨w i, Or.inr ⟨i, rfl⟩, rfl⟩)
  refine ⟨D.ac (w i) / D.vv (w i), LClosed.div_mem D.interprets_terms hcl ha hv, D.vv (w i), hv,
    ?_⟩
  conv_lhs => rw [← D.toSignedValuedData.lg_of_mem_KΔ (hw i)]
  simp only [lg]
  ring

theorem zero_mem_KΔof (S : Set M) (w : Fin N → M) : (0 : M) ∈ D.KΔof S w :=
  ⟨0, zero_mem_dclK _, 0, zero_mem_dclK _, by rw [zero_mul]⟩

/-- `KΔ` is monotone in the `lg`-data, up to the point `0`. -/
theorem KΔof_mono {S : Set M} {N' : ℕ} {w : Fin N → M} {w' : Fin N' → M}
    (h : ∀ i, w i = 0 ∨ ∃ j, w i = w' j) : D.KΔof S w ⊆ D.KΔof S w' := by
  have hsub : dclK D (S ∪ Set.range w) ⊆ dclK D (S ∪ Set.range w') := by
    refine dclK_le ?_ (expClosed_dclK _)
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · rcases hx with hx | ⟨i, rfl⟩
      · exact subset_dclK _ (Or.inl ⟨x, Or.inl hx, rfl⟩)
      · rcases h i with h0 | ⟨j, hj⟩
        · rw [h0, D.vv_zero]; exact zero_mem_dclK _
        · rw [hj]; exact subset_dclK _ (Or.inl ⟨w' j, Or.inr ⟨j, rfl⟩, rfl⟩)
    · rcases hx with hx | ⟨i, rfl⟩
      · exact subset_dclK _ (Or.inr ⟨x, Or.inl hx, rfl⟩)
      · rcases h i with h0 | ⟨j, hj⟩
        · rw [h0, D.ac_zero]; exact zero_mem_dclK _
        · rw [hj]; exact subset_dclK _ (Or.inr ⟨w' j, Or.inr ⟨j, rfl⟩, rfl⟩)
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact ⟨a, hsub ha, b, hsub hb, rfl⟩

/-! ### Item 3: the `lg`-data of the earlier stages are kept -/

theorem GeoComp.lgv_mem_range {A : Set (Fin N → M)} {c : SComp M N}
    (hc : D.GeoComp A c) {x : Fin N → M} (hx : x ∈ A) (i : Fin N) :
    D.lgv x i = 0 ∨ ∃ j, D.lgv x i = D.lgv (D.compFun c x) j := by
  by_cases his : i = c.slot
  · left; rw [his]; simp only [lgv, hc.slot_zero x hx, D.lg_zero]
  by_cases hic : i = c.coord
  · right; refine ⟨c.slot, ?_⟩
    simp only [lgv, compFun_slot, lg_lg, hic]
  · right; exact ⟨i, by simp only [lgv, compFun_of_ne c x hic his]⟩

theorem KΔof_mono_compFun {S : Set M} {A : Set (Fin N → M)} {c : SComp M N}
    (hc : D.GeoComp A c) {x : Fin N → M} (hx : x ∈ A) :
    D.KΔof S (D.lgv x) ⊆ D.KΔof S (D.lgv (D.compFun c x)) :=
  KΔof_mono (GeoComp.lgv_mem_range hc hx)

theorem KΔof_mono_chainFun {S : Set M} {A : Set (Fin N → M)} {cs : List (SComp M N)}
    (h : D.GeoValid A cs) {x : Fin N → M} (hx : x ∈ A) :
    D.KΔof S (D.lgv x) ⊆ D.KΔof S (D.lgv (D.chainFun cs x)) := by
  induction cs generalizing A x with
  | nil => exact subset_rfl
  | cons c cs ih =>
    exact (KΔof_mono_compFun h.1 hx).trans (ih h.2 (Set.mem_image_of_mem _ hx))

/-! ### Item 4: the inverse on a polydisc of the image -/

variable (D) in
/-- The graph of `F` between the polydisc of `x₀` in `A` and the polydisc of `y₀` in `A'`, as a set
of pairs `(output, input)`. -/
@[expose] def stepGraph (A A' : Set (Fin N → M)) (x₀ y₀ : Fin N → M)
    (F : (Fin N → M) → (Fin N → M)) : Set (Fin N ⊕ Fin N → M) :=
  {v | v ∘ Sum.inr ∈ D.hullPolydisc A x₀ ∧ v ∘ Sum.inl ∈ D.hullPolydisc A' y₀ ∧
    F (v ∘ Sum.inr) = v ∘ Sum.inl}

/-- A polydisc of a set, as a condition on the input or output block. -/
theorem cDefOn_hullPolydisc {P : Set M} {A : Set (Fin N → M)} {x : Fin N → M}
    (hP : ∀ i, D.lgv x i ∈ P) {β : Type*} (g : Fin N → β) :
    D.CDefOn P {v : β → M | v ∘ g ∈ D.hullPolydisc A x} :=
  (cDefOn_rvPolydisc (fun i => D.lgv_mem_KΔ x i) hP _).preimage_comp g

/-- Composition of two graphs (output, input). -/
theorem cDefOn_graph_comp {P : Set M} {G₁ G₂ : Set (Fin N ⊕ Fin N → M)} (h₁ : D.CDefOn P G₁)
    (h₂ : D.CDefOn P G₂) :
    D.CDefOn P {v | ∃ u : Fin N → M, Sum.elim u (v ∘ Sum.inr) ∈ G₁ ∧
      Sum.elim (v ∘ Sum.inl) u ∈ G₂} := by
  let _ := convexStructure D.valuationSubring L
  have h1 : D.CDefOn P {w : (Fin N ⊕ Fin N) ⊕ Fin N → M |
      Sum.elim (w ∘ Sum.inr) (w ∘ Sum.inl ∘ Sum.inr) ∈ G₁} :=
    definable_congr (h₁.preimage_comp (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))) fun w => by
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      constructor <;> intro h <;> convert h using 2 <;> funext z <;> rcases z with z | z <;> rfl
  have h2 : D.CDefOn P {w : (Fin N ⊕ Fin N) ⊕ Fin N → M |
      Sum.elim (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inr) ∈ G₂} :=
    definable_congr (h₂.preimage_comp (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)) fun w => by
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      constructor <;> intro h <;> convert h using 2 <;> funext z <;> rcases z with z | z <;> rfl
  exact definable_exists' (R := fun (v : Fin N ⊕ Fin N → M) (u : Fin N → M) =>
    Sum.elim u (v ∘ Sum.inr) ∈ G₁ ∧ Sum.elim (v ∘ Sum.inl) u ∈ G₂) (h1.inter h2)

/-- The map of a component on a polydisc of its domain, as an explicit formula. -/
theorem IsComp.compFun_eq_on {S : Set M} {A : Set (Fin N → M)} {c : SComp M N}
    (hc : D.IsComp S A c) (hA : D.IsRVPullback A) {x₀ : Fin N → M} (hx₀ : x₀ ∈ A)
    (μ : (Fin N → M) → M) (hμ : x₀ ∈ c.locus → ∀ y ∈ D.hullPolydisc A x₀ ∩ A, μ y = c.focus y)
    {x : Fin N → M} (hx : x ∈ D.hullPolydisc A x₀) :
    D.compFun c x = fun j => if j = c.slot then D.lgv x₀ c.coord else
      if j = c.coord ∧ x₀ ∈ c.locus then x c.coord - μ x else x j := by
  have hxA : x ∈ A := hA.hullPolydisc_subset hx₀ hx
  have hl : D.lgv x = D.lgv x₀ := hx.1
  have hloc : x ∈ c.locus ↔ x₀ ∈ c.locus :=
    ⟨fun h' => hc.mem_locus_of_lgv_eq h' (D.subset_rvHull A hxA) (D.subset_rvHull A hx₀) hl.symm,
      fun h' => hc.mem_locus_of_lgv_eq h' (D.subset_rvHull A hx₀) (D.subset_rvHull A hxA) hl⟩
  funext j
  by_cases hjs : j = c.slot
  · subst hjs
    rw [compFun_slot, if_pos rfl]
    exact congrFun hl c.coord
  rw [if_neg hjs]
  by_cases hjc : j = c.coord
  · subst hjc
    by_cases hin : x₀ ∈ c.locus
    · rw [compFun_coord_of_mem c hc.slot_ne (hloc.mpr hin), if_pos ⟨rfl, hin⟩,
        hμ hin x ⟨hx, hxA⟩]
    · rw [compFun_coord_of_not_mem c hc.slot_ne (fun h' => hin (hloc.mp h')),
        if_neg (fun h' => hin h'.2)]
  · rw [compFun_of_ne c x hjc hjs, if_neg (fun h' => hjc h'.1)]

/-- **Remark 3.3 (4), one component.** The graph of a component between the polydisc of `x₀` and
the polydisc of its image is `L_TRV`-definable over `S ∪ KΔ` of the image polydisc. -/
theorem IsComp.cDefOn_stepGraph {S : Set M} {A : Set (Fin N → M)} {c : SComp M N}
    (hc : D.IsComp S A c) (hA : D.IsRVPullback A) {x₀ : Fin N → M} (hx₀ : x₀ ∈ A) :
    D.CDefOn (S ∪ D.KΔof S (D.lgv (D.compFun c x₀)))
      (D.stepGraph A (D.compFun c '' A) x₀ (D.compFun c x₀) (D.compFun c)) := by
  classical
  set x₁ := D.compFun c x₀
  set P := S ∪ D.KΔof S (D.lgv x₁)
  have hmono : D.KΔof S (D.lgv x₀) ⊆ D.KΔof S (D.lgv x₁) :=
    KΔof_mono_compFun hc.toGeoComp hx₀
  have hP₀ : ∀ i, D.lgv x₀ i ∈ P := fun i => Or.inr (hmono (mem_KΔof (D.lgv_mem_KΔ x₀) i))
  have hP₁ : ∀ i, D.lgv x₁ i ∈ P := fun i => Or.inr (mem_KΔof (D.lgv_mem_KΔ x₁) i)
  -- the focus on the polydisc, if `x₀` is in the locus
  obtain ⟨μ, hμ, hμdef⟩ : ∃ μ : (Fin N → M) → M,
      (x₀ ∈ c.locus → ∀ y ∈ D.hullPolydisc A x₀ ∩ A, μ y = c.focus y) ∧
      (x₀ ∈ c.locus → D.CDefOn P {w : Fin (N + 1) → M |
        Fin.init w ∈ D.hullPolydisc A x₀ ∧ w (Fin.last N) = μ (Fin.init w)}) := by
    by_cases hin : x₀ ∈ c.locus
    · obtain ⟨μ, h1, -, -, h4⟩ := hc.local_def x₀ hin (D.subset_rvHull A hx₀)
      exact ⟨μ, fun _ => h1, fun _ => h4.mono (Set.union_subset_union_right S hmono)⟩
    · exact ⟨fun _ => 0, fun h => absurd h hin, fun h => absurd h hin⟩
  let upd : (Fin N → M) → Fin N → M := fun x j => if j = c.slot then D.lgv x₀ c.coord else
    if j = c.coord ∧ x₀ ∈ c.locus then x c.coord - μ x else x j
  have hEq : D.stepGraph A (D.compFun c '' A) x₀ x₁ (D.compFun c) =
      {v | v ∘ Sum.inr ∈ D.hullPolydisc A x₀} ∩ {v | v ∘ Sum.inl ∈ D.hullPolydisc (D.compFun c '' A) x₁} ∩
        ⋂ j, {v : Fin N ⊕ Fin N → M | v ∘ Sum.inr ∈ D.hullPolydisc A x₀ → v (Sum.inl j) = upd (v ∘ Sum.inr) j} := by
    ext v
    simp only [stepGraph, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, fun j _ => ?_⟩
      have := congrFun h3 j
      rw [hc.compFun_eq_on hA hx₀ μ hμ h1] at this
      exact this.symm
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, h2, ?_⟩
      rw [hc.compFun_eq_on hA hx₀ μ hμ h1]
      funext j
      exact (h3 j h1).symm
  rw [hEq]
  let _ := convexStructure D.valuationSubring L
  refine Set.Definable.inter (Set.Definable.inter (cDefOn_hullPolydisc (A := A) hP₀ Sum.inr)
    (cDefOn_hullPolydisc (A := D.compFun c '' A) hP₁ Sum.inl))
    (Set.definable_iInter_of_finite fun j => ?_)
  by_cases hjs : j = c.slot
  · have hK₀ : D.lgv x₀ c.coord ∈ P := hP₀ c.coord
    refine CDefOn.congr (D := D) (definable_imp (cDefOn_hullPolydisc (A := A) hP₀ Sum.inr)
      (definable_eq_const (Sum.inl j) hK₀)) ?_
    ext v; simp [upd, hjs]
  by_cases hjc : j = c.coord ∧ x₀ ∈ c.locus
  · obtain ⟨rfl, hin⟩ := hjc
    -- `v (inl coord) = v (inr coord) - μ (v ∘ inr)`, through the graph of `μ`
    have hG : D.CDefOn P {w : (Fin N ⊕ Fin N) ⊕ Unit → M |
        Fin.init (Fin.snoc (w ∘ Sum.inl ∘ Sum.inr) (w (Sum.inr ())) : Fin (N + 1) → M) ∈
          D.hullPolydisc A x₀ ∧
        (Fin.snoc (w ∘ Sum.inl ∘ Sum.inr) (w (Sum.inr ())) : Fin (N + 1) → M) (Fin.last N) =
          μ (Fin.init (Fin.snoc (w ∘ Sum.inl ∘ Sum.inr) (w (Sum.inr ())) : Fin (N + 1) → M))} := by
      refine definable_congr ((hμdef hin).preimage_comp
        (Fin.lastCases (Sum.inr ()) (fun i => Sum.inl (Sum.inr i)) :
          Fin (N + 1) → (Fin N ⊕ Fin N) ⊕ Unit)) fun w => ?_
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      have e : (w ∘ (Fin.lastCases (Sum.inr ()) (fun i => Sum.inl (Sum.inr i)) :
          Fin (N + 1) → (Fin N ⊕ Fin N) ⊕ Unit)) =
          Fin.snoc (w ∘ Sum.inl ∘ Sum.inr) (w (Sum.inr ())) := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp
        · simp
      rw [e]
    have hE : D.CDefOn P {w : (Fin N ⊕ Fin N) ⊕ Unit → M |
        w (Sum.inl (Sum.inl c.coord)) = w (Sum.inl (Sum.inr c.coord)) - w (Sum.inr ())} :=
      cDefOn_eq (cFun1_var _) ((cFun1_var _).sub (cFun1_var _))
    have hex := definable_exists' (R := fun (v : Fin N ⊕ Fin N → M) (m : Unit → M) =>
      (v ∘ Sum.inr ∈ D.hullPolydisc A x₀ ∧ m () = μ (v ∘ Sum.inr)) ∧
      v (Sum.inl c.coord) = v (Sum.inr c.coord) - m ()) (definable_congr (hG.inter hE) fun w => by
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Fin.init_snoc, Fin.snoc_last]
        rfl)
    refine CDefOn.congr (D := D) (definable_imp (cDefOn_hullPolydisc (A := A) hP₀ Sum.inr) hex) ?_
    ext v
    simp only [Set.mem_ofPred_eq, upd, hjs, if_false, and_self, hin, if_true]
    constructor
    · intro h h1
      obtain ⟨m, ⟨-, hm⟩, h2⟩ := h h1
      rw [h2, hm]
      rfl
    · intro h h1
      exact ⟨fun _ => μ (v ∘ Sum.inr), ⟨h1, rfl⟩, h h1⟩
  · refine CDefOn.congr (D := D) (definable_imp (cDefOn_hullPolydisc (A := A) hP₀ Sum.inr)
      (definable_eq_var (Sum.inl j) (Sum.inr j))) ?_
    ext v
    simp only [Set.mem_ofPred_eq, upd, hjs, if_false, hjc]
    rfl

/-- **Remark 3.3 (4).** For a chain valid on an `RV`-pullback `A`, the graph of the chain between
the polydisc of `x₀` in `A` and the polydisc of its image is `L_TRV`-definable over `S ∪ KΔ` of the
image polydisc. In particular, the inverse of the chain on a polydisc `𝔭` of its image is
`L_TRV`-definable over `S ∪ KΔ(𝔭)` (see also `Valid.cDefOn_preimage`). -/
theorem Valid.cDefOn_stepGraph {S : Set M} {A : Set (Fin N → M)} {cs : List (SComp M N)}
    (h : D.Valid S A cs) (hA : D.IsRVPullback A) {x₀ : Fin N → M} (hx₀ : x₀ ∈ A) :
    D.CDefOn (S ∪ D.KΔof S (D.lgv (D.chainFun cs x₀)))
      (D.stepGraph A (D.chainFun cs '' A) x₀ (D.chainFun cs x₀) (D.chainFun cs)) := by
  induction cs generalizing A x₀ with
  | nil =>
    have hP : ∀ i, D.lgv x₀ i ∈ S ∪ D.KΔof S (D.lgv (D.chainFun [] x₀)) :=
      fun i => Or.inr (mem_KΔof (D.lgv_mem_KΔ x₀) i)
    let _ := convexStructure D.valuationSubring L
    have h3 : D.CDefOn (S ∪ D.KΔof S (D.lgv (D.chainFun [] x₀)))
        (⋂ j, {v : Fin N ⊕ Fin N → M | v (Sum.inl j) = v (Sum.inr j)}) :=
      Set.definable_iInter_of_finite fun j => definable_eq_var _ _
    refine (((cDefOn_hullPolydisc (A := A) hP Sum.inr).inter
      (cDefOn_hullPolydisc (A := A) hP Sum.inl)).inter h3).congr ?_
    ext v
    simp only [stepGraph, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, chainFun_nil,
      image_chainFun_nil]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, funext fun j => (h3 j).symm⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, fun j => (congrFun h3 j).symm⟩
  | cons c cs ih =>
    obtain ⟨hc, hcs⟩ := h
    set x₁ := D.compFun c x₀
    have hx₁ : x₁ ∈ D.compFun c '' A := Set.mem_image_of_mem _ hx₀
    have hA₁ : D.IsRVPullback (D.compFun c '' A) := hc.toGeoComp.isRVPullback_image hA
    have hG' := ih hcs hA₁ hx₁
    have hGc := hc.cDefOn_stepGraph hA hx₀
    have hmono : D.KΔof S (D.lgv x₁) ⊆ D.KΔof S (D.lgv (D.chainFun cs x₁)) :=
      KΔof_mono_chainFun hcs.geoValid hx₁
    have hcomp := cDefOn_graph_comp (hGc.mono (Set.union_subset_union_right S hmono)) hG'
    refine hcomp.congr ?_
    ext v
    simp only [stepGraph, Set.mem_ofPred_eq, chainFun_cons, image_chainFun_cons]
    constructor
    · rintro ⟨u, ⟨h1, h2, h3⟩, h4, h5, h6⟩
      simp only [Sum.elim_comp_inr, Sum.elim_comp_inl] at h1 h2 h3 h4 h5 h6
      exact ⟨h1, h5, by rw [h3, h6]⟩
    · rintro ⟨h1, h2, h3⟩
      have hxA : v ∘ Sum.inr ∈ A := hA.hullPolydisc_subset hx₀ h1
      refine ⟨D.compFun c (v ∘ Sum.inr), ?_, ?_⟩
      · simp only [Sum.elim_comp_inr, Sum.elim_comp_inl]
        refine ⟨h1, ?_, trivial⟩
        -- the intermediate point lies in the polydisc of `x₁`
        have hl : D.lgv (D.chainFun cs (D.compFun c (v ∘ Sum.inr))) =
            D.lgv (D.chainFun cs x₁) := by rw [h3]; exact h2.1
        have hl' := hcs.geoValid.lgv_eq_of_lgv_eq (Set.mem_image_of_mem _ hxA) hx₁ hl
        rw [← hA₁.lgFiber_eq hx₁]
        exact ⟨Set.mem_image_of_mem _ hxA, hl'⟩
      · simp only [Sum.elim_comp_inr, Sum.elim_comp_inl]
        have hl : D.lgv (D.chainFun cs (D.compFun c (v ∘ Sum.inr))) =
            D.lgv (D.chainFun cs x₁) := by rw [h3]; exact h2.1
        have hl' := hcs.geoValid.lgv_eq_of_lgv_eq (Set.mem_image_of_mem _ hxA) hx₁ hl
        refine ⟨?_, h2, h3⟩
        rw [← hA₁.lgFiber_eq hx₁]
        exact ⟨Set.mem_image_of_mem _ hxA, hl'⟩

end TKVFModel

end PseudoExp.Section2
