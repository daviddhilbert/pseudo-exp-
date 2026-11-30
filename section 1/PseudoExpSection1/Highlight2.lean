module

public import PseudoExpSection1.Tempered
public import PseudoExpSection2.NewPointExtension
public import PseudoExpSection4.MainYin
public import PseudoExpSection4.MainYinRing
public import PseudoExpSection1.HahnVF
import all PseudoExpSection2.TKVFModels

/-!
# M6 and P17: a saturated extension of the Hahn model, and the second highlighted result

* **M6** (`exists_saturated_hahn`): for every regular `κ`, the Hahn model `𝕄` of `TKVF` has a
  `κ`-saturated elementary extension `𝕌` in `L_TK` that carries a model of `TKVF`
  (generalized Euler's `SaturatedExtension.exists_extension`, Section 2's `exists_tkvfModel`).
* **P17** (`highlight_2`): with `κ = (#𝕄 + #L_TK)⁺` and the base `S = 𝕄 ⊆ 𝕌`, the hypotheses
  `Hyp4X` of Section 4 hold, given Section 4's cited inputs for `T_an^D`. So Theorem 4.26 gives
  the diagram of Section 1:
  - `∫ : gsk VF_* ≃+* 𝒪 ⌞ 𝒪` (the top arrow), with `∫ 1 = 1`;
  - `ggk VF_* ≃+ ℤ` (the bottom arrow);
  - the square commutes: on `of x` the bottom arrow is the Euler characteristic of `∫ x`.

The correspondence between the `𝕄`-definable sets of `𝕌` and the definable sets of `𝕄` is in
`Definable.lean` and `HahnVF.lean` (S5). With it, `highlight_2_hahn` states the diagram for the
`VF_*` of `𝕄` itself: its definable sets and definable bijections.
-/

@[expose] public section

noncomputable section

set_option linter.style.haveILetI false

namespace PseudoExp.Section1

open FirstOrder FirstOrder.Language GeneralizedEuler.Section2 PseudoExp.Section2 HahnSeries
open Cardinal PseudoExp.Section4 TKVFModel

section Saturated

variable (h : DMMFacts) [LanD.Structure RealHahn] (e : ℝ ↪ₑ[LanD] RealHahn) (he : ∀ r, e r = hC r)
  (hF : InterpretsOrderedFieldTerms (A := RealHahn) termsD) (hull : VdDL27)

/-- **M6.** For every regular `κ`, the Hahn model has a `κ`-saturated elementary extension in
`L_TK` carrying a model of `TKVF` with the extension's structure. -/
theorem exists_saturated_hahn (κ : Cardinal.{0}) (hκ : κ.IsRegular) :
    ∃ (U : Type) (_ : LanD.Structure U) (_ : Field U) (_ : LinearOrder U)
      (_ : IsStrictOrderedRing U) (_ : TopologicalSpace U) (_ : OrderTopology U)
      (DU : TKVFModel (hypogenous_TanD h) (epigenous_TexpD h) U)
      (_ : @ElementaryEmbedding (LTK LanD) RealHahn U (hahnD h e he hF hull).toLTKStructure
        DU.toLTKStructure),
      @SaturatedExtension.IsSat (LTK LanD) U DU.toLTKStructure κ := by
  letI := (hahnD h e he hF hull).toLTKStructure
  obtain ⟨N, SN, j, hsat⟩ := SaturatedExtension.exists_extension (L := LTK LanD) RealHahn κ hκ
  have hN : N ⊨ TKVF (hypogenous_TanD h) TexpD :=
    ⟨fun φ hφ => (j.map_sentence φ).mp ((hahnD h e he hF hull).models_TKVF.realize_of_mem φ hφ)⟩
  obtain ⟨_, _, _, _, _, _, DN, hDN⟩ := exists_tkvfModel (hexp := epigenous_TexpD h) hN
  exact ⟨N, _, _, _, _, _, _, DN, hDN ▸ j, hDN ▸ hsat⟩

end Saturated

/-! ### P17: the second highlighted result -/

section Highlight

variable (h : DMMFacts) [LanD.Structure RealHahn] (e : ℝ ↪ₑ[LanD] RealHahn) (he : ∀ r, e r = hC r)
  (hF : InterpretsOrderedFieldTerms (A := RealHahn) termsD) (hull : VdDL27)

/-- The cardinal `κ = (#𝕄 + #L_TK)⁺`, regular and larger than the base and the language. -/
def kappaHahn : Cardinal.{0} :=
  Order.succ (max #RealHahn #(Σ i, (LTK LanD).Functions i))

omit [LanD.Structure RealHahn] in
theorem aleph0_le_card_hahn : ℵ₀ ≤ #RealHahn := by
  have h1 : #ℝ ≤ #RealHahn := Cardinal.mk_le_of_injective hC_injective
  exact (Cardinal.aleph0_le_mk ℝ).trans h1

omit [LanD.Structure RealHahn] in
theorem isRegular_kappaHahn : kappaHahn.IsRegular :=
  Cardinal.isRegular_succ (aleph0_le_card_hahn.trans (le_max_left _ _))

/-! #### The symbols of `L_TK` in a model of `TKVF` -/

section Symbols

variable {h : DMMFacts} {N : Type} [LanD.Structure N] [Field N] [LinearOrder N]
  [IsStrictOrderedRing N] [TopologicalSpace N] [OrderTopology N]
  (D : TKVFModel (hypogenous_TanD h) (epigenous_TexpD h) N)

omit [LanD.Structure RealHahn] in
theorem toLTK_funMap_inl {n : ℕ} (f : LanD.Functions n) (x : Fin n → N) :
    @Structure.funMap (LTK LanD) N D.toLTKStructure n (Sum.inl f) x = Structure.funMap f x :=
  rfl

omit [LanD.Structure RealHahn] in
theorem toLTK_funMap_vv (x : Fin 1 → N) :
    @Structure.funMap (LTK LanD) N D.toLTKStructure 1 (Sum.inr TKFunctions.vv) x = D.vv (x 0) :=
  rfl

omit [LanD.Structure RealHahn] in
include D in
theorem interprets_termsD_of : InterpretsOrderedFieldTerms (A := N) termsD := D.interprets_terms

end Symbols

/-- An elementary embedding of the Hahn model into a model of `TKVF` sends `0` to `0` and `1`
to `1`. -/
theorem hahn_preservesZeroOne {U : Type} [LanD.Structure U] [Field U] [LinearOrder U]
    [IsStrictOrderedRing U] [TopologicalSpace U] [OrderTopology U]
    (DU : TKVFModel (hypogenous_TanD h) (epigenous_TexpD h) U)
    (j : @ElementaryEmbedding (LTK LanD) RealHahn U (hahnD h e he hF hull).toLTKStructure
      DU.toLTKStructure) :
    PreservesZeroOne (j := j) := by
  have hFU : InterpretsOrderedFieldTerms (A := U) termsD := interprets_termsD_of DU
  have mf : ∀ {n : ℕ} (f : (LTK LanD).Functions n) (x : Fin n → RealHahn),
      j (@Structure.funMap (LTK LanD) RealHahn (hahnD h e he hF hull).toLTKStructure n f x) =
        @Structure.funMap (LTK LanD) U DU.toLTKStructure n f (j ∘ x) := fun f x =>
    @ElementaryEmbedding.map_fun _ _ _ (hahnD h e he hF hull).toLTKStructure DU.toLTKStructure
      j _ f x
  constructor
  · have := mf (Sum.inl AnFunc.zero : (LTK LanD).Functions 0) Fin.elim0
    rw [toLTK_funMap_inl, toLTK_funMap_inl, funMap_zero_eq hF,
      show (j ∘ Fin.elim0 : Fin 0 → U) = Fin.elim0 from funext fun i => i.elim0,
      funMap_zero_eq hFU] at this
    exact this
  · have := mf (Sum.inl AnFunc.one : (LTK LanD).Functions 0) Fin.elim0
    rw [toLTK_funMap_inl, toLTK_funMap_inl, funMap_one_eq hF,
      show (j ∘ Fin.elim0 : Fin 0 → U) = Fin.elim0 from funext fun i => i.elim0,
      funMap_one_eq hFU] at this
    exact this

/-- **P17. The second highlighted result** (Theorem 4.26 for `ℝ((t^ℝ))`). There is a saturated
elementary extension `𝕌` of the Hahn model with base `S = 𝕄` satisfying Section 4's `Hyp4X`, and
for it:
- `∫ : gsk VF_* ≃+* 𝒪 ⌞ 𝒪`, with `∫ 1 = 1` (Section 4's `Hyp4X.integral_one_yin`);
- `ggk VF_* ≃+ ℤ`;
- the bottom arrow on `of x` is the Euler characteristic of `∫ x`.

Assumes the cited inputs of M3 and Section 4's cited hypotheses for `T_an^D`; the model-dependent
ones are asked of every model of `TKVF`. -/
theorem highlight_2
    {Tconvex : (convexLanguage LanD).Theory} (hTc : TConvexQE (hypogenous_TanD h) Tconvex)
    (hres : ResidualStep (hypogenous_TanD h) (epigenous_TexpD h))
    (hval : ValuationalStep (hypogenous_TanD h) (epigenous_TexpD h))
    (hms : MarkerSteinhornTame.{0, 0, 0} TanD (hypogenous_TanD h).terms)
    (hthmA : TheoremA (hypogenous_TanD h) (epigenous_TexpD h))
    (hp58 : Prop58b (hypogenous_TanD h) (epigenous_TexpD h))
    (hl328 : Lemma328 (hypogenous_TanD h) (epigenous_TexpD h))
    (hcell : CellCover TanD (hypogenous_TanD h).terms)
    (hcont : TermContinuity (hypogenous_TanD h))
    (hvdd : ∀ {N : Type} [Field N] [LinearOrder N] [IsStrictOrderedRing N] [TopologicalSpace N]
      [OrderTopology N] [LanD.Structure N]
      (D : TKVFModel (hypogenous_TanD h) (epigenous_TexpD h) N), VdDEuler D)
    (hyin : ∀ {N : Type} [Field N] [LinearOrder N] [IsStrictOrderedRing N] [TopologicalSpace N]
      [OrderTopology N] [LanD.Structure N]
      (D : TKVFModel (hypogenous_TanD h) (epigenous_TexpD h) N), D.YinCor56)
    (hy324 : ∀ {N : Type} [Field N] [LinearOrder N] [IsStrictOrderedRing N] [TopologicalSpace N]
      [OrderTopology N] [LanD.Structure N]
      (D : TKVFModel (hypogenous_TanD h) (epigenous_TexpD h) N), D.YinLemma324)
    (hfam : ∀ {N : Type} [Field N] [LinearOrder N] [IsStrictOrderedRing N] [TopologicalSpace N]
      [OrderTopology N] [LanD.Structure N]
      (D : TKVFModel (hypogenous_TanD h) (epigenous_TexpD h) N), VdDFamily (hvdd D))
    (hY4 : ∀ {N : Type} [Field N] [LinearOrder N] [IsStrictOrderedRing N] [TopologicalSpace N]
      [OrderTopology N] [LanD.Structure N]
      (D : TKVFModel (hypogenous_TanD h) (epigenous_TexpD h) N), YinLemma524 D)
    (hY6 : ∀ {N : Type} [Field N] [LinearOrder N] [IsStrictOrderedRing N] [TopologicalSpace N]
      [OrderTopology N] [LanD.Structure N]
      (D : TKVFModel (hypogenous_TanD h) (epigenous_TexpD h) N), YinLemma526 D (hvdd D)) :
    ∃ (U : Type) (_ : LanD.Structure U) (_ : Field U) (_ : LinearOrder U)
      (_ : IsStrictOrderedRing U) (_ : TopologicalSpace U) (_ : OrderTopology U)
      (DU : TKVFModel (hypogenous_TanD h) (epigenous_TexpD h) U)
      (j : @ElementaryEmbedding (LTK LanD) RealHahn U (hahnD h e he hF hull).toLTKStructure
        DU.toLTKStructure)
      (H : DU.Hyp4X (Set.range j)) (hFam : VdDFamily H.vdd) (hY6' : YinLemma526 DU H.vdd),
      Nonempty (GVF H.closed ≃+* DimEuler2) ∧
      Nonempty (Algebra.GrothendieckAddGroup (GVF H.closed) ≃+ ℤ) ∧
      (∀ x : GVF H.closed,
        H.groupEquivYin hFam (hY4 DU) hY6' (Algebra.GrothendieckAddGroup.of x) =
          DimEuler2.euler (H.integralRingYin hFam (hY4 DU) hY6' x)) ∧
      H.integralRingYin hFam (hY4 DU) hY6' 1 = 1 := by
  obtain ⟨U, _, _, _, _, _, _, DU, j, hsat⟩ :=
    exists_saturated_hahn h e he hF hull kappaHahn isRegular_kappaHahn
  have hFU : InterpretsOrderedFieldTerms (A := U) termsD := interprets_termsD_of DU
  have mf : ∀ {n : ℕ} (f : (LTK LanD).Functions n) (x : Fin n → RealHahn),
      j (@Structure.funMap (LTK LanD) RealHahn (hahnD h e he hF hull).toLTKStructure n f x) =
        @Structure.funMap (LTK LanD) U DU.toLTKStructure n f (j ∘ x) := fun f x =>
    @ElementaryEmbedding.map_fun _ _ _ (hahnD h e he hF hull).toLTKStructure DU.toLTKStructure
      j _ f x
  have jinj : Function.Injective j :=
    @ElementaryEmbedding.injective _ _ _ (hahnD h e he hF hull).toLTKStructure DU.toLTKStructure j
  -- `j` preserves `0`, `1` and `*`
  have jzero : j 0 = 0 := (hahn_preservesZeroOne h e he hF hull DU j).zero
  have jone : j 1 = 1 := (hahn_preservesZeroOne h e he hF hull DU j).one
  have jmul : ∀ a b : RealHahn, j (a * b) = j a * j b := fun a b => by
    have := mf (Sum.inl AnFunc.mul : (LTK LanD).Functions 2) ![a, b]
    rw [toLTK_funMap_inl, toLTK_funMap_inl, funMap_mul_eq hF,
      show (j ∘ ![a, b] : Fin 2 → U) = ![j a, j b] by funext i; fin_cases i <;> rfl,
      funMap_mul_eq hFU] at this
    exact this
  -- the image of `𝕄` is closed under the symbols of `L_TK`
  have hcl : ∀ {n : ℕ} (f : (LTK LanD).Functions n) (x : Fin n → U),
      (∀ i, x i ∈ Set.range j) → @Structure.funMap (LTK LanD) U DU.toLTKStructure n f x ∈
        Set.range j := by
    intro n f x hx
    choose y hy using hx
    have hxy : x = j ∘ y := by funext i; exact (hy i).symm
    rw [hxy, ← mf]
    exact ⟨_, rfl⟩
  have hvec : ∀ {x : U}, x ∈ Set.range j → ∀ i, (![x] : Fin 1 → U) i ∈ Set.range j := by
    intro x hx i; fin_cases i; exact hx
  have hclosed : TKClosed DU (Set.range j) :=
    { closed := fun f x hx => hcl (Sum.inl f) x hx
      exp := fun x hx => hcl (Sum.inr TKFunctions.exp) ![x] (hvec hx)
      log := fun x hx => hcl (Sum.inr TKFunctions.log) ![x] (hvec hx)
      vv := fun x hx => hcl (Sum.inr TKFunctions.vv) ![x] (hvec hx)
      ac := fun x hx => hcl (Sum.inr TKFunctions.ac) ![x] (hvec hx)
      π := fun x hx => hcl (Sum.inr TKFunctions.π) ![x] (hvec hx) }
  -- a point of the base with signed value `≠ ±1`: the image of `t`
  set t0 : RealHahn := toLex (single (1 : ℝ) (1 : ℝ)) with ht0
  have hvvt : hvv t0 = hC (Real.exp (-1)) := by
    rw [hvv, ht0, lc_single, ord_single _ one_ne_zero]; norm_num
  have hgamma : ∃ s ∈ Set.range j, s ≠ 0 ∧ |DU.vv s| ≠ 1 := by
    refine ⟨j t0, ⟨t0, rfl⟩, ?_, ?_⟩
    · intro h0
      rw [← jzero] at h0
      exact t_pos.ne' (jinj h0)
    · intro habs
      -- `|y| = 1` gives `y * y = 1`, which pulls back to `𝕄`
      set y := DU.vv (j t0) with hy
      have hyy : y * y = 1 := by
        rcases abs_choice y with hy | hy <;> rw [hy] at habs
        · rw [habs, mul_one]
        · rw [show y * y = (-y) * (-y) by ring, habs, mul_one]
      have hvvj : y = j (hvv t0) := by
        have := mf (Sum.inr TKFunctions.vv : (LTK LanD).Functions 1) ![t0]
        rw [toLTK_funMap_vv, toLTK_funMap_vv] at this
        exact this.symm
      have hpull : j (hvv t0 * hvv t0) = j 1 := by
        rw [jmul, ← hvvj, hyy, jone]
      have h1 := jinj hpull
      rw [hvvt, ← map_mul, ← map_one hC] at h1
      have h2 := hC_injective h1
      have h3 : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
      nlinarith [Real.exp_pos (-1)]
  have hcard : #(Set.range j) < kappaHahn :=
    (Cardinal.mk_range_le).trans_lt ((le_max_left _ _).trans_lt (Order.lt_succ _))
  have hcardL : #(Σ i, (LTK LanD).Functions i) < kappaHahn :=
    (le_max_right _ _).trans_lt (Order.lt_succ _)
  let H : DU.Hyp4X (Set.range j) :=
    { Tconvex := Tconvex
      tconvex := hTc
      res := hres
      val := hval
      ms := hms
      thmA := hthmA
      p58 := hp58
      l328 := hl328
      cell := hcell
      closed := hclosed
      vdd := hvdd DU
      yin := hyin DU
      gamma := hgamma
      κ := kappaHahn
      sat := hsat
      card := hcard
      y324 := hy324 DU
      cont := hcont
      cardL := hcardL }
  refine ⟨U, _, _, _, _, _, _, DU, j, H, hfam DU, hY6 DU,
    ⟨H.integralRingYin (hfam DU) (hY4 DU) (hY6 DU)⟩,
    ⟨H.groupEquivYin (hfam DU) (hY4 DU) (hY6 DU)⟩, fun x => H.groupEquiv_of _ x,
    H.integral_one_yin _ _ _⟩

/-- **P17 for the paper's `VF_*` of `ℝ((t^ℝ))`** (decision S5). `VF_*` here is the category of
the `L_TK`-definable sets of `𝕄 = ℝ((t^ℝ))` and its definable bijections: Section 4's `VFObj` of
the Hahn model over the base `S = 𝕄`. Under the hypotheses of `highlight_2`:
- top arrow `φ = ∫ : gsk VF_*(𝕄) ≃+* 𝒪 ⌞ 𝒪`, an isomorphism for disjoint union and product,
  with `∫ 1 = 1`;
- bottom arrow `ψ : ggk VF_*(𝕄) ≃+ ℤ`, the groupification of `φ` followed by Section 4's
  identification `DimEuler2.groupEquiv` of the groupification of `𝒪 ⌞ 𝒪` with `ℤ`;
- the square commutes: the vertical arrows are the groupifications `of`, and on `of x` the
  bottom arrow is `DimEuler2.groupEquiv (of (∫ x))`, the Euler characteristic of `∫ x`.

`φ` is Section 4's `∫` in the saturated extension `𝕌` (`Hyp4X.integralRingYin`), transported along
`gvfRingEquiv`: the classes of `VF_*` over `𝕄` in `𝕌` and the classes of `VF_*` of `𝕄` correspond
through `A ↦ A ∩ 𝕄ⁿ` (`Definable.lean`, `HahnVF.lean`). The statement does not show that `φ` is
independent of the choice of `𝕌`. -/
theorem highlight_2_hahn
    {Tconvex : (convexLanguage LanD).Theory} (hTc : TConvexQE (hypogenous_TanD h) Tconvex)
    (hres : ResidualStep (hypogenous_TanD h) (epigenous_TexpD h))
    (hval : ValuationalStep (hypogenous_TanD h) (epigenous_TexpD h))
    (hms : MarkerSteinhornTame.{0, 0, 0} TanD (hypogenous_TanD h).terms)
    (hthmA : TheoremA (hypogenous_TanD h) (epigenous_TexpD h))
    (hp58 : Prop58b (hypogenous_TanD h) (epigenous_TexpD h))
    (hl328 : Lemma328 (hypogenous_TanD h) (epigenous_TexpD h))
    (hcell : CellCover TanD (hypogenous_TanD h).terms)
    (hcont : TermContinuity (hypogenous_TanD h))
    (hvdd : ∀ {N : Type} [Field N] [LinearOrder N] [IsStrictOrderedRing N] [TopologicalSpace N]
      [OrderTopology N] [LanD.Structure N]
      (D : TKVFModel (hypogenous_TanD h) (epigenous_TexpD h) N), VdDEuler D)
    (hyin : ∀ {N : Type} [Field N] [LinearOrder N] [IsStrictOrderedRing N] [TopologicalSpace N]
      [OrderTopology N] [LanD.Structure N]
      (D : TKVFModel (hypogenous_TanD h) (epigenous_TexpD h) N), D.YinCor56)
    (hy324 : ∀ {N : Type} [Field N] [LinearOrder N] [IsStrictOrderedRing N] [TopologicalSpace N]
      [OrderTopology N] [LanD.Structure N]
      (D : TKVFModel (hypogenous_TanD h) (epigenous_TexpD h) N), D.YinLemma324)
    (hfam : ∀ {N : Type} [Field N] [LinearOrder N] [IsStrictOrderedRing N] [TopologicalSpace N]
      [OrderTopology N] [LanD.Structure N]
      (D : TKVFModel (hypogenous_TanD h) (epigenous_TexpD h) N), VdDFamily (hvdd D))
    (hY4 : ∀ {N : Type} [Field N] [LinearOrder N] [IsStrictOrderedRing N] [TopologicalSpace N]
      [OrderTopology N] [LanD.Structure N]
      (D : TKVFModel (hypogenous_TanD h) (epigenous_TexpD h) N), YinLemma524 D)
    (hY6 : ∀ {N : Type} [Field N] [LinearOrder N] [IsStrictOrderedRing N] [TopologicalSpace N]
      [OrderTopology N] [LanD.Structure N]
      (D : TKVFModel (hypogenous_TanD h) (epigenous_TexpD h) N), YinLemma526 D (hvdd D)) :
    ∃ (φ : GVF (tkClosed_univ (hahnD h e he hF hull)) ≃+* DimEuler2)
      (ψ : Algebra.GrothendieckAddGroup (GVF (tkClosed_univ (hahnD h e he hF hull))) ≃+ ℤ),
      φ 1 = 1 ∧ ψ = (grothendieckCongr φ.toAddEquiv).trans DimEuler2.groupEquiv ∧
      (∀ x, ψ (Algebra.GrothendieckAddGroup.of x) =
        DimEuler2.groupEquiv (Algebra.GrothendieckAddGroup.of (φ x))) ∧
      ∀ x, ψ (Algebra.GrothendieckAddGroup.of x) = DimEuler2.euler (φ x) := by
  obtain ⟨U, _, _, _, _, _, _, DU, j, H, hFam, hY6', -, -, -, hone⟩ :=
    highlight_2 h e he hF hull hTc hres hval hms hthmA hp58 hl328 hcell hcont hvdd hyin hy324
      hfam hY4 hY6
  have hj := hahn_preservesZeroOne h e he hF hull DU j
  set φ := (gvfRingEquiv H.closed hj).symm.trans (H.integralRingYin hFam (hY4 DU) hY6')
  have hsq : ∀ x, ((grothendieckCongr φ.toAddEquiv).trans DimEuler2.groupEquiv)
      (Algebra.GrothendieckAddGroup.of x) =
        DimEuler2.groupEquiv (Algebra.GrothendieckAddGroup.of (φ x)) := fun x => by
    rw [AddEquiv.trans_apply, grothendieckCongr_of]
    rfl
  have hφ1 : φ 1 = 1 := by
    have h1 : (gvfRingEquiv H.closed hj).symm 1 = 1 := by
      rw [RingEquiv.symm_apply_eq]
      exact (gvfEquiv_one H.closed).symm
    show H.integralRingYin hFam (hY4 DU) hY6' ((gvfRingEquiv H.closed hj).symm 1) = 1
    rw [h1]
    exact hone
  refine ⟨φ, (grothendieckCongr φ.toAddEquiv).trans DimEuler2.groupEquiv, hφ1, rfl, hsq,
    fun x => ?_⟩
  rw [hsq, DimEuler2.groupEquiv_of]

end Highlight

end PseudoExp.Section1
