module

public import PseudoExpSection3.Lemma39Prep

/-!
# Lemma 3.9: the disc-to-disc reduction

In the proof of Lemma 3.9, after `A`, `B` are `RV`-pullbacks and `f` is `rv`-contractible, the
cited [Yin I, Lemma 3.24] gives a finite partition on which `f` has the disc-to-disc property, and
the partition is made a union of polydiscs by special bijections. Here `f` is not definable in the
`T_convex`-reduct; on each polydisc `𝔮` it is, over `S ∪ KΔ(𝔮)` (it is locally `L_TRV`-definable,
`LocL`). So the cited lemma is applied polydisc by polydisc, and the partitions are made uniform by
compactness: each is an instance of a *partition scheme* (formulas with parameters given by
recipes), and finitely many schemes suffice.

* `PartScheme`, `PartScheme.piece`, `WSet`: partition schemes, their pieces, and the points where a
  scheme gives a partition of the `rv`-disc with the disc-to-disc property (`tkDef_WSet`).
* `exists_partScheme`: at each point whose `VF`-coordinate is not frozen, some scheme works
  (the cited `YinLemma324` over `S ∪ KΔ(𝔮)`).
* `Hyp34.dtdpStep`: after successive special bijections on the domain, the data of the
  construction of [Yin I, Lemma 5.10] hold (`MirrorData`).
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

variable {D : TKVFModel hT hexp M}

open Classical

variable {S : Set M}

/-! ### Frozen coordinates stay frozen -/

theorem GeoValid.frozen_image' {K : ℕ} {X : Set (Fin K → M)} {cs : List (SComp M K)}
    (h : D.GeoValid X cs) {x : Fin K → M} (hx : x ∈ X) :
    D.frozen X (D.lgv x) ⊆ D.frozen (D.chainFun cs '' X) (D.lgv (D.chainFun cs x)) := by
  induction cs generalizing X x with
  | nil =>
    intro i hi
    rw [image_chainFun_nil]
    exact hi
  | cons c cs ih =>
    obtain ⟨hc, hcs⟩ := h
    intro i hi
    have h2 := ih hcs (Set.mem_image_of_mem _ hx) (hc.frozen_image hx hi)
    rw [image_chainFun_cons]
    exact h2

theorem Reach.frozen_image {K K' : ℕ} {X : Set (Fin K → M)} {Y : Set (Fin K' → M)}
    {φ : (Fin K → M) → (Fin K' → M)} (h : D.Reach S X Y φ) {o : Fin K} (ho : o.val = 0)
    {x : Fin K → M} (hx : x ∈ X) (hfr : o ∈ D.frozen X (D.lgv x)) :
    ∀ o' : Fin K', o'.val = 0 → o' ∈ D.frozen Y (D.lgv (φ x)) := by
  induction h with
  | refl =>
    intro o' ho'
    obtain rfl : o' = o := Fin.ext (ho'.trans ho.symm)
    exact hfr
  | @step K₁ Y₁ φ₁ ℓ cs hR _ hcs ih =>
    intro o' ho'
    have hK₁ : 0 < K₁ := lt_of_lt_of_le (by have := o.isLt; omega) hR.le
    have h1 := mem_frozen_padTo ℓ (ih ⟨0, hK₁⟩ rfl)
    have h2 := GeoValid.frozen_image' hcs.geoValid ⟨_, hR.mem hx, rfl⟩ h1
    obtain rfl : o' = Fin.castAdd ℓ ⟨0, hK₁⟩ := Fin.ext (by simp [ho'])
    exact h2

/-! ### Partition schemes -/

/-- A uniform family of finite partitions of `rv`-discs: per piece, a formula of the
`T_convex`-reduct in one variable, with parameters given by recipes in the `lg`-data. -/
structure PartScheme (S : Set M) (K : ℕ) : Type u where
  n : ℕ
  k : Fin n → ℕ
  R : (i : Fin n) → Fin (k i) → Recipe (L := L) S K
  φ : (i : Fin n) → (convexLanguage L).Formula (Fin (k i) ⊕ Fin 1)

variable (D) in
/-- The `i`-th piece of a partition scheme at the `lg`-data `d`. -/
@[expose] def PartScheme.piece {K : ℕ} (ρ : PartScheme (L := L) S K) (i : Fin ρ.n)
    (d : Fin K → M) : Set M :=
  {t | (letI := convexStructure D.valuationSubring L;
    (ρ.φ i).Realize (Sum.elim (fun j => Recipe.val D d (ρ.R i j)) fun _ => t))}

theorem tkDef_piece (hS : TKClosed D S) {K : ℕ} (ρ : PartScheme (L := L) S K) (i : Fin ρ.n) :
    D.TKDef S {v : Fin K ⊕ Fin 1 → M | v (Sum.inr 0) ∈ ρ.piece D i (D.lgv (v ∘ Sum.inl))} := by
  have hpar : D.TKFunV S fun v : Fin K ⊕ Fin 1 → M =>
      (Sum.elim (fun j => Recipe.val D (D.lgv (v ∘ Sum.inl)) (ρ.R i j))
        fun _ : Fin 1 => v (Sum.inr 0) : Fin (ρ.k i) ⊕ Fin 1 → M) := by
    refine tkFunV_of_coords fun q => ?_
    rcases q with j | _
    · exact (tkFun1_recipe_val hS (ρ.R i j)).comp_vecV (tkFunV_comp_map Sum.inl).lgv
    · exact tkFun1_var (Sum.inr 0)
  exact hpar.preimage (tkDef_convexFormula (ρ.φ i) S)

variable (D) in
/-- The points where the scheme `ρ` gives a cover of the `rv`-disc of coordinate `o` by pieces on
which `F` (coordinate `o'`, along the disc) has the disc-to-disc property. -/
@[expose] def WSet {K K' : ℕ} (F : (Fin K → M) → (Fin K' → M)) (o : Fin K) (o' : Fin K')
    (ρ : PartScheme (L := L) S K) : Set (Fin K → M) :=
  {y | (∀ t, D.lg t = D.lg (y o) → ∃ i, t ∈ ρ.piece D i (D.lgv y)) ∧
    ∀ i, D.Dtdp (ρ.piece D i (D.lgv y) ∩ {t | D.lg t = D.lg (y o)})
      (fun t => F (Function.update y o t) o')}

theorem tkFunV_update {K : ℕ} (o : Fin K) :
    D.TKFunV S fun v : Fin K ⊕ Fin 1 → M => Function.update (v ∘ Sum.inl) o (v (Sum.inr 0)) := by
  refine tkFunV_of_coords fun j => ?_
  by_cases hj : j = o
  · subst hj
    exact (tkFun1_var (Sum.inr 0)).congr fun v => by simp
  · exact (tkFun1_var (Sum.inl j)).congr fun v => by simp [Function.update_of_ne hj]

theorem tkDef_WSet (hS : TKClosed D S) {K K' : ℕ} {F : (Fin K → M) → (Fin K' → M)}
    (hF : D.TKFunV S F) (o : Fin K) (o' : Fin K') (ρ : PartScheme (L := L) S K) :
    D.TKDef S (D.WSet F o o' ρ) := by
  have hpc := tkDef_piece hS ρ
  have hH : D.TKFun1 S fun v : Fin K ⊕ Fin 1 → M =>
      F (Function.update (v ∘ Sum.inl) o (v (Sum.inr 0))) o' :=
    (hF.coord o').comp_vecV (tkFunV_update o)
  have hlg : D.TKDef S {v : Fin K ⊕ Fin 1 → M | D.lg (v (Sum.inr 0)) = D.lg (v (Sum.inl o))} :=
    tkDef_eq (tkFun1_var _).lg (tkFun1_var _).lg
  have h1 : D.TKDef S {y : Fin K → M | ∀ t, D.lg t = D.lg (y o) →
      ∃ i, t ∈ ρ.piece D i (D.lgv y)} := by
    refine tkDef_forall1 (R := fun y t => D.lg t = D.lg (y o) →
      ∃ i, t ∈ ρ.piece D i (D.lgv y)) ?_
    refine (hlg.imp (tkDef_iUnion_fin fun i => hpc i)).congr ?_
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Function.comp_apply]
  have h2 : D.TKDef S {y : Fin K → M | ∀ i, D.Dtdp (ρ.piece D i (D.lgv y) ∩
      {t | D.lg t = D.lg (y o)}) (fun t => F (Function.update y o t) o')} := by
    refine (tkDef_iInter fun i => tkDef_dtdp ((hpc i).inter hlg) hH).congr ?_
    ext y
    simp only [Set.mem_iInter]
    rfl
  exact h1.inter h2

/-! ### At each point, some scheme works -/

/-- **[Yin I, Lemma 3.24] on one polydisc.** At a point `y` whose `VF`-coordinate is not frozen,
`F` (coordinate `o'`) is `L_TRV`-definable over `S ∪ KΔ` of the polydisc, and the cited lemma gives
a partition of the `rv`-disc with the disc-to-disc property, which is an instance of a scheme. -/
theorem exists_partScheme (H : D.Hyp34 S) (hYin : D.YinLemma324) {K K' : ℕ}
    {Y : Set (Fin K → M)} {o : Fin K} (ho : o.val = 0) (hYone : D.OneVFAt Y o)
    (hYpb : D.IsRVPullback Y) {Z : Set (Fin K' → M)} {o' : Fin K'} (hZone : D.OneVFAt Z o')
    {F : (Fin K → M) → (Fin K' → M)} (hbij : Set.BijOn F Y Z)
    (hcontr : ∀ y ∈ Y, ∀ y' ∈ Y, D.lgv y = D.lgv y' → D.lgv (F y) = D.lgv (F y'))
    (hloc : D.LocL S Y fun y => F y o') {y : Fin K → M} (hy : y ∈ Y)
    (hnf : o ∉ D.frozen Y (D.lgv y)) : ∃ ρ : PartScheme (L := L) S K, y ∈ D.WSet F o o' ρ := by
  obtain ⟨μ, hμ, hμv⟩ := hloc.2 y hy
  set d := D.lgv y with hd
  set P := S ∪ D.KΔof S d with hP
  have hdP : ∀ j, d j ∈ P := fun j => Or.inr (mem_KΔof (D.lgv_mem_KΔ y) j)
  have hyj : ∀ j, j ≠ o → y j = d j := fun j hj => hYone y hy j hj
  -- the points of the polydisc
  have hpol : ∀ t, D.lg t = D.lg (y o) →
      Function.update y o t ∈ Y ∧ D.lgv (Function.update y o t) = d := fun t ht =>
    (OneVF.polyd_iff_at ho hYone hYpb hy hnf _).mpr
      ⟨by simpa using ht, fun j hj => by simp [Function.update_of_ne hj]⟩
  let hf : M → M := fun t => μ (Function.update y o t)
  have hhv : ∀ t, D.lg t = D.lg (y o) → hf t = F (Function.update y o t) o' :=
    fun t ht => hμv _ (hpol t ht).1 (hpol t ht).2
  -- definability over `P`
  have hhdef : D.CFun1 P fun v : Fin 1 → M => hf (v 0) := by
    have h1 : D.CFun1 P fun v : Fin 1 → M =>
        μ fun j => (fun (j : Fin K) (v : Fin 1 → M) => if j = o then v 0 else d j) j v :=
      hμ.comp_vec fun j => by
        split_ifs with hj
        · exact cFun1_var 0
        · exact cFun1_const (hdP j)
    refine h1.congr fun v => ?_
    show μ _ = μ _
    congr 1
    funext j
    by_cases hj : j = o
    · subst hj; simp
    · simp [hj, hyj j hj]
  have hgraph : D.CDefOn P {v : Fin 2 → M | v 0 ∈ {t | D.lg t = D.lg (y o)} ∧ v 1 = hf (v 0)} := by
    have h1 : D.CDefOn P {v : Fin 2 → M | D.lg (v 0) = D.lg (y o)} :=
      cDefOn_lg_eq (cFun1_var 0) (D.lg_mem_KΔ _) (hdP o)
    have h2 : D.CDefOn P {v : Fin 2 → M | v 1 = hf (v 0)} :=
      cDefOn_eq (cFun1_var 1) (hhdef.comp_vec (g := fun _ v => v 0) fun _ => cFun1_var 0)
    exact (h1.inter h2).congr rfl
  have hinj : Set.InjOn hf {t | D.lg t = D.lg (y o)} := by
    intro t ht t' ht' e
    rw [hhv t ht, hhv t' ht'] at e
    have hFe : F (Function.update y o t) = F (Function.update y o t') := by
      funext j
      by_cases hj : j = o'
      · subst hj; exact e
      · have hl := hcontr _ (hpol t ht).1 _ (hpol t' ht').1
          ((hpol t ht).2.trans (hpol t' ht').2.symm)
        rw [hZone _ (hbij.mapsTo (hpol t ht).1) j hj, hZone _ (hbij.mapsTo (hpol t' ht').1) j hj]
        exact congrFun hl j
    have := hbij.injOn (hpol t ht).1 (hpol t' ht').1 hFe
    simpa using congrFun this o
  have hΓ : ∃ p ∈ P, p ≠ 0 ∧ |D.vv p| ≠ 1 := by
    obtain ⟨s, hs, h0, h1⟩ := H.gamma
    exact ⟨s, Or.inl hs, h0, h1⟩
  obtain ⟨n, C, hCdef, hcov, -, hdt⟩ := hYin P hΓ _ hf hgraph hinj
  -- the pieces as instances of a scheme
  choose k p hp φ hφ using fun i => cdefOn_iff_exists_params.mp (hCdef i)
  choose R hR using fun i j => exists_recipe (L := L) (D := D) d (hp i j)
  have hpc : ∀ i, PartScheme.piece D ⟨n, k, R, φ⟩ i d = C i := by
    intro i
    ext t
    have := Set.ext_iff.mp (hφ i) (fun _ => t)
    simp only [Set.mem_ofPred_eq] at this
    have hpar : (fun j => Recipe.val D d (R i j)) = p i := funext fun j => (hR i j).symm
    show (letI := convexStructure D.valuationSubring L;
      (φ i).Realize (Sum.elim (fun j => Recipe.val D d (R i j)) fun _ => t)) ↔ t ∈ C i
    rw [hpar]
    exact this.symm
  have hCsub : ∀ i, C i ⊆ {t | D.lg t = D.lg (y o)} := fun i t ht => by
    rw [← hcov]; exact Set.mem_iUnion.mpr ⟨i, ht⟩
  refine ⟨⟨n, k, R, φ⟩, fun t ht => ?_, fun i => ?_⟩
  · have : t ∈ ⋃ i, C i := by rw [hcov]; exact ht
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp this
    exact ⟨i, by rw [← hd, hpc]; exact hi⟩
  · have e : PartScheme.piece D ⟨n, k, R, φ⟩ i (D.lgv y) ∩ {t | D.lg t = D.lg (y o)} = C i := by
      rw [← hd, hpc]; exact Set.inter_eq_left.mpr (hCsub i)
    rw [e]
    exact (hdt i).congr fun t ht => hhv t (hCsub i ht)

/-! ### The reduction -/

/-- **The disc-to-disc reduction in the proof of Lemma 3.9.** Let `F : Y → Z` be a definable
bijection between `RV`-pullbacks with one `VF`-coordinate each, `rv`-contractible, with its
`VF`-coordinate locally `L_TRV`-definable. After successive special bijections `φ₄` on `Y`, the
transported bijection has the data of the construction of [Yin I, Lemma 5.10] (`MirrorData`).
Assumes the cited [Yin I, Lemma 3.24] (`YinLemma324`). -/
theorem Hyp34.dtdpStep (H : D.Hyp34 S) (hYin : D.YinLemma324) {K K' : ℕ}
    {Y : Set (Fin K → M)} {o : Fin K} (ho : o.val = 0) (hYdef : D.TKDef S Y)
    (hYpb : D.IsRVPullback Y) (hYone : D.OneVFAt Y o) {Z : Set (Fin K' → M)} {o' : Fin K'}
    (hZdef : D.TKDef S Z) (hZpb : D.IsRVPullback Z) (hZone : D.OneVFAt Z o')
    {F : (Fin K → M) → (Fin K' → M)} (hF : D.TKFunV S F) (hbij : Set.BijOn F Y Z)
    (hcontr : ∀ y ∈ Y, ∀ y' ∈ Y, D.lgv y = D.lgv y' → D.lgv (F y) = D.lgv (F y'))
    (hloc : D.LocL S Y fun y => F y o') :
    ∃ (K₄ : ℕ) (Y₄ : Set (Fin K₄ → M)) (φ₄ : (Fin K → M) → (Fin K₄ → M))
      (F₄ : (Fin K₄ → M) → (Fin K' → M)) (o₄ : Fin K₄), o₄.val = 0 ∧ D.Reach S Y Y₄ φ₄ ∧
      (∀ y ∈ Y, F₄ (φ₄ y) = F y) ∧ D.MirrorData S o₄ o' Y₄ Z F₄ := by
  obtain ⟨κ, hsat, hSκ⟩ := H.sat
  -- the points where the `VF`-coordinate is not frozen, and a finite cover by schemes
  let X : Set (Fin K → M) := {y | y ∈ Y ∧ o ∉ D.frozen Y (D.lgv y)}
  have hid : D.TKFunV S fun z : Fin K → M => z := tkFunV_comp_map id
  have hX : D.TKDef S X := (hYdef.inter (tkDef_mem_frozen hYdef o hid.lgv).compl).congr rfl
  have hcov : X ⊆ ⋃ ρ : PartScheme (L := L) S K, D.WSet F o o' ρ := fun y hy =>
    Set.mem_iUnion.mpr (exists_partScheme H hYin ho hYone hYpb hZone hbij hcontr hloc hy.1 hy.2)
  obtain ⟨s, hs⟩ := (letI := D.toLTKStructure;
    exists_finite_subcover hsat hSκ hX (fun ρ => tkDef_WSet H.closed hF o o' ρ) hcov)
  -- the pieces, made unions of polydiscs
  let ι := Σ ρ : s, Fin ρ.1.n
  let Xs : ι → Set (Fin K → M) := fun q =>
    {y | y ∈ X ∧ y ∈ D.WSet F o o' q.1.1 ∧ y o ∈ q.1.1.piece D q.2 (D.lgv y)}
  have hXs : ∀ q, D.TKDef S (Xs q) := by
    intro q
    have hel : D.TKFunV S fun y : Fin K → M => (Sum.elim y fun _ : Fin 1 => y o) :=
      tkFunV_of_coords fun j => by
        rcases j with j | _
        · exact tkFun1_var j
        · exact tkFun1_var o
    exact (hX.inter ((tkDef_WSet H.closed hF o o' q.1.1).inter
      (hel.preimage (tkDef_piece H.closed q.1.1 q.2)))).congr rfl
  obtain ⟨K₄, Y₄, φ₄, hR₄, hsep⟩ := H.sepType hYdef hYpb hXs
  -- the transported bijection
  choose F₄c hF₄c hF₄v using fun j => hR₄.tkFun1 hYdef (hF.coord j)
  let F₄ : (Fin K₄ → M) → (Fin K' → M) := fun x j => F₄c j x
  have hF₄ : ∀ y ∈ Y, F₄ (φ₄ y) = F y := fun y hy => funext fun j => hF₄v j y hy
  have hK₄ : 0 < K₄ := lt_of_lt_of_le (by have := o.isLt; omega) hR₄.le
  let o₄ : Fin K₄ := ⟨0, hK₄⟩
  have hY₄one : D.OneVFAt Y₄ o₄ := hR₄.oneVFAt ho hYone o₄ rfl
  have hY₄pb : D.IsRVPullback Y₄ := hR₄.isRVPullback hYpb
  have hY₄def : D.TKDef S Y₄ := hR₄.tkDef hYdef
  refine ⟨K₄, Y₄, φ₄, F₄, o₄, rfl, hR₄, hF₄, ?_⟩
  obtain rfl : Y₄ = φ₄ '' Y := hR₄.image
  -- the polydisc of a point of `Y₄` whose `VF`-coordinate is not frozen
  have key : ∀ y₀ ∈ Y, o₄ ∉ D.frozen (φ₄ '' Y) (D.lgv (φ₄ y₀)) → ∃ C : Set M,
      φ₄ y₀ o₄ ≠ 0 ∧ D.Dtdp C (fun t => F (Function.update y₀ o t) o') ∧
      Set.InjOn (fun t => F (Function.update y₀ o t) o') C ∧
      D.oDisc (y₀ o) (φ₄ y₀ o₄) ⊆ C ∧
      ∀ t, D.lg t = D.lg (φ₄ y₀ o₄) →
        Function.update (φ₄ y₀) o₄ t ∈ φ₄ '' Y ∧
        D.lgv (Function.update (φ₄ y₀) o₄ t) = D.lgv (φ₄ y₀) ∧
        F₄ (Function.update (φ₄ y₀) o₄ t) = F (Function.update y₀ o (t + (y₀ o - φ₄ y₀ o₄))) ∧
        t + (y₀ o - φ₄ y₀ o₄) ∈ D.oDisc (y₀ o) (φ₄ y₀ o₄) ∧
        Function.update y₀ o (t + (y₀ o - φ₄ y₀ o₄)) ∈ Y ∧
        D.lgv (Function.update y₀ o (t + (y₀ o - φ₄ y₀ o₄))) = D.lgv y₀ := by
    intro y₀ hy₀ hnf₄
    have hnf : o ∉ D.frozen Y (D.lgv y₀) := fun h' => hnf₄ (hR₄.frozen_image ho hy₀ h' o₄ rfl)
    have ha0 : φ₄ y₀ o₄ ≠ 0 := by
      intro h0
      apply hnf₄
      intro y' _ hl
      have h1 : D.lg (y' o₄) = D.lg (φ₄ y₀ o₄) := congrFun hl o₄
      rw [h0, D.lg_zero, D.lg_eq_zero_iff] at h1
      show y' o₄ = D.lg (φ₄ y₀ o₄)
      rw [h1, h0, D.lg_zero]
    -- the points of the polydisc of `φ₄ y₀`, and their preimages
    have hpt : ∀ t, D.lg t = D.lg (φ₄ y₀ o₄) →
        Function.update (φ₄ y₀) o₄ t ∈ φ₄ '' Y ∧
        D.lgv (Function.update (φ₄ y₀) o₄ t) = D.lgv (φ₄ y₀) ∧
        ∃ yt ∈ Y, φ₄ yt = Function.update (φ₄ y₀) o₄ t ∧ D.lgv yt = D.lgv y₀ ∧
          yt = Function.update y₀ o (t + (y₀ o - φ₄ y₀ o₄)) := by
      intro t ht
      have hmem := (OneVF.polyd_iff_at rfl hY₄one hY₄pb ⟨y₀, hy₀, rfl⟩ hnf₄
        (Function.update (φ₄ y₀) o₄ t)).mpr
        ⟨by simpa using ht, fun j hj => by simp [Function.update_of_ne hj]⟩
      obtain ⟨yt, hyt, he⟩ := hmem.1
      have hl4 : D.lgv (φ₄ yt) = D.lgv (φ₄ y₀) := by rw [he]; exact hmem.2
      have hlt : D.lgv yt = D.lgv y₀ := hR₄.injOn_lgv.2 _ hyt _ hy₀ hl4
      have htr := hR₄.translate ho hYone hyt hy₀ hl4 o₄ rfl
      rw [he, Function.update_self] at htr
      refine ⟨hmem.1, hmem.2, yt, hyt, he, hlt, ?_⟩
      funext j
      by_cases hj : j = o
      · subst hj
        rw [Function.update_self]
        linarith
      · rw [Function.update_of_ne hj, hYone yt hyt j hj, hYone y₀ hy₀ j hj]
        exact congrFun hlt j
    -- the piece of `y₀`
    obtain ⟨ρ, hρs, hρ⟩ : ∃ ρ ∈ s, y₀ ∈ D.WSet F o o' ρ := by
      have := hs ⟨hy₀, hnf⟩
      simpa using this
    obtain ⟨i, hi⟩ := hρ.1 (y₀ o) rfl
    have hq : y₀ ∈ Xs ⟨⟨ρ, hρs⟩, i⟩ := ⟨⟨hy₀, hnf⟩, hρ, hi⟩
    -- the points of `Y` on the polydisc of `y₀`
    have hpolY : ∀ t, D.lg t = D.lg (y₀ o) →
        Function.update y₀ o t ∈ Y ∧ D.lgv (Function.update y₀ o t) = D.lgv y₀ := fun t ht =>
      (OneVF.polyd_iff_at ho hYone hYpb hy₀ hnf _).mpr
        ⟨by simpa using ht, fun j hj => by simp [Function.update_of_ne hj]⟩
    refine ⟨ρ.piece D i (D.lgv y₀) ∩ {t | D.lg t = D.lg (y₀ o)}, ha0, hρ.2 i, ?_, ?_,
      fun t ht => ?_⟩
    · intro t ht t' ht' e
      have hFe : F (Function.update y₀ o t) = F (Function.update y₀ o t') := by
        funext j
        by_cases hj : j = o'
        · subst hj; exact e
        · have hl := hcontr _ (hpolY t ht.2).1 _ (hpolY t' ht'.2).1
            ((hpolY t ht.2).2.trans (hpolY t' ht'.2).2.symm)
          rw [hZone _ (hbij.mapsTo (hpolY t ht.2).1) j hj,
            hZone _ (hbij.mapsTo (hpolY t' ht'.2).1) j hj]
          exact congrFun hl j
      have := hbij.injOn (hpolY t ht.2).1 (hpolY t' ht'.2).1 hFe
      simpa using congrFun this o
    · intro s' hs'
      have ht : D.lg (s' - (y₀ o - φ₄ y₀ o₄)) = D.lg (φ₄ y₀ o₄) := by
        rw [D.lg_eq_lg_iff ha0, show s' - (y₀ o - φ₄ y₀ o₄) - φ₄ y₀ o₄ = s' - y₀ o by ring]
        exact hs'
      obtain ⟨-, -, yt, hyt, he, hlt, hyte⟩ := hpt _ ht
      have hmq : yt ∈ Xs ⟨⟨ρ, hρs⟩, i⟩ :=
        (hsep ⟨⟨ρ, hρs⟩, i⟩ y₀ hy₀ yt hyt (by rw [he]; exact
          ((OneVF.polyd_iff_at rfl hY₄one hY₄pb ⟨y₀, hy₀, rfl⟩ hnf₄ _).mpr
            ⟨by simpa using ht, fun j hj => by simp [Function.update_of_ne hj]⟩).2.symm)).mp hq
      have hyto : yt o = s' := by
        rw [hyte, Function.update_self]; ring
      refine ⟨?_, ?_⟩
      · have := hmq.2.2
        rw [hyto, hlt] at this
        exact this
      · show D.lg s' = D.lg (y₀ o)
        rw [← hyto]
        exact congrFun hlt o
    · obtain ⟨hm, hl, yt, hyt, he, hlt, hyte⟩ := hpt t ht
      refine ⟨hm, hl, ?_, ?_, hyte ▸ hyt, hyte ▸ hlt⟩
      · rw [← he, hF₄ yt hyt, hyte]
      · show |D.vv (t + (y₀ o - φ₄ y₀ o₄) - y₀ o)| < |D.vv (φ₄ y₀ o₄)|
        rw [show t + (y₀ o - φ₄ y₀ o₄) - y₀ o = t - φ₄ y₀ o₄ by ring]
        exact (D.lg_eq_lg_iff ha0).mp ht
  -- a point of a polydisc is an update of its center
  have hupd : ∀ y₀ ∈ Y, o₄ ∉ D.frozen (φ₄ '' Y) (D.lgv (φ₄ y₀)) → ∀ a' ∈ φ₄ '' Y,
      D.lgv a' = D.lgv (φ₄ y₀) →
      D.lg (a' o₄) = D.lg (φ₄ y₀ o₄) ∧ a' = Function.update (φ₄ y₀) o₄ (a' o₄) := by
    intro y₀ hy₀ hnf₄ a' ha' hl
    obtain ⟨h0, hj⟩ := (OneVF.polyd_iff_at rfl hY₄one hY₄pb ⟨y₀, hy₀, rfl⟩ hnf₄ a').mp ⟨ha', hl⟩
    refine ⟨h0, funext fun j => ?_⟩
    by_cases hjo : j = o₄
    · subst hjo; rw [Function.update_self]
    · rw [Function.update_of_ne hjo, hj j hjo]
  refine ⟨hY₄one, hZone, hY₄pb, hZpb, hY₄def, hZdef, tkFunV_of_coords hF₄c, ⟨?_, ?_, ?_⟩, ?_,
    ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [hF₄ y hy]
    exact hbij.mapsTo hy
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ e
    rw [hF₄ y hy, hF₄ y' hy'] at e
    rw [hbij.injOn hy hy' e]
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := hbij.surjOn hz
    exact ⟨φ₄ y, ⟨y, hy, rfl⟩, hF₄ y hy⟩
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ hl
    rw [hF₄ y hy, hF₄ y' hy']
    exact hcontr y hy y' hy' (hR₄.injOn_lgv.2 y hy y' hy' hl)
  · rintro _ ⟨y₀, hy₀, rfl⟩ hnf₄
    obtain ⟨C, ha0, hdt, -, hsub, hpts⟩ := key y₀ hy₀ hnf₄
    obtain ⟨c', r', hr', himg⟩ := hdt.1 (y₀ o) (φ₄ y₀ o₄) ha0 hsub
    refine ⟨c', r', hr', fun b hb hbl => ⟨?_, fun hb0 => ?_⟩⟩
    · rintro ⟨a', ⟨ha', hl'⟩, rfl⟩
      obtain ⟨h0, ha'e⟩ := hupd y₀ hy₀ hnf₄ a' ha' hl'
      obtain ⟨-, -, hFe, hdisc, -, -⟩ := hpts (a' o₄) h0
      rw [ha'e, hFe, ← himg]
      exact ⟨_, hdisc, rfl⟩
    · rw [← himg] at hb0
      obtain ⟨s', hs', hse⟩ := hb0
      have ht : D.lg (s' - (y₀ o - φ₄ y₀ o₄)) = D.lg (φ₄ y₀ o₄) := by
        rw [D.lg_eq_lg_iff ha0, show s' - (y₀ o - φ₄ y₀ o₄) - φ₄ y₀ o₄ = s' - y₀ o by ring]
        exact hs'
      obtain ⟨hm, hl, hFe, -, hyY, hyl⟩ := hpts _ ht
      rw [show s' - (y₀ o - φ₄ y₀ o₄) + (y₀ o - φ₄ y₀ o₄) = s' by ring] at hFe hyY hyl
      refine ⟨_, ⟨hm, hl⟩, ?_⟩
      rw [hFe]
      have hpolY : Function.update y₀ o s' ∈ Y ∧ D.lgv (Function.update y₀ o s') = D.lgv y₀ :=
        ⟨hyY, hyl⟩
      funext j
      by_cases hj : j = o'
      · subst hj; exact hse
      · rw [hZone _ (hbij.mapsTo hpolY.1) j hj, hZone b hb j hj]
        have h1 := hcontr _ hpolY.1 y₀ hy₀ hpolY.2
        rw [← hF₄ y₀ hy₀] at h1
        exact (congrFun h1 j).trans (congrFun hbl j).symm
  · rintro _ ⟨y₀, hy₀, rfl⟩ hnf₄ u hu u' hu' x hx hul hu'l hxl
    obtain ⟨C, ha0, hdt, hinjC, hsub, hpts⟩ := key y₀ hy₀ hnf₄
    obtain ⟨hu0, hue⟩ := hupd y₀ hy₀ hnf₄ u hu hul
    obtain ⟨hu'0, hu'e⟩ := hupd y₀ hy₀ hnf₄ u' hu' hu'l
    obtain ⟨hx0, hxe⟩ := hupd y₀ hy₀ hnf₄ x hx hxl
    obtain ⟨-, -, hFu, hdu, -, -⟩ := hpts _ hu0
    obtain ⟨-, -, hFu', hdu', -, -⟩ := hpts _ hu'0
    obtain ⟨-, -, hFx, hdx, -, -⟩ := hpts _ hx0
    rw [← hue] at hFu
    rw [← hu'e] at hFu'
    rw [← hxe] at hFx
    rw [hFu, hFu', hFx,
      show u o₄ - x o₄ = (u o₄ + (y₀ o - φ₄ y₀ o₄)) - (x o₄ + (y₀ o - φ₄ y₀ o₄)) by ring,
      show u' o₄ - x o₄ = (u' o₄ + (y₀ o - φ₄ y₀ o₄)) - (x o₄ + (y₀ o - φ₄ y₀ o₄)) by ring]
    exact hdt.lg_sub_iff hinjC ha0 hsub hdu hdu' hdx

end TKVFModel

end PseudoExp.Section2
