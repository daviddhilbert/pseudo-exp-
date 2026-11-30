module

public import PseudoExpSection4.Prop46Ring
public import PseudoExpSection4.Prop46Graded
public import PseudoExpSection4.KTransfer
public import PseudoExpSection2.DimensionExamples

/-!
# `VF_0` and `Def^C_K` (the paragraph after Definition 4.1)

* `Hyp4K.edef_over`: an `S`-definable subset of a power of `K` is definable in the `T_exp`-model
  `K` over `K(S)`. The paper (as revised) argues with canonical parameters; here the parameters of
  a defining formula, which exist by Remark 2.14, are moved into `S` by elementarity: the tuples
  that define the set form a nonempty `S`-definable set.
* `liftOne_zero_iso_iff`, `liftOne_zero_inDim`, `Hyp4.exists_liftOne_zero`: `𝕃_0` is fully
  faithful from `Def^C_K` to `VF_*`, lands in `VF_0`, and every object of `VF_0` is isomorphic to
  some `𝕃_0(X)`. So `𝕃_0` is an equivalence of `Def^C_K` with `VF_0`.
* `Hyp4.vf0Equiv`: on classes, `gsk Def^C_K ≃+*` the sub-semiring of `gsk VF_*` formed by the
  classes of `VF_0` (`Hyp4.mem_vf0RingHom_rangeS`), `[X] ↦ [𝕃_0(X)]` (`Hyp4.vf0Equiv_mk`); the
  semiring structure of `gsk VF_*` is `Hyp4.gvfSemiring` (disjoint union and product).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 PseudoExp.Section4
  Polynomial

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

variable {D : TKVFModel hT hexp M} {S : Set M}

/-! ### `K(S)`-definability -/

/-- **`S`-definable subsets of `K^m` are definable in `K` over `K(S)`** (paragraph after
Definition 4.1). Assumes the cited hypotheses of Remark 2.14 (through `edef_toK`) and of
Theorem 2.13 (through the elementarity of `S`). -/
theorem Hyp4K.edef_over (H : D.Hyp4K S) (U : D.KObj S) :
    letI := D.kExpLogStructure
    {k : D.kSubstructure | (k : M) ∈ S}.Definable (Lexp L) (D.toK U.carrier) := by
  classical
  let := D.kExpLogStructure
  let := D.toLTKStructure
  have hE := edef_toK H.ms H.thmA H.p58 H.l328 H.cell H.tconvex H.res H.val U.tkDef
  obtain ⟨q, c, θ, hθ⟩ := exists_formula_of_definable hE
  obtain ⟨hfun, hrel⟩ := kExp_compat (D := D)
  set θ' : (LTK L).Formula (Fin U.m ⊕ Fin q) := relativizeMap (expToTK L) (kSym L) θ
  have hreal : ∀ v : Fin U.m ⊕ Fin q → D.kSubstructure,
      θ'.Realize (fun a => (v a : M)) ↔ θ.Realize v := by
    intro v
    let : (Lexp L).Structure (D.kSubstructure : Set M) :=
      inferInstanceAs ((Lexp L).Structure D.kSubstructure)
    have := realize_relativizeMap (expToTK L) (kSym L) (S := (D.kSubstructure : Set M))
      (fun x => Iff.rfl) hfun hrel θ v (default : Fin 0 → D.kSubstructure)
    rw [Subsingleton.elim (fun i => ((default : Fin 0 → D.kSubstructure) i : M)) default] at this
    exact this
  -- the parameter tuples (in `K`) for which `θ` defines `toK U`
  let Q : Set (Fin q → M) := {d | (∀ j, d j ∈ D.K) ∧ ∀ x : Fin U.m → M,
    ((∀ i, x i ∈ D.K) → (θ'.Realize (Sum.elim x d) ↔ x ∈ U.carrier))}
  have hKmem : ∀ {β : Type} [Finite β] (g : β → Fin U.m ⊕ Fin q → Fin U.m ⊕ Fin q), True :=
    fun _ => trivial
  have hKdef : ∀ {α : Type} [Finite α] (a : α), D.TKDef S {v : α → M | v a ∈ D.K} := by
    intro α _ a
    have : {v : α → M | v a ∈ D.K} = {v | D.ac (v a) = v a} := by
      ext v; simp [D.toSignedValuedData.mem_K_iff_ac_eq]
    rw [this]
    exact tkDef_eq (tkFun1_var a).ac (tkFun1_var a)
  have hθdef : D.TKDef S {v : Fin q ⊕ Fin U.m → M |
      θ'.Realize (Sum.elim (v ∘ Sum.inr) (v ∘ Sum.inl))} := by
    refine (Set.definable_iff_exists_formula_sum (L := LTK L)).mpr
      ⟨θ'.relabel (fun a => Sum.inr (Sum.swap a)), ?_⟩
    ext v
    simp only [Set.mem_ofPred_eq, Formula.realize_relabel]
    apply iff_of_eq
    congr 1
    funext a
    rcases a with a | a <;> rfl
  have hQ : D.TKDef S Q := by
    have h1 : D.TKDef S {d : Fin q → M | ∀ j, d j ∈ D.K} := by
      have : {d : Fin q → M | ∀ j, d j ∈ D.K} = ⋂ j, {d | d j ∈ D.K} := by ext; simp
      rw [this]; exact Set.definable_iInter_of_finite fun j => hKdef j
    have h2 : D.TKDef S {d : Fin q → M | ∀ x : Fin U.m → M,
        ((∀ i, x i ∈ D.K) → (θ'.Realize (Sum.elim x d) ↔ x ∈ U.carrier))} := by
      refine tkDef_forall (R := fun (d : Fin q → M) (x : Fin U.m → M) =>
        ((∀ i, x i ∈ D.K) → (θ'.Realize (Sum.elim x d) ↔ x ∈ U.carrier))) ?_
      have hKx : D.TKDef S {v : Fin q ⊕ Fin U.m → M | ∀ i, (v ∘ Sum.inr) i ∈ D.K} := by
        have : {v : Fin q ⊕ Fin U.m → M | ∀ i, (v ∘ Sum.inr) i ∈ D.K} =
            ⋂ i, {v | v (Sum.inr i) ∈ D.K} := by ext; simp
        rw [this]; exact Set.definable_iInter_of_finite fun i => hKdef (Sum.inr i)
      have hU : D.TKDef S {v : Fin q ⊕ Fin U.m → M | v ∘ Sum.inr ∈ U.carrier} :=
        tkDef_comp Sum.inr U.tkDef
      have e : {v : Fin q ⊕ Fin U.m → M | (∀ i, (v ∘ Sum.inr) i ∈ D.K) →
          (θ'.Realize (Sum.elim (v ∘ Sum.inr) (v ∘ Sum.inl)) ↔ v ∘ Sum.inr ∈ U.carrier)} =
          {v | ∀ i, (v ∘ Sum.inr) i ∈ D.K}ᶜ ∪
            (({v | θ'.Realize (Sum.elim (v ∘ Sum.inr) (v ∘ Sum.inl))} ∩
                {v | v ∘ Sum.inr ∈ U.carrier}) ∪
              ({v | θ'.Realize (Sum.elim (v ∘ Sum.inr) (v ∘ Sum.inl))}ᶜ ∩
                {v | v ∘ Sum.inr ∈ U.carrier}ᶜ)) := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff]
        tauto
      rw [e]
      exact hKx.compl.union ((hθdef.inter hU).union (hθdef.compl.inter hU.compl))
    exact h1.inter h2
  -- the parameters `c` of the defining formula lie in `Q`
  have hreal' : ∀ (y : Fin U.m → D.kSubstructure) (d : Fin q → D.kSubstructure),
      θ'.Realize (Sum.elim (fun i => (y i : M)) (fun j => (d j : M))) ↔
        θ.Realize (Sum.elim y d) := by
    intro y d
    have e : Sum.elim (fun i => (y i : M)) (fun j => (d j : M)) =
        fun a => ((Sum.elim y d a : D.kSubstructure) : M) := by funext a; cases a <;> rfl
    rw [e, hreal]
  have hcQ : (fun j => (c j : M)) ∈ Q := by
    refine ⟨fun j => (c j).2, fun x hx => ?_⟩
    have := hreal' (fun i => ⟨x i, hx i⟩) c
    simp only at this
    rw [this, ← hθ]
    rfl
  obtain ⟨d, ⟨hdK, hdQ⟩, hdS⟩ :=
    exists_mem_of_tkDef H.tconvex H.res H.val H.closed H.zero_mem hQ ⟨_, hcQ⟩
  -- `θ` with the parameters `d ∈ K(S)` defines `toK U`
  let d' : Fin q → D.kSubstructure := fun j => ⟨d j, hdK j⟩
  refine (Set.definable_iff_exists_formula_sum (L := Lexp L)).mpr
    ⟨θ.relabel (Sum.elim Sum.inr (fun j => Sum.inl ⟨d' j, hdS j⟩)), ?_⟩
  ext y
  simp only [Set.mem_ofPred_eq, Formula.realize_relabel]
  have hy : y ∈ D.toK U.carrier ↔ θ.Realize (Sum.elim y d') := by
    rw [← hreal' y d']
    exact (hdQ (fun i => (y i : M)) (fun i => (y i).2)).symm
  rw [hy]
  apply iff_of_eq
  congr 1
  funext a
  rcases a with a | a <;> rfl

/-- The parameters `K(S)`, read in `VF`, lie in `S`. -/
theorem val_image_kS_subset : Subtype.val '' {k : D.kSubstructure | (k : M) ∈ S} ⊆ S := by
  rintro _ ⟨k, hk, rfl⟩
  exact hk

/-- The trace on `K` of any `S`-definable subset of `VF^m` is definable in `K` over `K(S)`. -/
theorem Hyp4K.edef_over_set (H : D.Hyp4K S) {m : ℕ} {W : Set (Fin m → M)} (hW : D.TKDef S W) :
    letI := D.kExpLogStructure
    {k : D.kSubstructure | (k : M) ∈ S}.Definable (Lexp L) (D.toK W) := by
  let := D.kExpLogStructure
  have hW' : D.TKDef S (W ∩ {x : Fin m → M | ∀ i, x i ∈ D.K}) := by
    let _ := D.toLTKStructure
    exact hW.inter tkDef_coords_K
  have h := H.edef_over ⟨m, W ∩ {x | ∀ i, x i ∈ D.K}, hW', fun x hx => hx.2⟩
  have e : D.toK (W ∩ {x : Fin m → M | ∀ i, x i ∈ D.K}) = D.toK W := by
    ext y
    exact ⟨fun hy => hy.1, fun hy => ⟨hy, fun i => (y i).2⟩⟩
  rw [← e]
  exact h

/-- **The converse** (paragraph after Definition 4.1): a subset of `K^m` definable in the
`T_exp`-model `K` over `K(S)` is `S`-definable in `𝕌`. -/
theorem tkDef_ofK_kS {m : ℕ} {B : Set (Fin m → D.kSubstructure)}
    (hB : letI := D.kExpLogStructure;
      {k : D.kSubstructure | (k : M) ∈ S}.Definable (Lexp L) B) :
    D.TKDef S (D.ofK B) := by
  let _ := D.toLTKStructure
  exact (tkDef_ofK_over hB).mono val_image_kS_subset

/-- **`Def^C_K` is the core of the category of `K(S)`-definable sets of the field `K`: objects**
(paragraph after Definition 4.1). A subset of `K^m` is `S`-definable in `𝕌` if and only if it is
definable in the `T_exp`-model `K` over `K(S)`. -/
theorem Hyp4K.tkDef_iff_edef_over (H : D.Hyp4K S) {m : ℕ} {U : Set (Fin m → M)}
    (hU : ∀ x ∈ U, ∀ i, x i ∈ D.K) :
    D.TKDef S U ↔
      (letI := D.kExpLogStructure;
        {k : D.kSubstructure | (k : M) ∈ S}.Definable (Lexp L) (D.toK U)) := by
  refine ⟨fun h => H.edef_over_set h, fun h => ?_⟩
  rw [← ofK_toK hU]
  exact tkDef_ofK_kS h

/-- **`Def^C_K` is the core of the category of `K(S)`-definable sets of the field `K`:
morphisms** (paragraph after Definition 4.1). Objects `U`, `V` of `Def^C_K` are isomorphic (there
is an `S`-definable bijection in `𝕌`) if and only if there is a bijection between their traces on
`K` whose graph is definable in `K` over `K(S)`. -/
theorem Hyp4K.iso_iff_edef_over (H : D.Hyp4K S) (U V : D.KObj S) :
    U.Iso V ↔ ∃ g : (Fin U.m → D.kSubstructure) → (Fin V.m → D.kSubstructure),
      (letI := D.kExpLogStructure;
        {k : D.kSubstructure | (k : M) ∈ S}.Definable (Lexp L) (D.graphOf g)) ∧
      Set.BijOn g (D.toK U.carrier) (D.toK V.carrier) := by
  classical
  constructor
  · -- an `S`-definable bijection, read in `K`
    rintro ⟨f, hf, hbij⟩
    have hKf : ∀ y ∈ D.toK U.carrier, ∀ j, f (fun i => (y i : M)) j ∈ D.K :=
      fun y hy j => V.subK _ (hbij.mapsTo hy) j
    obtain ⟨W, hW, hWe⟩ := H.exists_tkDef_graph_kRead hf
    refine ⟨kRead (D := D) f, ?_, ⟨fun y hy => ?_, fun y hy y' hy' e => ?_, fun z hz => ?_⟩⟩
    · rw [hWe]
      exact H.edef_over_set hW
    · show (fun j => (kRead (D := D) f y j : M)) ∈ V.carrier
      rw [coe_kRead f y (hKf y hy)]
      exact hbij.mapsTo hy
    · have e' := congrArg (fun w : Fin V.m → D.kSubstructure => fun j => (w j : M)) e
      rw [coe_kRead f y (hKf y hy), coe_kRead f y' (hKf y' hy')] at e'
      exact coe_injective_K (hbij.injOn hy hy' e')
    · obtain ⟨x, hx, hxz⟩ := hbij.surjOn hz
      refine ⟨fun i => ⟨x i, U.subK x hx i⟩, hx, coe_injective_K ?_⟩
      show (fun j => (kRead (D := D) f _ j : M)) = _
      rw [coe_kRead f _ (hKf _ hx)]
      exact hxz
  · -- a bijection definable in `K` over `K(S)`, extended by `0` off `K`
    rintro ⟨g, hg, hbij⟩
    let g' : (Fin U.m → M) → (Fin V.m → M) := fun x =>
      if h : ∀ i, x i ∈ D.K then fun j => (g (fun i => ⟨x i, h i⟩) j : M) else 0
    have hg' : ∀ x (h : ∀ i, x i ∈ D.K), g' x = fun j => (g (fun i => ⟨x i, h i⟩) j : M) :=
      fun x h => by simp [g', h]
    refine ⟨g', ?_, ⟨fun x hx => ?_, fun x hx x' hx' e => ?_, fun y hy => ?_⟩⟩
    · have hG : D.TKDef S (D.ofK (D.graphOf g)) := tkDef_ofK_kS hg
      let e : Fin (U.m + V.m) → Fin U.m ⊕ Fin V.m := finSumFinEquiv.symm
      have h1 : D.TKDef S {v : Fin U.m ⊕ Fin V.m → M | v ∘ e ∈ D.ofK (D.graphOf g)} :=
        tkDef_comp e hG
      have hKX : D.TKDef S {v : Fin U.m ⊕ Fin V.m → M | ∀ i, v (Sum.inl i) ∈ D.K} := by
        have : {v : Fin U.m ⊕ Fin V.m → M | ∀ i, v (Sum.inl i) ∈ D.K} =
            ⋂ i, {v | D.ac (v (Sum.inl i)) = v (Sum.inl i)} := by
          ext v; simp [D.toSignedValuedData.mem_K_iff_ac_eq]
        rw [this]
        let _ := D.toLTKStructure
        exact Set.definable_iInter_of_finite fun i =>
          tkDef_eq (tkFun1_var (Sum.inl i)).ac (tkFun1_var (Sum.inl i))
      have hZ : D.TKDef S {v : Fin U.m ⊕ Fin V.m → M | ∀ j, v (Sum.inr j) = 0} := by
        have : {v : Fin U.m ⊕ Fin V.m → M | ∀ j, v (Sum.inr j) = 0} =
            ⋂ j, {v | v (Sum.inr j) = 0} := by
          ext v; simp
        rw [this]
        let _ := D.toLTKStructure
        exact Set.definable_iInter_of_finite fun j =>
          tkDef_eq (tkFun1_var (Sum.inr j)) (tkFun1_const H.zero_mem)
      have hset : {v : Fin U.m ⊕ Fin V.m → M | v ∘ Sum.inr = g' (v ∘ Sum.inl)} =
          ({v | ∀ i, v (Sum.inl i) ∈ D.K} ∩ {v | v ∘ e ∈ D.ofK (D.graphOf g)}) ∪
            ({v | ∀ i, v (Sum.inl i) ∈ D.K}ᶜ ∩ {v | ∀ j, v (Sum.inr j) = 0}) := by
        ext v
        change v ∘ Sum.inr = g' (v ∘ Sum.inl) ↔
          ((∀ i, v (Sum.inl i) ∈ D.K) ∧ v ∘ e ∈ D.ofK (D.graphOf g)) ∨
            (¬ (∀ i, v (Sum.inl i) ∈ D.K) ∧ ∀ j, v (Sum.inr j) = 0)
        by_cases h : ∀ i, v (Sum.inl i) ∈ D.K
        · rw [hg' (v ∘ Sum.inl) h]
          constructor
          · intro hv
            refine Or.inl ⟨h, Fin.append (fun i => ⟨v (Sum.inl i), h i⟩)
              (g fun i => ⟨v (Sum.inl i), h i⟩), ?_, ?_⟩
            · simp [graphOf]
            · funext k
              refine Fin.addCases (fun i => ?_) (fun j => ?_) k
              · simp [e]
              · have := congrFun hv j
                simp only [Function.comp_apply] at this
                simp [e, this]
          · rintro (⟨-, z, hz, hzv⟩ | ⟨hn, -⟩)
            · have hz1 : (fun i => z (Fin.castAdd V.m i)) = fun i => ⟨v (Sum.inl i), h i⟩ := by
                funext i
                apply Subtype.ext
                have := congrFun hzv (Fin.castAdd V.m i)
                simpa [e] using this
              have hz2 : g (fun i => z (Fin.castAdd V.m i)) = fun j => z (Fin.natAdd U.m j) := hz
              rw [hz1] at hz2
              funext j
              have := congrFun hzv (Fin.natAdd U.m j)
              simp only [e, Function.comp_apply, finSumFinEquiv_symm_apply_natAdd] at this
              simp only [Function.comp_apply, hz2]
              exact this.symm
            · exact absurd h hn
        · have hv : g' (v ∘ Sum.inl) = 0 := by simp [g', h]
          rw [hv]
          constructor
          · intro hv0
            exact Or.inr ⟨h, fun j => congrFun hv0 j⟩
          · rintro (⟨h', -⟩ | ⟨-, hz⟩)
            · exact absurd h' h
            · exact funext hz
      show D.TKDef S {v : Fin U.m ⊕ Fin V.m → M | v ∘ Sum.inr = g' (v ∘ Sum.inl)}
      rw [hset]
      let _ := D.toLTKStructure
      exact (hKX.inter h1).union (hKX.compl.inter hZ)
    · rw [hg' x (U.subK x hx)]
      exact hbij.mapsTo (show _ ∈ D.toK U.carrier from hx)
    · rw [hg' x (U.subK x hx), hg' x' (U.subK x' hx')] at e
      have := hbij.injOn (show _ ∈ D.toK U.carrier from hx)
        (show _ ∈ D.toK U.carrier from hx') (coe_injective_K e)
      funext i
      exact congrArg (fun w => (w i : M)) this
    · obtain ⟨y', hy', e⟩ := hbij.surjOn (show (fun j => (⟨y j, V.subK y hy j⟩ :
        D.kSubstructure)) ∈ D.toK V.carrier from hy)
      refine ⟨fun i => (y' i : M), hy', ?_⟩
      rw [hg' _ (fun i => (y' i).2)]
      funext j
      exact congrArg (fun w => (w j : M)) e

/-! ### `𝕃_0` -/

/-- A point of `𝕃_0(X)` read as a point of `K^m`. -/
def unpad0 {m : ℕ} (z : Fin (0 + m) → M) : Fin m → M := fun j => z (Fin.natAdd 0 j)

/-- A point of `K^m` as a point of `𝕃_0(X)`. -/
def pad0 {m : ℕ} (x : Fin m → M) : Fin (0 + m) → M := fun i => x (Fin.cast (Nat.zero_add m) i)

theorem unpad0_pad0 {m : ℕ} (x : Fin m → M) : unpad0 (pad0 x) = x :=
  funext fun j => congrArg x (Fin.ext (by simp))

theorem pad0_unpad0 {m : ℕ} (z : Fin (0 + m) → M) : pad0 (unpad0 z) = z :=
  funext fun i => congrArg z (Fin.ext (by simp))

theorem mem_liftOne_zero (hS : TKClosed D S) {X : D.KObj S} {z : Fin (0 + X.m) → M} :
    z ∈ (liftOne hS 0 X).carrier ↔ unpad0 z ∈ X.carrier :=
  ⟨fun h => h.2, fun h => ⟨fun k => k.elim0, h⟩⟩

theorem tkFunV_unpad0 {m : ℕ} : D.TKFunV S (unpad0 (M := M) (m := m)) :=
  tkFunV_comp_map (Fin.natAdd 0)

theorem tkFunV_pad0 {m : ℕ} : D.TKFunV S (pad0 (M := M) (m := m)) :=
  tkFunV_comp_map (Fin.cast (Nat.zero_add m))

/-- `𝕃_0` is fully faithful: `X ≅ Y` in `Def^C_K` iff `𝕃_0(X) ≅ 𝕃_0(Y)` in `VF_*`. -/
theorem liftOne_zero_iso_iff (hS : TKClosed D S) (X Y : D.KObj S) :
    X.Iso Y ↔ (liftOne hS 0 X).Iso (liftOne hS 0 Y) := by
  refine ⟨liftOne_congr hS 0, fun ⟨f, hf, hbij⟩ => ?_⟩
  refine ⟨fun x => unpad0 (f (pad0 x)), (tkFunV_pad0.comp hf).comp tkFunV_unpad0, ?_, ?_, ?_⟩
  · intro x hx
    have h1 : pad0 x ∈ (liftOne hS 0 X).carrier := by
      rw [mem_liftOne_zero, unpad0_pad0]; exact hx
    exact (mem_liftOne_zero hS).mp (hbij.mapsTo h1)
  · intro x hx x' hx' e
    have h1 : pad0 x ∈ (liftOne hS 0 X).carrier := by
      rw [mem_liftOne_zero, unpad0_pad0]; exact hx
    have h2 : pad0 x' ∈ (liftOne hS 0 X).carrier := by
      rw [mem_liftOne_zero, unpad0_pad0]; exact hx'
    have e' : f (pad0 x) = f (pad0 x') := by
      rw [← pad0_unpad0 (f (pad0 x)), ← pad0_unpad0 (f (pad0 x'))]
      exact congrArg pad0 e
    have := hbij.injOn h1 h2 e'
    rw [← unpad0_pad0 x, ← unpad0_pad0 x', this]
  · intro y hy
    have h1 : pad0 y ∈ (liftOne hS 0 Y).carrier := by
      rw [mem_liftOne_zero, unpad0_pad0]; exact hy
    obtain ⟨z, hz, hfz⟩ := hbij.surjOn h1
    refine ⟨unpad0 (m := X.m) z, (mem_liftOne_zero hS).mp hz, ?_⟩
    have e : pad0 (unpad0 (m := X.m) z) = z := pad0_unpad0 (m := X.m) z
    exact (congrArg (fun w => unpad0 (f w)) e).trans (by rw [hfz, unpad0_pad0])

/-- `𝕃_0(X)` is an object of `VF_0`. -/
theorem liftOne_zero_inDim (hd : D.DimHyp) (hS : TKClosed D S) (X : D.KObj S) :
    (liftOne hS 0 X).InDim 0 := by
  rcases (liftOne hS 0 X).carrier.eq_empty_or_nonempty with he | hne
  · show D.dimDef _ ≤ _
    rw [dimDef_eq_bot_of_eq_empty he]
    exact bot_le
  · show D.dimDef _ ≤ _
    have hKΔ : ∀ z ∈ (liftOne hS 0 X).carrier, ∀ i, z i ∈ D.KΔ := by
      intro z hz i
      have hK : unpad0 (m := X.m) z ∈ X.carrier := (mem_liftOne_zero hS).mp hz
      have : z i = unpad0 (m := X.m) z (Fin.cast (Nat.zero_add X.m) i) :=
        (congrFun (pad0_unpad0 (m := X.m) z) i).symm
      rw [this]
      exact D.toSignedValuedData.K_subset_KΔ (X.subK _ hK _)
    rw [dimDef_eq_zero_of_KΔ hd ((liftOne hS 0 X).tkDef.mono (Set.subset_univ _)) hne hKΔ]
    exact le_of_eq rfl

/-- The class of `𝕃U` for `U ∈ Λ[≤ 0]` is that of `𝕃_0(U_0)`. -/
theorem mk_liftG_zero (hS : TKClosed D S) (U : D.GObj S 0) :
    (⟦liftG hS U⟧ : GVF hS) = ⟦liftOne hS 0 (U.part 0)⟧ := by
  rw [liftG, GVF.mk_sigma, Fin.sum_univ_one]
  rfl

/-- Every object of `VF_0` is isomorphic to some `𝕃_0(X)`. -/
theorem Hyp4.exists_liftOne_zero (H : D.Hyp4 S) (hd : D.DimHyp) (A : D.VFObj S)
    (hA : A.InDim 0) : ∃ X : D.KObj S, A.Iso (liftOne H.closed 0 X) := by
  obtain ⟨U, hU⟩ := H.prop_4_6_graded hd A hA
  refine ⟨U.part 0, hU.trans (Quotient.exact (mk_liftG_zero H.closed U))⟩

/-- **The paragraph after Definition 4.1**: `𝕃_0` is an equivalence of `Def^C_K` with `VF_0`:
it lands in `VF_0`, it is fully faithful, and it is essentially surjective onto `VF_0`. -/
theorem Hyp4.vf0_equiv_kObj (H : D.Hyp4 S) (hd : D.DimHyp) :
    (∀ X : D.KObj S, (liftOne H.closed 0 X).InDim 0) ∧
    (∀ X Y : D.KObj S, X.Iso Y ↔ (liftOne H.closed 0 X).Iso (liftOne H.closed 0 Y)) ∧
    (∀ A : D.VFObj S, A.InDim 0 → ∃ X : D.KObj S, A.Iso (liftOne H.closed 0 X)) :=
  ⟨liftOne_zero_inDim hd H.closed, liftOne_zero_iso_iff H.closed, H.exists_liftOne_zero hd⟩

/-! ### On classes -/

/-- `𝒪 → gsk VF_*`, `[X] ↦ [𝕃_0(X)]`. -/
noncomputable def Hyp4K.vf0Hom (H : D.Hyp4K S) : DimEuler →+ GVF H.closed :=
  H.lbar.comp (Polynomial.C : DimEuler →+* DimEuler[X]).toAddMonoidHom

theorem Hyp4K.vf0Hom_kcls (H : D.Hyp4K S) (X : D.KObj S) :
    H.vf0Hom (H.kcls X) = ⟦liftOne H.closed 0 X⟧ := by
  have e : (Polynomial.C (H.kcls X) : DimEuler[X]) = C (H.kcls X) * Polynomial.X ^ 0 := by
    rw [pow_zero, mul_one]
  show H.lbar (C (H.kcls X)) = _
  rw [e, H.lbar_monomial, H.lone_eq]

theorem Hyp4K.vf0Hom_injective (H : D.Hyp4K S) : Function.Injective H.vf0Hom := by
  intro c c' h
  rw [← H.kcls_kobjOf c, ← H.kcls_kobjOf c', H.vf0Hom_kcls, H.vf0Hom_kcls] at h
  rw [← H.kcls_kobjOf c, ← H.kcls_kobjOf c']
  exact (H.iso_iff _ _).mp ((liftOne_zero_iso_iff H.closed _ _).mpr (Quotient.exact h))

/-- The image of `𝒪` in `gsk VF_*` is the set of classes of `VF_0`. -/
theorem Hyp4.mem_vf0Hom_mrange (H : D.Hyp4 S) (hd : D.DimHyp) (x : GVF H.closed) :
    x ∈ AddMonoidHom.mrange H.toHyp4K.vf0Hom ↔ ∃ A : D.VFObj S, A.InDim 0 ∧ ⟦A⟧ = x := by
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨liftOne H.closed 0 (H.toHyp4K.kobjOf c), liftOne_zero_inDim hd H.closed _, ?_⟩
    rw [← H.toHyp4K.vf0Hom_kcls, H.toHyp4K.kcls_kobjOf]
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨X, hX⟩ := H.exists_liftOne_zero hd A hA
    exact ⟨H.toHyp4K.kcls X, by rw [H.toHyp4K.vf0Hom_kcls]; exact (Quotient.sound hX).symm⟩

/-- `𝒪 → gsk VF_*`, `[X] ↦ [𝕃_0(X)]`, as a semiring homomorphism. -/
noncomputable def Hyp4.vf0RingHom (H : D.Hyp4 S) :
    letI := H.gvfSemiring
    DimEuler →+* GVF H.closed :=
  letI := H.gvfSemiring
  H.lbarRingHom.comp Polynomial.C

theorem Hyp4.vf0RingHom_apply (H : D.Hyp4 S) (c : DimEuler) :
    (letI := H.gvfSemiring; H.vf0RingHom c) = H.toHyp4K.vf0Hom c := rfl

/-- The image of `𝒪` in `gsk VF_*`, a sub-semiring, is the set of classes of `VF_0`. -/
theorem Hyp4.mem_vf0RingHom_rangeS (H : D.Hyp4 S) (hd : D.DimHyp) (x : GVF H.closed) :
    (letI := H.gvfSemiring; x ∈ H.vf0RingHom.rangeS) ↔ ∃ A : D.VFObj S, A.InDim 0 ∧ ⟦A⟧ = x := by
  let := H.gvfSemiring
  rw [RingHom.mem_rangeS, ← H.mem_vf0Hom_mrange hd x, AddMonoidHom.mem_mrange]
  rfl

/-- **The paragraph after Definition 4.1, on classes**: `gsk Def^C_K ≅` the sub-semiring of
`gsk VF_*` formed by the classes of `VF_0` (`Hyp4.mem_vf0RingHom_rangeS`), as semirings,
`[X] ↦ [𝕃_0(X)]` (`Hyp4.vf0Equiv_mk`). -/
noncomputable def Hyp4.vf0Equiv (H : D.Hyp4 S) :
    letI := H.gvfSemiring
    GK H.toHyp4K ≃+* H.vf0RingHom.rangeS :=
  letI := H.gvfSemiring
  (GK.equiv H.toHyp4K).trans
    (RingEquiv.ofBijective H.vf0RingHom.rangeSRestrict
      ⟨fun _ _ h => H.toHyp4K.vf0Hom_injective (congrArg Subtype.val h),
        H.vf0RingHom.rangeSRestrict_surjective⟩)

theorem Hyp4.vf0Equiv_mk (H : D.Hyp4 S) (X : D.KObj S) :
    (letI := H.gvfSemiring; (H.vf0Equiv ⟦X⟧ : GVF H.closed)) = ⟦liftOne H.closed 0 X⟧ :=
  H.toHyp4K.vf0Hom_kcls X

end TKVFModel

end PseudoExp.Section2
