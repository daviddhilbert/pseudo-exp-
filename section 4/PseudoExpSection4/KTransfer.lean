module

public import PseudoExpSection4.Elementary
public import PseudoExpSection2.FlatInterpret
public import PseudoExpSection2.Relativize
public import PseudoExpSection2.KPartitionImage
public import PseudoExpSection3.TKCalc
public import PseudoExpSection3.Cor35

/-!
# Subsets of powers of `K`: `L_TK` over `S` and `L_exp` in `K`

The objects of `Def^C_K` (and of each `Λ[n]`) are read inside `𝕌`, as `S`-definable subsets of
powers of `K` (decision U1). This file relates them to the sets definable in the `T_exp`-model `K`:

* `ofK B ⊆ VF^m` for `B ⊆ K^m`, and `toK U ⊆ K^m` for `U ⊆ VF^m`.
* `edef_toK`: an `L_TK`-definable subset of `K^m` is `L_exp(K)`-definable in `K` (Remark 2.14,
  with its cited inputs).
* `tkDef_ofK_over`: a subset of `K^m` definable in `K` over `A ⊆ K` is `L_TK`-definable over
  `A`, by relativizing its defining formula to the predicate `K`; `tkDef_ofK`: over all of `K`.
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

variable {D : TKVFModel hT hexp M}

variable (D) in
/-- A subset of `K^m`, as a subset of `VF^m`. -/
@[expose] def ofK {m : ℕ} (B : Set (Fin m → D.kSubstructure)) : Set (Fin m → M) :=
  {x | ∃ y ∈ B, (fun i => (y i : M)) = x}

variable (D) in
/-- The points of `U ⊆ VF^m` with coordinates in `K`, as a subset of `K^m`. -/
@[expose] def toK {m : ℕ} (U : Set (Fin m → M)) : Set (Fin m → D.kSubstructure) :=
  {y | (fun i => (y i : M)) ∈ U}

theorem coe_injective_K {m : ℕ} :
    Function.Injective (fun (y : Fin m → D.kSubstructure) (i : Fin m) => (y i : M)) := by
  intro y y' h
  funext i
  exact Subtype.ext (congrFun h i)

@[simp] theorem toK_ofK {m : ℕ} (B : Set (Fin m → D.kSubstructure)) : D.toK (D.ofK B) = B := by
  ext y
  constructor
  · rintro ⟨y', hy', e⟩
    rwa [← coe_injective_K e]
  · intro hy; exact ⟨y, hy, rfl⟩

theorem ofK_toK {m : ℕ} {U : Set (Fin m → M)} (hU : ∀ x ∈ U, ∀ i, x i ∈ D.K) :
    D.ofK (D.toK U) = U := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx
    exact ⟨fun i => ⟨x i, hU x hx i⟩, hx, rfl⟩

theorem ofK_subset_K {m : ℕ} (B : Set (Fin m → D.kSubstructure)) :
    ∀ x ∈ D.ofK B, ∀ i, x i ∈ D.K := by
  rintro _ ⟨y, -, rfl⟩ i
  exact (y i).2

/-- The `L_exp`-structure of `K` agrees with the `L_TK`-structure of `VF`, in the form needed for
relativization. -/
theorem kExp_compat :
    letI := D.kExpLogStructure
    letI := D.toLTKStructure
    (∀ {n} (f : (Lexp L).Functions n) (x : Fin n → D.kSubstructure),
      ((funMap f x : D.kSubstructure) : M) =
        funMap ((expToTK L).onFunction f) (fun i => (x i : M))) ∧
    (∀ {n} (r : (Lexp L).Relations n) (x : Fin n → D.kSubstructure),
      RelMap r x ↔ RelMap ((expToTK L).onRelation r) (fun i => (x i : M))) := by
  letI := D.kExpLogStructure
  letI := D.toLTKStructure
  refine ⟨fun {n} f x => ?_, fun {n} r x => ?_⟩
  · rcases f with f | f
    · rfl
    · cases f <;> rfl
  · rcases r with r | r
    · rfl
    · exact r.elim

/-- **Subsets of `K^m` definable in `K` over `A ⊆ K` are `L_TK`-definable over `A`.** -/
theorem tkDef_ofK_over {m : ℕ} {A : Set D.kSubstructure} {B : Set (Fin m → D.kSubstructure)}
    (hB : letI := D.kExpLogStructure; A.Definable (Lexp L) B) :
    D.TKDef (Subtype.val '' A) (D.ofK B) := by
  let := D.kExpLogStructure
  let := D.toLTKStructure
  obtain ⟨A0, hA0A, hA0⟩ := Set.definable_iff_finitely_definable.mp hB
  obtain ⟨q, c, θ, hcA, hθ⟩ := exists_formula_of_definable_finite A0.finite_toSet hA0
  have hc : ∀ j, (c j : M) ∈ Subtype.val '' A := fun j => ⟨c j, hA0A (hcA ⟨j, rfl⟩), rfl⟩
  obtain ⟨hfun, hrel⟩ := kExp_compat (D := D)
  set θ' : (LTK L).Formula (Fin m ⊕ Fin q) := relativizeMap (expToTK L) (kSym L) θ
  have hreal : ∀ v : Fin m ⊕ Fin q → D.kSubstructure,
      θ'.Realize (fun a => (v a : M)) ↔ θ.Realize v := by
    intro v
    let : (Lexp L).Structure (D.kSubstructure : Set M) :=
      inferInstanceAs ((Lexp L).Structure D.kSubstructure)
    have := realize_relativizeMap (expToTK L) (kSym L) (S := (D.kSubstructure : Set M))
      (fun x => Iff.rfl) hfun hrel θ v (default : Fin 0 → D.kSubstructure)
    rw [Subsingleton.elim (fun i => ((default : Fin 0 → D.kSubstructure) i : M)) default] at this
    exact this
  -- `ofK B` is cut out by `K` and the relativized formula
  have hset : D.ofK B = {x | (∀ i, x i ∈ D.K) ∧
      θ'.Realize (Sum.elim x (fun j => (c j : M)))} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun i => (y i).2, ?_⟩
      have e : Sum.elim (fun i => (y i : M)) (fun j => (c j : M)) =
          fun a => ((Sum.elim y c a : D.kSubstructure) : M) := by funext a; cases a <;> rfl
      rw [e, hreal]
      exact (hθ y).mp hy
    · rintro ⟨hK, hx⟩
      refine ⟨fun i => ⟨x i, hK i⟩, ?_, rfl⟩
      have e : Sum.elim x (fun j => (c j : M)) =
          fun a => ((Sum.elim (fun i => (⟨x i, hK i⟩ : D.kSubstructure)) c a :
            D.kSubstructure) : M) := by
        funext a; cases a <;> rfl
      rw [e, hreal] at hx
      exact (hθ _).mpr hx
  rw [hset]
  have hKset : D.TKDef (Subtype.val '' A) {x : Fin m → M | ∀ i, x i ∈ D.K} := by
    have : {x : Fin m → M | ∀ i, x i ∈ D.K} = ⋂ i, {x | D.ac (x i) = x i} := by
      ext x; simp [D.toSignedValuedData.mem_K_iff_ac_eq]
    rw [this]
    let _ := D.toLTKStructure
    exact Set.definable_iInter_of_finite fun i => tkDef_eq (tkFun1_var i).ac (tkFun1_var i)
  refine hKset.inter ?_
  -- the formula with parameters `c ∈ A`
  refine (Set.definable_iff_exists_formula_sum (L := LTK L)).mpr
    ⟨θ'.relabel (Sum.elim Sum.inr (fun j => Sum.inl ⟨(c j : M), hc j⟩)), ?_⟩
  ext x
  show θ'.Realize (Sum.elim x fun j => (c j : M)) ↔ _
  simp only [Set.mem_ofPred_eq, Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext a
  rcases a with a | a <;> rfl

/-- **`L_exp(K)`-definable sets are `L_TK`-definable over `K`.** -/
theorem tkDef_ofK {m : ℕ} {B : Set (Fin m → D.kSubstructure)}
    (hB : letI := D.kExpLogStructure; (Set.univ : Set D.kSubstructure).Definable (Lexp L) B) :
    D.TKDef (D.K : Set M) (D.ofK B) := by
  let _ := D.toLTKStructure
  exact (tkDef_ofK_over hB).mono (by rintro _ ⟨k, -, rfl⟩; exact k.2)

/-- **`L_TK`-definable subsets of `K^m` are `L_exp(K)`-definable in `K`** (Remark 2.14). Assumes
the cited hypotheses of Remark 2.14. -/
theorem edef_toK (hMS : MarkerSteinhornTame.{u, u, u} T hT.terms) (hA : TheoremA hT hexp)
    (h58 : Prop58b hT hexp) (h328 : Lemma328 hT hexp) (hcell : CellCover T hT.terms)
    {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    {P : Set M} {m : ℕ} {U : Set (Fin m → M)} (hU : D.TKDef P U) :
    D.EDef (D.toK U) := by
  obtain ⟨k, p, -, φ, hφ⟩ := tkDef_exists_params hU
  have h := D.remark_2_14 hMS hA h58 h328 hcell hTc hres hval (φ.relabel Sum.swap) p
  convert h using 1
  ext X
  simp only [toK, tkSet, hφ, Set.mem_ofPred_eq, Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext a
  rcases a with a | a <;> rfl

end TKVFModel

end PseudoExp.Section2
