module

public import PseudoExpSection2.KPartition
public import PseudoExpSection2.FlatInterpret
import all Section2.ConvexLanguage

/-!
# The claim in Definition 2.19: `p̄(A)` is in bijection with `p(A)` and `L_exp`-definable

For a `K`-partition `p` of `A`, Definition 2.19 claims that `p̄(A) = av(p(A))` is in bijection
with `p(A)` through `av`, and that `p̄(A)` is `L_exp`-definable, by Remark 2.14.

* `KPartition.bijOn_bar`: `av`, applied coordinatewise, is a bijection `p(A) → p̄(A)`
  (Notation 2.16: `av` is injective on `KΔ`).
* `KPartition.edef_bar_image`: if `A` is definable, the set `p̄(A) ⊆ K^(2m)`, with the `ac`-coordinates
  first and the `vv`-coordinates last, is `L_exp(K)`-definable in `K`. It is the trace on `K` of
  a set definable in `VF`, so Remark 2.14 applies. It assumes the cited inputs of Remark 2.14.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u

/-- A set definable with parameters from the whole structure is defined by one formula with
finitely many parameters. -/
theorem exists_formula_of_definable {L' : Language} {N : Type*} [L'.Structure N] {k : ℕ}
    {s : Set (Fin k → N)} (h : (Set.univ : Set N).Definable L' s) :
    ∃ (q : ℕ) (c : Fin q → N) (θ : L'.Formula (Fin k ⊕ Fin q)),
      ∀ z, z ∈ s ↔ θ.Realize (Sum.elim z c) := by
  classical
  obtain ⟨A0, -, hA0⟩ := Set.definable_iff_finitely_definable.mp h
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hA0
  let e := Fintype.equivFin (↑A0 : Set N)
  refine ⟨Fintype.card (↑A0 : Set N), fun j => (e.symm j : N),
    φ.relabel (Sum.elim (fun x => Sum.inr (e x)) Sum.inl), fun z => ?_⟩
  have hz : z ∈ s ↔ φ.Realize (Sum.elim (↑) z) := by rw [hφ]; rfl
  rw [hz, Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext x
  rcases x with x | k
  · simp
  · rfl

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

variable {D : TKVFModel hT hexp M} {n : ℕ} {A : Set (Fin n → M)}

/-- Definition 2.19, the claim: `av`, coordinatewise, is a bijection from `p(A)` onto `p̄(A)`. -/
theorem KPartition.bijOn_bar (P : D.KPartition A) :
    Set.BijOn (fun w : Fin P.m → M => fun j => D.av (w j)) (P.p '' A) (P.bar '' A) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro _ ⟨x, -, rfl⟩ _ ⟨x', -, rfl⟩ h
    exact funext fun j => D.toSignedValuedData.bijOn_av.injOn (P.mem x j) (P.mem x' j)
      (congrFun h j)
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨P.p x, ⟨x, hx, rfl⟩, rfl⟩

/-- The set `p̄(A)` in `VF^(2m)`, with the `ac`-coordinates first and the `vv`-coordinates last. -/
@[expose] def KPartition.barImage (P : D.KPartition A) : Set (Fin (P.m + P.m) → M) :=
  {z | ∃ x ∈ A, ∀ j, z (Fin.castAdd P.m j) = D.ac (P.p x j) ∧
    z (Fin.natAdd P.m j) = D.vv (P.p x j)}

/-- If `A` is definable in `VF`, so is `p̄(A)`. -/
theorem KPartition.definable_barImage (P : D.KPartition A)
    (hA : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) A) :
    letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) P.barImage := by
  letI := D.toLTKStructure
  -- the coordinates of `w : Fin (m + m) ⊕ Fin (n + m) → M`
  let zc : Fin P.m → Fin (P.m + P.m) ⊕ Fin (n + P.m) := fun j => Sum.inl (Fin.castAdd P.m j)
  let zv : Fin P.m → Fin (P.m + P.m) ⊕ Fin (n + P.m) := fun j => Sum.inl (Fin.natAdd P.m j)
  let pw : Fin P.m → Fin (P.m + P.m) ⊕ Fin (n + P.m) := fun j => Sum.inr (Fin.natAdd n j)
  have hcoord : ∀ (s : TKFunctions 1) (a b : Fin (P.m + P.m) ⊕ Fin (n + P.m)),
      (Set.univ : Set M).Definable (LTK L) {w | w a = tkFun L s (w b)} := by
    intro s a b
    rw [Set.definable_iff_exists_formula_sum]
    refine ⟨Term.equal (Term.var (Sum.inr a)) (appT s (Term.var (Sum.inr b))), ?_⟩
    ext w
    simp only [Set.mem_ofPred_eq, Formula.realize_equal, Term.realize_var, realize_appT,
      Sum.elim_inr]
  let S : Set ((Fin (P.m + P.m) ⊕ Fin (n + P.m)) → M) :=
    ((fun w => w ∘ Sum.inr) ⁻¹'
        {z : Fin (n + P.m) → M | (fun j => z (Fin.natAdd n j)) = P.p (fun i => z (Fin.castAdd P.m i))}) ∩
      ((fun w => w ∘ (Sum.inr ∘ Fin.castAdd P.m)) ⁻¹' A) ∩
      ((⋂ j, {w | w (zc j) = tkFun L .ac (w (pw j))}) ∩
        ⋂ j, {w | w (zv j) = tkFun L .vv (w (pw j))})
  have hS : (Set.univ : Set M).Definable (LTK L) S :=
    (((P.definable.mono (Set.subset_univ _)).preimage_comp Sum.inr).inter
      (hA.preimage_comp _)).inter
      ((Set.definable_iInter_of_finite fun j => hcoord .ac _ _).inter
        (Set.definable_iInter_of_finite fun j => hcoord .vv _ _))
  have heq : P.barImage = {z | ∃ u : Fin (n + P.m) → M, Sum.elim z u ∈ S} := by
    ext z
    simp only [KPartition.barImage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, hz⟩
      refine ⟨Fin.append x (P.p x), ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
      · show (fun j => Fin.append x (P.p x) (Fin.natAdd n j)) =
          P.p (fun i => Fin.append x (P.p x) (Fin.castAdd P.m i))
        simp only [Fin.append_right, Fin.append_left]
      · show (fun i => Fin.append x (P.p x) (Fin.castAdd P.m i)) ∈ A
        simpa only [Fin.append_left] using hx
      · refine Set.mem_iInter.mpr fun j => ?_
        show z (Fin.castAdd P.m j) = tkFun L .ac (Fin.append x (P.p x) (Fin.natAdd n j))
        rw [Fin.append_right]
        exact (hz j).1
      · refine Set.mem_iInter.mpr fun j => ?_
        show z (Fin.natAdd P.m j) = tkFun L .vv (Fin.append x (P.p x) (Fin.natAdd n j))
        rw [Fin.append_right]
        exact (hz j).2
    · rintro ⟨u, ⟨hg, hx⟩, hac, hvv⟩
      have hg' : (fun j => u (Fin.natAdd n j)) = P.p (fun i => u (Fin.castAdd P.m i)) := hg
      refine ⟨fun i => u (Fin.castAdd P.m i), hx, fun j => ⟨?_, ?_⟩⟩
      · have h := Set.mem_iInter.mp hac j
        change z (Fin.castAdd P.m j) = tkFun L .ac (u (Fin.natAdd n j)) at h
        rw [h, ← hg']
        rfl
      · have h := Set.mem_iInter.mp hvv j
        change z (Fin.natAdd P.m j) = tkFun L .vv (u (Fin.natAdd n j)) at h
        rw [h, ← hg']
        rfl
  rw [heq]
  exact hS.exists_of_finite

/-- **Definition 2.19, the claim.** If `A` is definable, then `p̄(A) ⊆ K^(2m)` is
`L_exp(K)`-definable in `K`, by Remark 2.14. It assumes the cited inputs of Remark 2.14. -/
theorem KPartition.edef_bar_image (hMS : MarkerSteinhornTame.{u, u, u} T hT.terms)
    (hA' : TheoremA hT hexp) (h58 : Prop58b hT hexp) (h328 : Lemma328 hT hexp)
    (hcell : CellCover T hT.terms)
    {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    (P : D.KPartition A)
    (hA : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) A) :
    D.EDef {Y : Fin (P.m + P.m) → D.kSubstructure | (fun i => (Y i : M)) ∈ P.barImage} := by
  letI := D.toLTKStructure
  obtain ⟨q, c, θ, hθ⟩ := exists_formula_of_definable (P.definable_barImage hA)
  have h := D.remark_2_14 hMS hA' h58 h328 hcell hTc hres hval θ c
  convert h using 2
  ext Y
  exact hθ (fun i => (Y i : M))

end TKVFModel

end PseudoExp.Section2
