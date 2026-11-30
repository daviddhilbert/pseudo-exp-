module

public import PseudoExpSection2.Lemma218
public import Section2.Dimension

/-!
# Definition 2.19, Lemma 2.20 and Remark 2.21 (a): `K`-partitions and dimension

* **Definition 2.19** (`KPartition`, `KPartition.bar`, `KPartition.dim`): a `K`-partition of
  `A ⊆ VF^n` is the data of Lemma 2.18 for `A`: a map `p : VF^n → KΔ^m`, definable over parameters
  `c`, with fibers inside or outside `A`, and the `L_TΓ`-formula `φ` defining the fibers.
  `p̄ = av ∘ p`, and `dim(p̄)` is the
  maximum of `dim_VF(p̄⁻¹(b))` over `b ∈ p̄(A)`. `dim_VF` of a subset of `VF^n` is generalized
  Euler's `projectionDimension` [Yin I, Definition 2.25].
* **Lemma 2.20** (`lemma_2_20`): two `K`-partitions of `A` have the same dimension. The proof is the
  paper's: with `r̄ = (p̄, q̄)`, `dim(p̄) = dim(r̄) = dim(q̄)`. It uses the claim that parameters from
  `K ∪ Δ` cannot lower the `VF`-dimension of an `L_TΓ`-definable set (`GenericPointKΔ`). The paper
  proves that claim at the end of the proof of Lemma 2.20, in a saturated model, from the statement
  (*) and the rank characterization of `dim_VF`; both were checked by hand only. Here the claim is
  a hypothesis of the theorem. The module `GenericPoint` derives it in `ω`-saturated models from
  `HasNewPointExtension` (proved in `NewPointExtension`) and the cited `VFDimRankBound`.
* **Remark 2.21 (a)** (`dimDef`, `remark_2_21_a`): the dimension of a definable set is the
  dimension of any of its `K`-partitions; `K`-partitions exist by Lemma 2.18
  (`nonempty_kPartition`).
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

theorem projectionDimension_le_arity {X : Type*} [TopologicalSpace X] {n : ℕ}
    (S : Set (Fin n → X)) : projectionDimension S ≤ n := by
  classical
  unfold projectionDimension
  refine Finset.sup_le fun k hk => ?_
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)

/-- The maximum of the projection dimensions of the sets `S x`, `x ∈ A` (`⊥` if `A` is empty). -/
@[expose] noncomputable def maxDim {X : Type*} [TopologicalSpace X] {n : ℕ} (A : Set (Fin n → X))
    (S : (Fin n → X) → Set (Fin n → X)) : WithBot ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter (fun k => ∃ x ∈ A, projectionDimension (S x) = k)).max

theorem maxDim_le_maxDim {X : Type*} [TopologicalSpace X] {n : ℕ} {A : Set (Fin n → X)}
    {S S' : (Fin n → X) → Set (Fin n → X)}
    (h : ∀ x ∈ A, ∃ x' ∈ A, projectionDimension (S x) ≤ projectionDimension (S' x')) :
    maxDim A S ≤ maxDim A S' := by
  classical
  unfold maxDim
  refine Finset.max_le fun k hk => ?_
  obtain ⟨-, x, hx, rfl⟩ := Finset.mem_filter.mp hk
  obtain ⟨x', hx', hle⟩ := h x hx
  refine le_trans (WithBot.coe_le_coe.mpr hle) (Finset.le_max (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (projectionDimension_le_arity _)), x', hx', rfl⟩))

namespace TKVFModel

variable (D : TKVFModel hT hexp M)

/-- **Definition 2.19**: a `K`-partition of `A ⊆ VF^n`: a map `p : VF^n → KΔ^m`, definable over
parameters `c`, whose fibers lie inside or outside `A`, with an `L_TΓ`-formula `φ(X, Y, c)`
defining the fibers. -/
structure KPartition {n : ℕ} (A : Set (Fin n → M)) where
  m : ℕ
  p : (Fin n → M) → Fin m → M
  q : ℕ
  c : Fin q → M
  φ : FForm L (n + m + q) 0
  isTΓ : φ.IsTΓ
  mem : ∀ x j, p x j ∈ D.KΔ
  definable : letI := D.toLTKStructure; (Set.range c).Definable (LTK L)
    {z : Fin (n + m) → M | (fun j => z (Fin.natAdd n j)) = p (fun i => z (Fin.castAdd m i))}
  uniform : ∀ x x', p x' = p x → (x' ∈ A ↔ x ∈ A)
  fib : ∀ x x', (letI := D.toLTKStructure;
    φ.Realize (Fin.append (Fin.append x' (p x)) c) Fin.elim0) ↔ p x' = p x

variable {D} {n : ℕ} {A : Set (Fin n → M)}

/-- `p̄ = av ∘ p : A → K^(2m)`. -/
@[expose] def KPartition.bar (P : D.KPartition A) (x : Fin n → M) : Fin P.m → M × M :=
  fun j => D.av (P.p x j)

/-- The fiber `p̄⁻¹(p̄(x))` inside `A`. -/
@[expose] def KPartition.fiber (P : D.KPartition A) (x : Fin n → M) : Set (Fin n → M) :=
  {x' | x' ∈ A ∧ P.bar x' = P.bar x}

/-- Definition 2.19: `dim(p̄)`, the maximum of `dim_VF(p̄⁻¹(b))` over `b ∈ p̄(A)`. -/
@[expose] noncomputable def KPartition.dim (P : D.KPartition A) : WithBot ℕ := maxDim A P.fiber

theorem KPartition.bar_eq_iff (P : D.KPartition A) (x x' : Fin n → M) :
    P.bar x' = P.bar x ↔ P.p x' = P.p x := by
  refine ⟨fun h => funext fun j => D.toSignedValuedData.bijOn_av.injOn (P.mem x' j) (P.mem x j)
    (congrFun h j), fun h => funext fun j => by simp only [KPartition.bar, h]⟩

theorem KPartition.fiber_eq (P : D.KPartition A) {x : Fin n → M} (hx : x ∈ A) :
    P.fiber x = {x' | P.p x' = P.p x} := by
  ext x'
  simp only [KPartition.fiber, Set.mem_ofPred_eq, P.bar_eq_iff]
  exact ⟨fun h => h.2, fun h => ⟨(P.uniform x x' h).mpr hx, h⟩⟩

/-- The claim about `K ∪ Δ` in the proof of Lemma 2.20: an `L_TΓ`-definable set `B`, over
parameters `s` and points of `KΔ`, has a point `a` such that every `L_TΓ`-definable set over `s`
and points of `KΔ` that contains `a` has `VF`-dimension at least `dim_VF(B)`. The paper proves it
in a saturated model from (*) (checked by hand only). `GenericPoint` derives it from (*) and the
cited `VFDimRankBound` (`genericPointKΔ_of_maxIdealNotInDcl`), and (*) from `ω`-saturation and the
extension `HasNewPointExtension` (`maxIdealNotInDcl_of_isSat`), which `NewPointExtension`
constructs. -/
@[expose] def GenericPointKΔ (D : TKVFModel hT hexp M) : Prop :=
  ∀ {n k q : ℕ} (θ : FForm L (n + k + q) 0), θ.IsTΓ → ∀ (b : Fin k → M), (∀ j, b j ∈ D.KΔ) →
    ∀ (s : Fin q → M) (x₀ : Fin n → M),
      (letI := D.toLTKStructure; θ.Realize (Fin.append (Fin.append x₀ b) s) Fin.elim0) →
      ∃ a : Fin n → M, (letI := D.toLTKStructure;
        θ.Realize (Fin.append (Fin.append a b) s) Fin.elim0) ∧
        ∀ {k' : ℕ} (θ' : FForm L (n + k' + q) 0), θ'.IsTΓ → ∀ b' : Fin k' → M,
          (∀ j, b' j ∈ D.KΔ) →
          (letI := D.toLTKStructure; θ'.Realize (Fin.append (Fin.append a b') s) Fin.elim0) →
          projectionDimension {x | letI := D.toLTKStructure
            θ.Realize (Fin.append (Fin.append x b) s) Fin.elim0} ≤
          projectionDimension {x | letI := D.toLTKStructure
            θ'.Realize (Fin.append (Fin.append x b') s) Fin.elim0}

/-- The fibers of `r̄ = (p̄, q̄)`. -/
@[expose] def rFiber (P Q : D.KPartition A) (x : Fin n → M) : Set (Fin n → M) :=
  {x' | P.p x' = P.p x ∧ Q.p x' = Q.p x}

/-- `dim(p̄) = dim(r̄)`, given the claim about `K ∪ Δ`. -/
theorem KPartition.dim_eq_rdim (hgen : D.GenericPointKΔ) (P Q : D.KPartition A) :
    P.dim = maxDim A (rFiber P Q) := by
  letI := D.toLTKStructure
  refine le_antisymm (maxDim_le_maxDim fun x hx => ?_) (maxDim_le_maxDim fun x hx => ?_)
  · -- a generic point of the fiber of `p̄` through `x`
    let s : Fin (P.q + Q.q) → M := Fin.append P.c Q.c
    let θ : FForm L (n + P.m + (P.q + Q.q)) 0 := P.φ.rename (layout (posX n P.m (P.q + Q.q))
      (posY n P.m (P.q + Q.q)) (posC n P.m (P.q + Q.q) ∘ Fin.castAdd Q.q)) id
    have hθ : ∀ x', θ.Realize (Fin.append (Fin.append x' (P.p x)) s) Fin.elim0 ↔
        P.p x' = P.p x := by
      intro x'
      rw [FForm.realize_rename, comp_layout, vec_posX, vec_posY, ← Function.comp_assoc,
        vec_posC, Function.comp_id]
      have e3 : (s ∘ Fin.castAdd Q.q) = P.c := funext fun i => Fin.append_left _ _ i
      rw [e3]
      exact P.fib x x'
    obtain ⟨a, ha, hgen'⟩ := hgen θ (P.isTΓ.rename _ _) (P.p x) (P.mem x) s x ((hθ x).mpr rfl)
    have haP : P.p a = P.p x := (hθ a).mp ha
    let θ' : FForm L (n + (P.m + Q.m) + (P.q + Q.q)) 0 := FForm.conj
      (P.φ.rename (layout (posX n (P.m + Q.m) (P.q + Q.q))
        (posY n (P.m + Q.m) (P.q + Q.q) ∘ Fin.castAdd Q.m)
        (posC n (P.m + Q.m) (P.q + Q.q) ∘ Fin.castAdd Q.q)) id)
      (Q.φ.rename (layout (posX n (P.m + Q.m) (P.q + Q.q))
        (posY n (P.m + Q.m) (P.q + Q.q) ∘ Fin.natAdd P.m)
        (posC n (P.m + Q.m) (P.q + Q.q) ∘ Fin.natAdd P.q)) id)
    have hθ' : ∀ x', θ'.Realize (Fin.append (Fin.append x' (Fin.append (P.p a) (Q.p a))) s)
        Fin.elim0 ↔ x' ∈ rFiber P Q a := by
      intro x'
      rw [FForm.realize_conj, FForm.realize_rename, FForm.realize_rename, comp_layout,
        comp_layout, vec_posX, ← Function.comp_assoc, ← Function.comp_assoc,
        ← Function.comp_assoc, ← Function.comp_assoc, vec_posY, vec_posC, Function.comp_id]
      have e1 : (Fin.append (P.p a) (Q.p a) ∘ Fin.castAdd Q.m) = P.p a :=
        funext fun i => Fin.append_left _ _ i
      have e2 : (Fin.append (P.p a) (Q.p a) ∘ Fin.natAdd P.m) = Q.p a :=
        funext fun i => Fin.append_right _ _ i
      have e3 : (s ∘ Fin.castAdd Q.q) = P.c := funext fun i => Fin.append_left _ _ i
      have e4 : (s ∘ Fin.natAdd P.q) = Q.c := funext fun i => Fin.append_right _ _ i
      rw [e1, e2, e3, e4, P.fib, Q.fib]
      rfl
    have hmem' : ∀ j, Fin.append (P.p a) (Q.p a) j ∈ D.KΔ := by
      intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · rw [Fin.append_left]; exact P.mem a i
      · rw [Fin.append_right]; exact Q.mem a i
    have hle := hgen' θ' ((P.isTΓ.rename _ _).conj (Q.isTΓ.rename _ _))
      (Fin.append (P.p a) (Q.p a)) hmem' ((hθ' a).mpr ⟨rfl, rfl⟩)
    have haA : a ∈ A := (P.uniform x a haP).mpr hx
    refine ⟨a, haA, ?_⟩
    rw [P.fiber_eq hx]
    have e5 : {x' | θ.Realize (Fin.append (Fin.append x' (P.p x)) s) Fin.elim0} =
        {x' | P.p x' = P.p x} := Set.ext fun x' => hθ x'
    have e6 : {x' | θ'.Realize (Fin.append (Fin.append x' (Fin.append (P.p a) (Q.p a))) s)
        Fin.elim0} = rFiber P Q a := Set.ext fun x' => hθ' x'
    rw [e5, e6] at hle
    exact hle
  · -- the fiber of `r̄` lies in the fiber of `p̄`
    refine ⟨x, hx, projectionDimension_mono ?_⟩
    rw [P.fiber_eq hx]
    exact fun x' h => h.1

/-- **Lemma 2.20**: two `K`-partitions of `A` have the same dimension. Conditional on the claim
about `K ∪ Δ` (`GenericPointKΔ`), which the paper proves from (*) in a saturated model. -/
theorem lemma_2_20 (hgen : D.GenericPointKΔ) (P Q : D.KPartition A) : P.dim = Q.dim := by
  rw [P.dim_eq_rdim hgen Q, Q.dim_eq_rdim hgen P]
  congr 1
  funext x
  ext x'
  exact and_comm

/-! ### Remark 2.21 (a) -/

/-- Remark 2.21 (a): the dimension of `A`, the dimension of a `K`-partition of `A` (`⊥` if `A`
has none). -/
@[expose] noncomputable def dimDef (D : TKVFModel hT hexp M) {n : ℕ} (A : Set (Fin n → M)) :
    WithBot ℕ := by
  classical
  exact if h : Nonempty (D.KPartition A) then h.some.dim else ⊥

/-- **Remark 2.21 (a)**: `dim(A)` is the dimension of any `K`-partition of `A`. Conditional on
`GenericPointKΔ`, as Lemma 2.20. -/
theorem remark_2_21_a (hgen : D.GenericPointKΔ) (P : D.KPartition A) : D.dimDef A = P.dim := by
  unfold dimDef
  rw [dif_pos ⟨P⟩]
  exact lemma_2_20 hgen _ _

variable (D) in
/-- Every definable set has a `K`-partition (Lemma 2.18). Assumes the cited hypotheses of
Theorem 2.13. -/
theorem nonempty_kPartition {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp) {q : ℕ}
    (ψ : (LTK L).Formula (Fin n ⊕ Fin q)) (c : Fin q → M) :
    Nonempty (D.KPartition {x | letI := D.toLTKStructure; ψ.Realize (Sum.elim x c)}) := by
  obtain ⟨m, p, φ, hφ, hmem, hdef, huni, hfib⟩ := D.lemma_2_18 hTc hres hval ψ c
  exact ⟨⟨m, p, q, c, φ, hφ, hmem, hdef, fun x x' h => huni x x' h, hfib⟩⟩

end TKVFModel

end PseudoExp.Section2
