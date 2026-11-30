module

public import PseudoExpSection4.Prop425
public import PseudoExpSection4.KPartReduct

/-!
# The cited results of Yin I for Section 4

The paper derives Lemmas 4.17 and 4.23 from [Yin I, Lemmas 5.24 and 5.26], applied to the fibers
of a `K`-partition, which are definable in the `T_convex`-reduct `(VF, 𝒪)` over the value of the
partition (`KPartition.cDefOn_slice`). As for [Yin I, Corollary 5.6] in Section 3, the two lemmas
are stated here in the reduct of a model of `TKVF` over a set of parameters `P` with `Γ(P)`
nontrivial [Yin I, Hypothesis 4.1], with the `RV`-coordinates of Yin I read as `KΔ`-coordinates
through `lg`.

* `YinLemma524`: [Yin I, Lemma 5.24]: for definable sets `A ⊆ VF^k × KΔ^m`, `B ⊆ VF^k × KΔ^{m'}`
  (`k ≥ 1`) and a definable bijection `f : A → B`, there is a definable finite partition of `A`
  on whose pieces `f` is a composition of relatively unary bijections. The definability of the
  output is required only in `L_TK` over `P`, which is weaker than in the reduct.
* `YinLemma526`: [Yin I, Lemma 5.26]: for a definable set `A ⊆ VF^2 × KΔ^m` there are a definable
  map `s` with values in `KΔ` and standard contractions of `f(A)`, `f(x) = (x, s(x))`, in the two
  orders of the coordinates, with equal classes. Yin I states the equality in `gsk RV[≤ 2]`; the
  statement here takes its image in `𝒪 ⌞ 𝒪` (Remark 4.12), and the standard contractions of Yin I
  are standard contractions here (`ContrVal`, whose steps form a wider class) whose steps are
  definable in `L_TK` over `P`.

The formalization of Yin I in generalized Euler proves both lemmas (`TwoCellStandardContractions`
and the unary factorization) in its own two-sorted setting; the bridge from a model of `TKVF` to
that setting is not built, as in Section 3.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 PseudoExp.Section4

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

open SignedValuedData

/-- The graph of `f` over `A`, as a subset of `VF^{a+b}`. -/
def graphOn {a b : ℕ} (A : Set (Fin a → M)) (f : (Fin a → M) → (Fin b → M)) :
    Set (Fin (a + b) → M) :=
  {z | (fun i => z (Fin.castAdd b i)) ∈ A ∧ (fun j => z (Fin.natAdd a j)) = f fun i => z (Fin.castAdd b i)}

variable (D : TKVFModel hT hexp M)

/-- **Cited: [Yin I, Lemma 5.24]**, in the `T_convex`-reduct over a set of parameters `P` with
`Γ(P)` nontrivial: a bijection definable in the reduct between sets definable in the reduct is,
on the pieces of a finite partition definable over `P`, a composition of relatively unary
bijections definable over `P`. -/
def YinLemma524 : Prop :=
  ∀ (P : Set M), (∃ p ∈ P, p ≠ 0 ∧ |D.vv p| ≠ 1) →
  ∀ {n₀ m m' : ℕ} (A : Set (Fin (n₀ + 1 + m) → M)) (B : Set (Fin (n₀ + 1 + m') → M))
    (f : (Fin (n₀ + 1 + m) → M) → (Fin (n₀ + 1 + m') → M)),
    D.CDefOn P A → D.CDefOn P B → D.KTail A → D.KTail B → D.CDefOn P (graphOn A f) →
    Set.BijOn f A B →
    ∃ (r : ℕ) (Q : Fin r → Set (Fin (n₀ + 1 + m) → M)), (∀ t, D.TKDef P (Q t)) ∧
      Pairwise (fun s t => Disjoint (Q s) (Q t)) ∧ (⋃ t, Q t) = A ∧
      ∀ t, ∃ G, RUChainV D P (n₀ + 1) m m' (Q t) (f '' Q t) G ∧ Set.EqOn G f (Q t)

/-- **Cited: [Yin I, Lemma 5.26]**, in the `T_convex`-reduct over a set of parameters `P` with
`Γ(P)` nontrivial: for `A ⊆ VF^2 × KΔ^m` definable in the reduct there are `s` with values in
`KΔ` and standard contractions of `{(x, s(x)) | x ∈ A}` in the two orders with the same class. -/
def YinLemma526 (Vd : VdDEuler D) : Prop :=
  ∀ (P : Set M), (∃ p ∈ P, p ≠ 0 ∧ |D.vv p| ≠ 1) →
  ∀ {m : ℕ} (A : Set (Fin (0 + 1 + 1 + m) → M)), D.CDefOn P A → D.KTail A →
    ∃ (l : ℕ) (s : (Fin (0 + 1 + 1 + m) → M) → (Fin l → M)), D.TKFunV P s ∧
      (∀ x ∈ A, ∀ i, s x i ∈ D.KΔ) ∧ ∃ c : DimEuler2,
        ContrVal P Vd (0 + 1 + 1) (m + l) ∅ (appTail s '' A) c ∧
        ContrVal P Vd (0 + 1 + 1) (m + l) ∅ (swapLast (appTail s '' A)) c

end TKVFModel

end PseudoExp.Section2
