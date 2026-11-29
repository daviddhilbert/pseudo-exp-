module

public import PseudoExpSection3.CorrectValid

/-!
# The cited result of Yin I

Section 3 cites [Yin I, Corollary 5.6] in the proof of Lemma 3.4, applied in the `L_TRV`-reduct
over `KΔ` of a polydisc (decision S1: a named hypothesis). Yin I works in a model of `TCVF` over a
small base `𝕊` with `Γ(𝕊)` nontrivial [Yin I, Hypothesis 4.1]. The `T_convex`-reduct `(VF, 𝒪)` of a
model of `TKVF` is such a model (`T` is polynomially bounded, hence power-bounded), with `RV` the
imaginary sort `VF^×/(1 + 𝔪)`; a set of parameters `P ⊆ VF` generates the base.

[Yin I, Corollary 5.6]: for a definable set `A ⊆ VF^n` and a definable function `f : A → RV^m`
there is a special bijection `T` on `A` [Yin I, Definition 5.2] such that `T(A)` is an
`RV`-pullback and `f ∘ T⁻¹` is `rv`-contractible.

`YinCor56` states the case used: `A` is an `RV`-polydisc `rvPolydisc w F` with data in `P` (its
frozen coordinates are the `RV`-coordinates of Yin I), and `f = rv ∘ g` for a function `g` whose
graph on the polydisc is definable in `(VF, 𝒪)` over `P`. A special bijection of [Yin I] on such a
polydisc is a chain of components in the sense of `GeoValid`, in append form (component `k` writes
into the new coordinate `N + k`), whose loci and foci are definable in `(VF, 𝒪)` over `P`. On the
image of a full polydisc the `RV`-pullbacks of Yin I and the present ones agree (the only frozen
coordinates are the `RV`-coordinates and those equal to `0`), so this is a translation of Yin I's
notion, not a different one. That `T(A)` is an `RV`-pullback is not part of the statement: it
follows from `GeoValid.isRVPullback_image`.

The formalization of Yin I in generalized Euler proves Corollary 5.6 (`PreparedMap.graph_contracts`)
in its two-sorted `(VF, RV)` setting; the bridge from a model of `TKVF` to that setting is not built
(REUSE.md, option (B)).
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

/-! ### Padding with zero coordinates -/

/-- A point of `VF^N`, followed by `ℓ` zeros. -/
@[expose] def padPt {M : Type*} [Zero M] {N : ℕ} (ℓ : ℕ) (x : Fin N → M) : Fin (N + ℓ) → M :=
  Fin.append x 0

/-- A set in `VF^N`, followed by `ℓ` zero coordinates. -/
@[expose] def padTo {M : Type*} [Zero M] {N : ℕ} (ℓ : ℕ) (A : Set (Fin N → M)) :
    Set (Fin (N + ℓ) → M) := padPt ℓ '' A

/-- The first `N` coordinates. -/
@[expose] def unpad {M : Type*} {N : ℕ} (ℓ : ℕ) (z : Fin (N + ℓ) → M) : Fin N → M :=
  fun i => z (Fin.castAdd ℓ i)

@[simp] theorem unpad_padPt {M : Type*} [Zero M] {N : ℕ} (ℓ : ℕ) (x : Fin N → M) :
    unpad ℓ (padPt ℓ x) = x := by
  funext i; simp [unpad, padPt]

@[simp] theorem padPt_natAdd {M : Type*} [Zero M] {N : ℕ} (ℓ : ℕ) (x : Fin N → M) (k : Fin ℓ) :
    padPt ℓ x (Fin.natAdd N k) = 0 := by
  simp [padPt]

namespace TKVFModel

open SignedValuedData

variable (D : TKVFModel hT hexp M)

/-- A chain whose components have loci and foci definable in `(VF, 𝒪)` over `P`: a special
bijection of [Yin I, Definition 5.2], read in the `T_convex`-reduct over `P`. -/
@[expose] def YinValid (P : Set M) {N : ℕ} (X : Set (Fin N → M)) (cs : List (SComp M N)) :
    Prop :=
  D.GeoValid X cs ∧ ∀ c ∈ cs, D.CDefOn P c.locus ∧
    D.CDefOn P {w : Fin (N + 1) → M | w (Fin.last N) = c.focus (Fin.init w)}

/-- A chain in append form: component `k` writes into the coordinate `N + k`. -/
@[expose] def AppendForm {N ℓ : ℕ} (cs : List (SComp M (N + ℓ))) : Prop :=
  ∃ h : cs.length = ℓ, ∀ (k : ℕ) (hk : k < cs.length), cs[k].slot = Fin.natAdd N ⟨k, h ▸ hk⟩

/-- **Cited: [Yin I, Corollary 5.6]**, for a function on an `RV`-polydisc, in the
`T_convex`-reduct over a set of parameters `P` with `Γ` nontrivial. -/
@[expose] def YinCor56 : Prop :=
  ∀ (P : Set M), (∃ p ∈ P, p ≠ 0 ∧ |D.vv p| ≠ 1) →
  ∀ (N : ℕ) (w : Fin N → M) (F : Set (Fin N)), (∀ i, w i ∈ D.KΔ) → (∀ i, w i ∈ P) →
  ∀ g : (Fin N → M) → M,
    D.CDefOn P {v : Fin (N + 1) → M | Fin.init v ∈ D.rvPolydisc w F ∧
      v (Fin.last N) = g (Fin.init v)} →
    ∃ (ℓ : ℕ) (cs : List (SComp M (N + ℓ))), AppendForm cs ∧
      D.YinValid P (padTo ℓ (D.rvPolydisc w F)) cs ∧
      ∀ z ∈ D.rvPolydisc w F, ∀ z' ∈ D.rvPolydisc w F,
        D.lgv (D.chainFun cs (padPt ℓ z)) = D.lgv (D.chainFun cs (padPt ℓ z')) →
        D.lg (g z) = D.lg (g z')

end TKVFModel

end PseudoExp.Section2
