module

public import PseudoExpSection4.KFubini

/-!
# Definition 4.15: relatively unary and relatively special bijections

Representation (decision U8). A set `A ⊆ VF^(k+1) × KΔ^(N − k − 1)` is a subset of `M^N` whose
first `k + 1` coordinates are the `VF`-coordinates and whose other coordinates lie in `KΔ`
(`KDTail`). For `i ≤ k`, `prOther i x ∈ VF^k` lists the `VF`-coordinates of `x` other than `i`, in
order (the projection `pr_ĩ` of the paper).

* `RelUnary S A' A B' B i j G`: `G : A' → B'` is an `S`-definable bijection with `G(A) = B`, the
  identity off `A`, and `pr_j̃ ∘ G = pr_ĩ` on `A` (Definition 4.15).
* `RelSpecial S A B i j G`: moreover, on each fiber `A_a = {x ∈ A | pr_ĩ x = a}`, `G` is a special
  bijection over the base `S⟨a⟩ = tkClosure (S ∪ range a)`. The fiber is read through the chart
  `x ↦ (x_i, x_{k+1}, …, x_{N−1}) ∈ VF × KΔ^(N − k − 1)`; the special bijection is a chain valid on
  the padded chart image, and the chart of `G x` (at `j`) is its value. The `ℓ` slots of the chain
  are the last `ℓ` coordinates of `M^N'`, `N' = N + ℓ`, as in Section 3.

With `i = j` this is the paper's simplification; general `(i, j)` is kept as in the definition.
-/

@[expose] public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 PseudoExp.Section4

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

variable {D : TKVFModel hT hexp M} {S : Set M}

section Coords

variable {N k : ℕ}

/-- `A ⊆ VF^(k+1) × KΔ^(N − k − 1)`: the coordinates after the first `k + 1` lie in `KΔ`. -/
def KDTail (D : TKVFModel hT hexp M) (k : ℕ) (A : Set (Fin N → M)) : Prop :=
  ∀ x ∈ A, ∀ l : Fin N, k + 1 ≤ l.val → x l ∈ D.KΔ

/-- `pr_ĩ`: the `VF`-coordinates other than `i`, in order. -/
def prOther (hk : k + 1 ≤ N) (i : Fin (k + 1)) (x : Fin N → M) : Fin k → M :=
  fun r => x (Fin.castLE hk (i.succAbove r))

/-- The fiber `A_a` of `A` over `a ∈ VF^k` (the other `VF`-coordinates). -/
def vfFiber (hk : k + 1 ≤ N) (i : Fin (k + 1)) (A : Set (Fin N → M)) (a : Fin k → M) :
    Set (Fin N → M) :=
  {x | x ∈ A ∧ prOther hk i x = a}

/-- The chart of a fiber: `x ↦ (x_i, x_{k+1}, …, x_{N−1})`. -/
def vfChart (hk : k + 1 ≤ N) (i : Fin (k + 1)) (x : Fin N → M) : Fin (1 + (N - (k + 1))) → M :=
  Fin.append (fun _ : Fin 1 => x (Fin.castLE hk i))
    (fun t : Fin (N - (k + 1)) => x ⟨k + 1 + t, by omega⟩)

end Coords

/-- **Definition 4.15, relatively unary.** `G : A' → B'` is an `S`-definable bijection with
`G(A) = B`, `A ⊆ VF^(k+1) × KΔ^(N − k − 1)`, `B ⊆ VF^(k+1) × KΔ^(N' − k − 1)`, `G` is the identity
off `A`, and `pr_j̃ ∘ G = pr_ĩ` on `A`. -/
structure RelUnary (S : Set M) {N N' k : ℕ} (hk : k + 1 ≤ N) (hk' : k + 1 ≤ N')
    (A' A : Set (Fin N → M)) (B' B : Set (Fin N' → M)) (i j : Fin (k + 1))
    (G : (Fin N → M) → (Fin N' → M)) : Prop where
  subA : A ⊆ A'
  subB : B ⊆ B'
  tailA : D.KDTail k A
  tailB : D.KDTail k B
  defA' : D.TKDef S A'
  defA : D.TKDef S A
  tkFunV : D.TKFunV S G
  bij : Set.BijOn G A' B'
  image : G '' A = B
  off : ∀ x ∈ A' \ A, ∃ e : N' = N, G x = fun l => x (Fin.cast e l)
  unary : ∀ x ∈ A, prOther hk' j (G x) = prOther hk i x

/-- **Definition 4.15, relatively special.** A relatively unary `G` (here with `A' = A`) such that
on each fiber `A_a`, `a ∈ pr_ĩ(A)`, `G` is a special bijection over `S⟨a⟩`: a chain `T_a`, valid over
`tkClosure (S ∪ range a)` on the padded chart image of `A_a`, whose value at the chart of `x` is the
chart of `G x`. -/
structure RelSpecial (S : Set M) {N k ℓ : ℕ} (hk : k + 1 ≤ N) (hk' : k + 1 ≤ N + ℓ)
    (A : Set (Fin N → M)) (B : Set (Fin (N + ℓ) → M)) (i j : Fin (k + 1))
    (G : (Fin N → M) → (Fin (N + ℓ) → M)) : Prop extends
    D.RelUnary S hk hk' A A B B i j G where
  special : ∀ a ∈ prOther hk i '' A, ∃ Tc : List (SComp M (1 + (N - (k + 1)) + ℓ)),
    D.Valid (tkClosure D (S ∪ Set.range a)) (padTo ℓ (vfChart hk i '' vfFiber hk i A a)) Tc ∧
    ∀ x ∈ vfFiber hk i A a, vfChart hk' j (G x) =
      fun t => D.chainFun Tc (padPt ℓ (vfChart hk i x)) (Fin.cast (by omega) t)

/-! ### Basic properties -/

theorem RelUnary.injOn {N N' k : ℕ} {hk : k + 1 ≤ N} {hk' : k + 1 ≤ N'}
    {A' A : Set (Fin N → M)} {B' B : Set (Fin N' → M)} {i j : Fin (k + 1)}
    {G : (Fin N → M) → (Fin N' → M)} (h : D.RelUnary S hk hk' A' A B' B i j G) :
    Set.InjOn G A' := h.bij.injOn

/-- The inverse of a relatively unary bijection is relatively unary. -/
theorem RelUnary.symm (hS0 : (0 : M) ∈ S) {N N' k : ℕ} {hk : k + 1 ≤ N} {hk' : k + 1 ≤ N'}
    {A' A : Set (Fin N → M)} {B' B : Set (Fin N' → M)} {i j : Fin (k + 1)}
    {G : (Fin N → M) → (Fin N' → M)} (h : D.RelUnary S hk hk' A' A B' B i j G)
    (hB' : D.TKDef S B') (hB : D.TKDef S B) :
    ∃ G' : (Fin N' → M) → (Fin N → M), D.RelUnary S hk' hk B' B A' A j i G' ∧
      ∀ x ∈ A', G' (G x) = x := by
  obtain ⟨G', hG', hbij', hinv⟩ := tkFunV_invOn h.defA' hB' hS0 h.tkFunV h.bij
  have hinv2 : ∀ y ∈ B', G (G' y) = y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := h.bij.surjOn hy
    rw [hinv x hx]
  refine ⟨G', ⟨h.subB, h.subA, h.tailB, h.tailA, hB', hB, hG', hbij', ?_, ?_, ?_⟩, hinv⟩
  · rw [← h.image, Set.image_image]
    exact (Set.image_congr fun x hx => hinv x (h.subA hx)).trans (Set.image_id' A)
  · rintro y ⟨hy, hyB⟩
    obtain ⟨x, hx, rfl⟩ := h.bij.surjOn hy
    have hxA : x ∉ A := fun hxA => hyB (h.image ▸ ⟨x, hxA, rfl⟩)
    obtain ⟨e, he⟩ := h.off x ⟨hx, hxA⟩
    subst e
    refine ⟨rfl, ?_⟩
    rw [hinv x hx, he]
    rfl
  · rintro y hy
    obtain ⟨x, hx, rfl⟩ : y ∈ G '' A := h.image ▸ hy
    rw [hinv x (h.subA hx), h.unary x hx]

end TKVFModel

end PseudoExp.Section2
