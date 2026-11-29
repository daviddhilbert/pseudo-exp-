module

public import PseudoExpSection2.QEFinalStage
public import PseudoExpSection2.PiecewiseTerms
import all Section2.ConvexLanguage

/-!
# Preliminaries for the construction (★) of the quantifier-elimination proof

This file states the cited inputs from van den Dries's work that the first two stages of the
proof of Theorem 2.5 use (decision D8). Each is stated in a model of `TKVF`, where the value
group is `K^×` (through `vv`) and the residue field is `K` (through `res`, Remark 2.3).

* `ResidualStep`: the residual one-generator extension. Let `c ∈ K` have a residue that is new
  over an `L_T`-substructure `D`, and let `d` realize the corresponding `L_T`-type over the image
  of `K ∩ D`. Then an embedding of `D` preserving the valuation ring extends with `c ↦ d`.
  The extension has no new values, and its residues come from the closure of `K ∩ D` and `c`.
  Sources: van den Dries–Lewenberg 1995, §3 (the proof of Theorem 3.10), and van den Dries 1997,
  §5 (the Wilkie inequality).
* `ValuationalStep`: the valuational one-generator extension. Let `x > 0` have a value outside the
  `ℰ`-span of the values of `D`, and let `y > 0` induce an order-preserving extension of the value
  map. Then the embedding extends with `x ↦ y`. The residues do not change, and the new values are
  `|vv d| · vv(x^e)`. Same sources.

It also proves the basic facts about powers used below: the power scheme as an equation
(`π_pw`), and closure of `L_T`-substructures under powers (`pw_mem_of_closed`).
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] (hT : Hypogenous T E)
  {Texp : (Lexp L).Theory} (hexp : Epigenous T Texp hT.terms)

/-- The power `x ^ e` given by named field powers, `0` for `x ≤ 0`. -/
abbrev pw {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [L.Structure M]
    {graph : E → L.Formula (Fin 2)} (g : NamedFieldPowers M graph) (e : E) (x : M) : M :=
  totalFieldPower (g.pow e) x

/-! ### The cited inputs -/

/-- Cited (van den Dries–Lewenberg 1995, §3; van den Dries 1997, §5): the residual one-generator
extension. -/
@[expose] def ResidualStep : Prop :=
  ∀ (N V : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [TopologicalSpace N]
    [OrderTopology N] [L.Structure N] [Field V] [LinearOrder V] [IsStrictOrderedRing V]
    [TopologicalSpace V] [OrderTopology V] [L.Structure V]
    (DN : TKVFModel hT hexp N) (DV : TKVFModel hT hexp V) (D : L.Substructure N) (f : D ↪[L] V),
    (∀ x : D, |DV.vv (f x)| ≤ 1 ↔ |DN.vv x| ≤ 1) →
    (∀ x : D, (x : N) ∈ DN.K → f x ∈ DV.K) →
    (∀ y : D, |DN.vv y| = 1 → ∃ k : D, (k : N) ∈ DN.K ∧ |DN.vv ((y : N) - k)| < 1) →
    ∀ (c : N) (d : V), c ∈ DN.K → d ∈ DV.K → (∀ y : D, ¬ |DN.vv ((y : N) - c)| < 1) →
    (∀ {n : ℕ} (φ : L.Formula (Fin (n + 1))) (ks : Fin n → D), (∀ i, ((ks i : D) : N) ∈ DN.K) →
      (φ.Realize (Fin.snoc (fun i => ((ks i : D) : N)) c) ↔
        φ.Realize (Fin.snoc (fun i => f (ks i)) d))) →
    ∃ f' : Substructure.closure L (insert c (D : Set N)) ↪[L] V,
      (∀ x : D, f' ⟨x, Substructure.subset_closure (Set.mem_insert_of_mem _ x.2)⟩ = f x) ∧
      f' ⟨c, Substructure.subset_closure (Set.mem_insert _ _)⟩ = d ∧
      (∀ x, |DV.vv (f' x)| ≤ 1 ↔ |DN.vv x| ≤ 1) ∧
      (∀ y : Substructure.closure L (insert c (D : Set N)), (y : N) ≠ 0 →
        ∃ x : D, (x : N) ≠ 0 ∧ |DN.vv y| = |DN.vv x|) ∧
      (∀ y : Substructure.closure L (insert c (D : Set N)), |DN.vv y| = 1 →
        ∃ k ∈ Substructure.closure L (insert c {k : N | k ∈ D ∧ k ∈ DN.K}),
          |DN.vv ((y : N) - k)| < 1)

/-- Cited (van den Dries–Lewenberg 1995, §3; van den Dries 1997, §5): the valuational
one-generator extension. -/
@[expose] def ValuationalStep : Prop :=
  ∀ (N V : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [TopologicalSpace N]
    [OrderTopology N] [L.Structure N] [Field V] [LinearOrder V] [IsStrictOrderedRing V]
    [TopologicalSpace V] [OrderTopology V] [L.Structure V]
    (DN : TKVFModel hT hexp N) (DV : TKVFModel hT hexp V)
    (gN : NamedFieldPowers N hT.graph) (gV : NamedFieldPowers V hT.graph)
    (D : L.Substructure N) (f : D ↪[L] V),
    (∀ x : D, |DV.vv (f x)| ≤ 1 ↔ |DN.vv x| ≤ 1) →
    ∀ (x : N) (y : V), 0 < x → 0 < y →
    (∀ (d : D) (e : E), (d : N) ≠ 0 → e ≠ 0 → |DN.vv d| ≠ DN.vv (pw gN e x)) →
    (∀ (d : D) (e : E), (d : N) ≠ 0 →
      (|DN.vv d| * DN.vv (pw gN e x) < 1 ↔ |DV.vv (f d)| * DV.vv (pw gV e y) < 1)) →
    ∃ f' : Substructure.closure L (insert x (D : Set N)) ↪[L] V,
      (∀ z : D, f' ⟨z, Substructure.subset_closure (Set.mem_insert_of_mem _ z.2)⟩ = f z) ∧
      f' ⟨x, Substructure.subset_closure (Set.mem_insert _ _)⟩ = y ∧
      (∀ z, |DV.vv (f' z)| ≤ 1 ↔ |DN.vv z| ≤ 1) ∧
      (∀ z : Substructure.closure L (insert x (D : Set N)), |DN.vv z| = 1 →
        ∃ w : D, |DN.vv ((z : N) - w)| < 1) ∧
      (∀ z : Substructure.closure L (insert x (D : Set N)), (z : N) ≠ 0 →
        ∃ (w : D) (e : E), (w : N) ≠ 0 ∧ |DN.vv z| = |DN.vv w| * DN.vv (pw gN e x))

/-! ### Powers -/

section Powers

variable {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [L.Structure M]
  {graph : E → L.Formula (Fin 2)}

theorem pw_mk (g : NamedFieldPowers M graph) (e : E) {x : M} (hx : 0 < x) :
    pw g e x = (g.pow e ⟨x, hx⟩ : M) :=
  totalFieldPower_positive (g.pow e) ⟨x, hx⟩

theorem pw_pos (g : NamedFieldPowers M graph) (e : E) {x : M} (hx : 0 < x) : 0 < pw g e x := by
  rw [pw_mk g e hx]
  exact (g.pow e ⟨x, hx⟩).2

theorem pw_of_nonpos (g : NamedFieldPowers M graph) (e : E) {x : M} (hx : x ≤ 0) :
    pw g e x = 0 :=
  totalFieldPower_of_not_pos (g.pow e) (not_lt.mpr hx)

theorem pw_mul (g : NamedFieldPowers M graph) (e : E) {x y : M} (hx : 0 < x) (hy : 0 < y) :
    pw g e (x * y) = pw g e x * pw g e y := by
  rw [pw_mk g e (mul_pos hx hy), pw_mk g e hx, pw_mk g e hy]
  have := map_mul (g.pow e) ⟨x, hx⟩ ⟨y, hy⟩
  exact congrArg Subtype.val this

theorem pw_comp (g : NamedFieldPowers M graph) (e e' : E) {x : M} (hx : 0 < x) :
    pw g e (pw g e' x) = pw g (e * e') x := by
  rw [pw_mk g e' hx, pw_mk g e (g.pow e' ⟨x, hx⟩).2, pw_mk g (e * e') hx, g.mul]

theorem pw_one (g : NamedFieldPowers M graph) {x : M} (hx : 0 < x) : pw g 1 x = x := by
  rw [pw_mk g 1 hx, g.one]

theorem pw_inv_pw (g : NamedFieldPowers M graph) {e : E} (he : e ≠ 0) {x : M} (hx : 0 < x) :
    pw g e⁻¹ (pw g e x) = x := by
  rw [pw_comp g _ _ hx, inv_mul_cancel₀ he, pw_one g hx]

theorem realize_graph_iff (g : NamedFieldPowers M graph) (e : E) (x y : M) :
    (graph e).Realize ![x, y] ↔ pw g e x = y := by
  rw [g.defines]
  rfl

/-- `L_T`-closed sets are closed under the named powers, since `T` is universal and eliminates
quantifiers. -/
theorem pw_mem_of_closed (hT : Hypogenous T E) [M ⊨ T] (g : NamedFieldPowers M hT.graph)
    (C : Set M) (hC : ∀ {n} (f : L.Functions n) (x : Fin n → M), (∀ i, x i ∈ C) → funMap f x ∈ C)
    (e : E) {x : M} (hxC : x ∈ C) : pw g e x ∈ C := by
  have hsub : SubstructuresAreModels T := fun M' _ _ S => by
    have : T.IsUniversal := hT.universal
    exact Theory.IsUniversal.models_of_embedding S.subtype
  let φ : L.Formula (Option (Fin 1)) :=
    (hT.graph e).relabel (fun i : Fin 2 => if i = 0 then some 0 else none)
  have hφ : ∀ z : M, φ.Realize (fun o => o.elim z ![x]) ↔ pw g e x = z := by
    intro z
    rw [Formula.realize_relabel, ← realize_graph_iff g e x z]
    apply iff_of_eq
    congr 1
    funext i
    fin_cases i <;> rfl
  obtain ⟨t, ht⟩ := exists_term_eq_of_unique hsub hT.qe hT.terms.zero φ ![x] (pw g e x)
    ((hφ _).mpr rfl) (fun y' hy' => ((hφ y').mp hy').symm)
  rw [← ht]
  clear ht
  induction t with
  | var i => fin_cases i; exact hxC
  | func f ts ih => exact hC f _ ih

end Powers

/-! ### The power scheme as an equation -/

namespace TKVFModel

variable {hT hexp} {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M]
  [TopologicalSpace M] [OrderTopology M] [L.Structure M] (D : TKVFModel hT hexp M)

theorem π_pos {c : M} (hc : c ∈ D.K) (hc0 : 0 < c) : 0 < D.π c := by
  have h := D.vv_π c hc hc0.ne'
  rcases lt_trichotomy (D.π c) 0 with h' | h' | h'
  · have := D.vv_neg_of_neg h'; rw [h] at this; linarith
  · rw [h', D.vv_zero] at h; exact absurd h hc0.ne
  · exact h'

/-- The power scheme of (Ax. 4) as an equation. -/
theorem π_pw (g : NamedFieldPowers M hT.graph) (e : E) {c : M} (hc : c ∈ D.K) (hc0 : 0 < c) :
    D.π (pw g e c) = pw g e (D.π c) :=
  D.power_scheme e c _ _ hc hc0 ((realize_graph_iff g e c _).mpr rfl)
    ((realize_graph_iff g e _ _).mpr rfl)

theorem pw_mem_K (g : NamedFieldPowers M hT.graph) (e : E) {c : M} (hc : c ∈ D.K) :
    pw g e c ∈ D.K := by
  have : M ⊨ T := D.models_T
  exact pw_mem_of_closed hT g (D.K : Set M) (fun f x hx => D.K_closed f x hx) e hc

end TKVFModel

end PseudoExp.Section2
