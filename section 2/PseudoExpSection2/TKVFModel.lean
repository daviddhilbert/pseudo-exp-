module

public import PseudoExpSection2.SignedValuedData
public import PseudoExpSection2.Setting
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Topology.Order.Basic

/-!
# Semantic models of `TKVF` (Definition 2.11)

`TKVFModel hT hexp M` is a model of `TKVF` presented through its data: the ordered field `M`, a
model of `T` through the terms of `hT`, together with `K`, `vv`, `ac`, `π`, `exp` and `log` as
functions, and the axioms (Ax. 1)–(Ax. 4) of Definition 2.11.

* (Ax. 1) `K` is closed under the function symbols of `L_T`, `exp` and `log` vanish outside `K`,
  and `K` with `exp`, `log` is a model of `T_exp`.
* (Ax. 2)–(Ax. 4): `SignedValuedData`, together with T-convexity of the valuation ring
  `𝒪 = {x | |vv x| ≤ 1}` (part of "signed valuation map", which refers to `TCVF`) and the power
  scheme `π(c ^ r) = π(c) ^ r` for `c ∈ K⁺` and `r ∈ E`.

The first-order theory `TKVF` in `L_TK`, and the theorem that its models are exactly these
structures, are added in a later module.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language GeneralizedEuler.Section2

universe u v w

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] (D : SignedValuedData M)

theorem abs_vv_mul (x y : M) : |D.vv (x * y)| = |D.vv x| * |D.vv y| := by
  rw [D.vv_mul, abs_mul]

/-- The valuation ring `𝒪 = {x | |vv x| ≤ 1}` of the signed valuation. -/
@[expose] def valuationSubring : ValuationSubring M where
  carrier := {x | |D.vv x| ≤ 1}
  zero_mem' := by simp [D.vv_zero]
  one_mem' := by simp [D.vv_one]
  add_mem' := by
    intro x y hx hy
    exact (D.abs_vv_add_le x y).trans (max_le hx hy)
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    rw [D.abs_vv_mul]
    nlinarith [abs_nonneg (D.vv x), abs_nonneg (D.vv y)]
  neg_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at *
    rwa [D.vv_neg, abs_neg]
  mem_or_inv_mem' := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · left; simp [D.vv_zero]
    rcases le_total |D.vv x| 1 with h | h
    · exact Or.inl h
    · right
      show |D.vv x⁻¹| ≤ 1
      rw [D.vv_inv hx, abs_inv]
      exact inv_le_one_of_one_le₀ h

theorem mem_valuationSubring_iff (x : M) : x ∈ D.valuationSubring ↔ |D.vv x| ≤ 1 := Iff.rfl

/-- `K ⊆ 𝒪`. -/
theorem K_le_valuationSubring : (D.K : Set M) ⊆ D.valuationSubring :=
  fun x hx => D.abs_vv_le_one_of_mem x hx

/-- The valuation ring is proper. -/
theorem valuationSubring_ne_top : D.valuationSubring ≠ ⊤ := by
  intro h
  have h2 : (2 : M) ∈ D.K := ofNat_mem D.K 2
  have hmem : D.π 2 ∈ D.valuationSubring := h ▸ ValuationSubring.mem_top _
  rw [mem_valuationSubring_iff, D.vv_π 2 h2 two_ne_zero, abs_two] at hmem
  norm_num at hmem

end SignedValuedData

variable {L : Language.{u, v}} {T : L.Theory} {E : Type w} [Field E]

/-- The `L`-substructure carried by a subset closed under the function symbols of `L`. -/
@[expose] def substructureOfClosed {M : Type w} [L.Structure M] (S : Set M)
    (h : ∀ {n} (f : L.Functions n) (x : Fin n → M), (∀ i, x i ∈ S) → Structure.funMap f x ∈ S) :
    L.Substructure M where
  carrier := S
  fun_mem f x hx := h f x hx

/-- The `L_exp`-structure on a subset `S` closed under the function symbols of `L` and under two
maps `ex`, `lo`: the `L`-structure is induced, and `exp`, `log` are restricted. -/
@[instance_reducible, expose]
def expStructureOn {M : Type w} [L.Structure M] (S : Set M)
    (h : ∀ {n} (f : L.Functions n) (x : Fin n → M), (∀ i, x i ∈ S) → Structure.funMap f x ∈ S)
    (ex lo : M → M) (hex : ∀ x ∈ S, ex x ∈ S) (hlo : ∀ x ∈ S, lo x ∈ S) :
    (Lexp L).Structure S where
  funMap {n} f x := match n, f, x with
    | _, Sum.inl f, x => ⟨Structure.funMap f (fun i => (x i : M)), h f _ (fun i => (x i).2)⟩
    | _, Sum.inr ExpLogFunctions.exp, x => ⟨ex (x 0), hex _ (x 0).2⟩
    | _, Sum.inr ExpLogFunctions.log, x => ⟨lo (x 0), hlo _ (x 0).2⟩
  RelMap {n} r x := match n, r, x with
    | _, Sum.inl r, x => Structure.RelMap r (fun i => (x i : M))
    | _, Sum.inr r, _ => r.elim

/-- Definition 2.11: a model of `TKVF`, presented through its data.

The field structure of `M` is the one that the terms `hT.terms` induce, and the order topology is
used for T-convexity. -/
structure TKVFModel (hT : Hypogenous T E) {Texp : (Lexp L).Theory}
    (hexp : Epigenous T Texp hT.terms) (M : Type w) [Field M] [LinearOrder M]
    [IsStrictOrderedRing M] [TopologicalSpace M] [OrderTopology M] [L.Structure M]
    extends SignedValuedData M where
  models_T : M ⊨ T
  interprets_terms : InterpretsOrderedFieldTerms (A := M) hT.terms
  /-- (Ax. 1) `K` is closed under the function symbols of `L_T`. -/
  K_closed : ∀ {n} (f : L.Functions n) (x : Fin n → M), (∀ i, x i ∈ K) →
    Structure.funMap f x ∈ K
  /-- The interpretation of `exp` on `VF`. -/
  exp : M → M
  /-- The interpretation of `log` on `VF`. -/
  log : M → M
  /-- (Ax. 1) `exp` and `log` vanish outside `K`. -/
  exp_of_not_mem : ∀ x, x ∉ K → exp x = 0
  log_of_not_mem : ∀ x, x ∉ K → log x = 0
  exp_mem : ∀ x ∈ K, exp x ∈ K
  log_mem : ∀ x ∈ K, log x ∈ K
  /-- (Ax. 1) `K`, with the induced `L_T`-structure and `exp`, `log`, is a model of `T_exp`. -/
  K_models : @Theory.Model (Lexp L) (K : Set M)
    (expStructureOn (K : Set M) K_closed exp log exp_mem log_mem) Texp
  /-- (Ax. 2) The valuation ring of the signed valuation is T-convex. -/
  tconvex : IsTConvex L toSignedValuedData.valuationSubring
  /-- (Ax. 4) The power scheme: `π(c ^ r) = π(c) ^ r` for `c ∈ K⁺` and `r ∈ E`. -/
  power_scheme : ∀ (e : E) (c y z : M), c ∈ K → 0 < c → (hT.graph e).Realize ![c, y] →
    (hT.graph e).Realize ![π c, z] → π y = z

end PseudoExp.Section2
