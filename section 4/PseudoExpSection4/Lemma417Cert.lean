module

public import PseudoExpSection4.ChainFam

/-!
# Certificates for Lemma 4.17

A certificate for a bijection `f` on a set `A_d` at a parameter `d`: finitely many families of
pieces and chains in families, valid at `d` (the pieces partition `A_d` and on each piece the chain
is a chain of relatively unary bijections with composite `f`).

* `Cert.tkDef_valid`: the parameters at which a definable certificate is valid form a definable
  set.
* `Cert.ofData`, `Cert.toData`: the data of Lemma 4.17 over `S ∪ range d` give a certificate
  valid at `d`, and a certificate valid at a point of `S` gives the data over `S`.
* `RUChainV.snoc`, `RUChainV.ofClosure`: appending a step; passing from `tkClosure P` to `P`.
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

variable {D : TKVFModel hT hexp M} {S : Set M}

/-! ### Chains: appending a step, and the base -/

theorem RUChainV.snoc {n m m' m'' : ℕ} {A : Set (Fin (n + m) → M)} {B : Set (Fin (n + m') → M)}
    {C : Set (Fin (n + m'') → M)} {G : (Fin (n + m) → M) → (Fin (n + m') → M)}
    {i : Fin n} {G' : (Fin (n + m') → M) → (Fin (n + m'') → M)}
    (hch : RUChainV D S n m m' A B G) (hG' : D.RelUnaryV S i B C G') :
    RUChainV D S n m m'' A C (G' ∘ G) := by
  induction hch with
  | nil A =>
    have := RUChainV.cons hG' (RUChainV.nil (D := D) (S := S) (n := n) C)
    exact this
  | cons hG _ ih =>
    have := RUChainV.cons hG (ih hG')
    exact this

theorem RelUnaryV.ofClosure {P : Set M} {n m m' : ℕ} {i : Fin n} {A : Set (Fin (n + m) → M)}
    {B : Set (Fin (n + m') → M)} {G : (Fin (n + m) → M) → (Fin (n + m') → M)}
    (h : D.RelUnaryV (tkClosure D P) i A B G) : D.RelUnaryV P i A B G :=
  ⟨tkDef_of_tkClosure h.defA, tkDef_of_tkClosure h.defB, h.tailA, h.tailB,
    tkDef_of_tkClosure h.tkFunV, h.bij, h.unary⟩

theorem RUChainV.ofClosure {P : Set M} {n m m' : ℕ} {A : Set (Fin (n + m) → M)}
    {B : Set (Fin (n + m') → M)} {G : (Fin (n + m) → M) → (Fin (n + m') → M)}
    (hch : RUChainV D (tkClosure D P) n m m' A B G) : RUChainV D P n m m' A B G := by
  induction hch with
  | nil A => exact RUChainV.nil A
  | cons hG _ ih => exact RUChainV.cons hG.ofClosure ih

theorem RUChainV.congr_base {P Q : Set M} (e : P = Q) {n m m' : ℕ} {A : Set (Fin (n + m) → M)}
    {B : Set (Fin (n + m') → M)} {G : (Fin (n + m) → M) → (Fin (n + m') → M)}
    (hch : RUChainV D P n m m' A B G) : RUChainV D Q n m m' A B G := e ▸ hch

/-! ### Certificates -/

/-- A certificate: families of pieces and chains in families. -/
structure Cert (M : Type u) (k n m m' : ℕ) where
  r : ℕ
  Q : Fin r → Set (Fin k ⊕ Fin (n + m) → M)
  ch : Fin r → FChain M k n m m'

namespace Cert

variable {k n m m' : ℕ}

variable (D) in
/-- The families of the certificate are definable over `S`. -/
def Def (S : Set M) (c : Cert M k n m m') : Prop :=
  ∀ t, D.TKDef S (c.Q t) ∧ (c.ch t).Def D S

variable (D) in
/-- At the parameter `d`, the certificate is valid for `f` on `Ad`. -/
def Valid (c : Cert M k n m m') (d : Fin k → M) (Ad : Set (Fin (n + m) → M))
    (f : (Fin (n + m) → M) → (Fin (n + m') → M)) : Prop :=
  Pairwise (fun s t => Disjoint (fib (c.Q s) d) (fib (c.Q t) d)) ∧
    (⋃ t, fib (c.Q t) d) = Ad ∧
    ∀ t, (c.ch t).Valid D d (fib (c.Q t) d) ∧ ∀ x ∈ fib (c.Q t) d, (c.ch t).comp d x = f x

/-- **The parameters at which a definable certificate is valid form a definable set.** -/
theorem tkDef_valid (c : Cert M k n m m') (hc : c.Def D S)
    {Afam : Set (Fin k ⊕ Fin (n + m) → M)} (hA : D.TKDef S Afam)
    {f : (Fin (n + m) → M) → (Fin (n + m') → M)} (hf : D.TKFunV S f) :
    D.TKDef S {d | c.Valid D d (fib Afam d) f} := by
  classical
  -- disjointness
  have hdis : D.TKDef S {d : Fin k → M |
      Pairwise (fun s t => Disjoint (fib (c.Q s) d) (fib (c.Q t) d))} := by
    have h1 : ∀ s t : Fin c.r, D.TKDef S {d : Fin k → M | s ≠ t →
        ∀ x : Fin (n + m) → M, ¬ (Sum.elim d x ∈ c.Q s ∧ Sum.elim d x ∈ c.Q t)} := by
      intro s t
      by_cases hst : s = t
      · exact tkDef_univ.congr (by ext; simp [hst])
      · have := tkDef_forall (D := D) (P := S)
          (R := fun (d : Fin k → M) (x : Fin (n + m) → M) =>
            ¬ (Sum.elim d x ∈ c.Q s ∧ Sum.elim d x ∈ c.Q t))
          (((hc s).1.inter (hc t).1).compl.congr (by
            ext v; simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
              Sum.elim_comp_inl_inr]))
        exact this.congr (by ext; simp [hst])
    refine (tkDef_iInter fun s => tkDef_iInter fun t => h1 s t).congr ?_
    ext d
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Pairwise, Function.onFun,
      Set.disjoint_left, fib]
    constructor
    · intro h s t hst x hx hx'
      exact h s t hst x ⟨hx, hx'⟩
    · intro h s t hst x hx
      exact h hst hx.1 hx.2
  -- the union
  have hun : D.TKDef S {d : Fin k → M | (⋃ t, fib (c.Q t) d) = fib Afam d} := by
    have hU : D.TKDef S (⋃ t, c.Q t) := tkDef_iUnion_fin fun t => (hc t).1
    have := tkDef_forall (D := D) (P := S)
      (R := fun (d : Fin k → M) (x : Fin (n + m) → M) =>
        Sum.elim d x ∈ (⋃ t, c.Q t) ↔ Sum.elim d x ∈ Afam)
      (((hU.imp hA).inter (hA.imp hU)).congr (by
        ext v; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Sum.elim_comp_inl_inr]
        exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩))
    refine this.congr ?_
    ext d
    simp only [Set.mem_ofPred_eq, Set.ext_iff, Set.mem_iUnion, fib]
  -- the chains
  have hch : ∀ t, D.TKDef S {d : Fin k → M | (c.ch t).Valid D d (fib (c.Q t) d) ∧
      ∀ x ∈ fib (c.Q t) d, (c.ch t).comp d x = f x} := by
    intro t
    have hcomp := FChain.jdef_comp (c.ch t) (hc t).2
    have := tkDef_forall (D := D) (P := S)
      (R := fun (d : Fin k → M) (x : Fin (n + m) → M) =>
        Sum.elim d x ∈ c.Q t → (c.ch t).comp d x = f x)
      (((hc t).1.imp (tkDef_eqV hcomp ((tkFunV_comp_map (D := D) (P := S) Sum.inr).comp hf))).congr
        (by ext v; simp only [Set.mem_ofPred_eq, Sum.elim_comp_inl_inr]; rfl))
    exact ((FChain.tkDef_valid (c.ch t) (hc t).2 (hc t).1).inter this).congr
      (by ext d; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, fib])
  refine (hdis.inter (hun.inter (tkDef_iInter hch))).congr ?_
  ext d
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rfl

/-- **The data of Lemma 4.17 over `S ∪ range d` give a certificate valid at `d`.** -/
theorem ofData (hS0 : (0 : M) ∈ S) (d : Fin k → M) {Ad : Set (Fin (n + m) → M)}
    {f : (Fin (n + m) → M) → (Fin (n + m') → M)} {r : ℕ}
    (P : Fin r → Set (Fin (n + m) → M)) (hP : ∀ t, D.TKDef (S ∪ Set.range d) (P t))
    (hdisj : Pairwise (fun s t => Disjoint (P s) (P t))) (hU : (⋃ t, P t) = Ad)
    (hch : ∀ t, ∃ G, RUChainV D (S ∪ Set.range d) n m m' (P t) (f '' P t) G ∧
      Set.EqOn G f (P t)) :
    ∃ c : Cert M k n m m', c.Def D S ∧ c.Valid D d Ad f := by
  choose Q hQ hQd using fun t => exists_family_of_tkDef d (hP t)
  choose G hG hGf using hch
  choose ch hchD hchV hchc using fun t => FChain.ofRUChain (k := k) hS0 d (hG t)
  refine ⟨⟨r, Q, ch⟩, fun t => ⟨hQ t, hchD t⟩, ?_, ?_, fun t => ⟨?_, fun x hx => ?_⟩⟩
  · intro s t hst; simp only [hQd]; exact hdisj hst
  · simp only [hQd]; exact hU
  · simp only [hQd]; exact hchV t
  · simp only [hQd] at hx; rw [hchc t x hx, hGf t hx]

/-- **A certificate valid at a point of `S` gives the data of Lemma 4.17 over `S`.** -/
theorem toData (c : Cert M k n m m') (hc : c.Def D S) {d : Fin k → M} (hdS : ∀ i, d i ∈ S)
    {Ad : Set (Fin (n + m) → M)} (hKA : D.KTail Ad)
    {f : (Fin (n + m) → M) → (Fin (n + m') → M)} (hv : c.Valid D d Ad f) :
    (∀ t, D.TKDef S (fib (c.Q t) d)) ∧
      Pairwise (fun s t => Disjoint (fib (c.Q s) d) (fib (c.Q t) d)) ∧
      (⋃ t, fib (c.Q t) d) = Ad ∧
      ∀ t, ∃ G, RUChainV D S n m m' (fib (c.Q t) d) (f '' fib (c.Q t) d) G ∧
        Set.EqOn G f (fib (c.Q t) d) := by
  have hSd : S ∪ Set.range d = S := Set.union_eq_left.mpr (by rintro _ ⟨i, rfl⟩; exact hdS i)
  have hQd : ∀ t, D.TKDef S (fib (c.Q t) d) := fun t => by
    have := ((tkFunV_elim_const (S := S) d).preimage ((hc t).1.mono Set.subset_union_left))
    rw [hSd] at this
    exact this
  have hsub : ∀ t, fib (c.Q t) d ⊆ Ad := fun t => hv.2.1 ▸ Set.subset_iUnion (fun t => fib (c.Q t) d) t
  refine ⟨hQd, hv.1, hv.2.1, fun t => ⟨(c.ch t).comp d, ?_, fun x hx => (hv.2.2 t).2 x hx⟩⟩
  have hch := FChain.toRUChain d (c.ch t) (hc t).2 ((hQd t).mono Set.subset_union_left)
    (fun a z hz => hKA a z (hsub t hz)) (hv.2.2 t).1
  have himg : (c.ch t).comp d '' fib (c.Q t) d = f '' fib (c.Q t) d :=
    Set.image_congr fun x hx => (hv.2.2 t).2 x hx
  rw [himg] at hch
  exact hch.congr_base hSd

end Cert

end TKVFModel

end PseudoExp.Section2
