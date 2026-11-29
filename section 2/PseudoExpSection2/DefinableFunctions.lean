module

public import PseudoExpSection2.Completeness

/-!
# Corollary 2.15 with parameters

Corollary 2.15: in `TKVF`, every `A`-definable function is given piecewise by `L_TK(A)`-terms.
The parameter-free form for `TKVF` is `terms_cover_TKVF` (`Completeness`). Here the parameters are
a finite tuple `a` from a model `M`, which covers every `A`-definable function. For a formula
`φ(x, z, y)` such that `φ(x, a, y)` defines a function `f` on `M`, there are finitely many
`L_TK`-terms `t(x, z)` such that for every `x`, `f(x) = t(x, a)` for one of them
(`terms_cover_params_TKVF`).

The proof makes `φ` total in every model, by sending the points without a unique output to a fixed
closed term (`totalize`). It then applies the parameter-free form and specializes `z` to `a`.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u

section Syntax

variable {L : Language.{u, u}}

/-- The formula `∀ y', φ(x, y') → y' = y`. -/
noncomputable def uniqOutput {n : ℕ} (φ : L.Formula (Option (Fin n))) :
    L.Formula (Option (Fin n)) :=
  ((φ.relabel (fun o => o.elim (Sum.inr 0) (fun i => Sum.inl (some i)) :
      Option (Fin n) → Option (Fin n) ⊕ Fin 1)).imp
    ((Term.var (Sum.inr 0)).equal (Term.var (Sum.inl none)))).iAlls (Fin 1)

theorem realize_uniqOutput {M : Type*} [L.Structure M] {n : ℕ} (φ : L.Formula (Option (Fin n)))
    (x : Fin n → M) (y : M) :
    (uniqOutput φ).Realize (fun o => o.elim y x) ↔
      ∀ y' : M, φ.Realize (fun o => o.elim y' x) → y' = y := by
  rw [uniqOutput, Formula.realize_iAlls]
  have h : ∀ i : Fin 1 → M,
      (Sum.elim (fun o : Option (Fin n) => o.elim y x) i ∘
        fun o : Option (Fin n) => o.elim (Sum.inr 0) (fun j => Sum.inl (some j))) =
        fun o => o.elim (i 0) x := by
    intro i
    funext o
    rcases o with _ | j <;> rfl
  simp only [Formula.realize_imp, Formula.realize_relabel, Formula.realize_equal, Term.realize_var,
    h, Sum.elim_inr, Sum.elim_inl, Option.elim_none]
  constructor
  · intro hall y' hy'
    exact hall (fun _ => y') hy'
  · intro hall i hi
    exact hall (i 0) hi

/-- `φ` made total: the unique output where there is one, the value of `c` elsewhere. -/
noncomputable def totalize {n : ℕ} (φ : L.Formula (Option (Fin n))) (c : L.Term Empty) :
    L.Formula (Option (Fin n)) :=
  (φ ⊓ uniqOutput φ) ⊔
    (((existsOutput (φ ⊓ uniqOutput φ)).relabel some).not ⊓
      (Term.var none).equal (c.relabel Empty.elim))

theorem realize_totalize {M : Type*} [L.Structure M] {n : ℕ} (φ : L.Formula (Option (Fin n)))
    (c : L.Term Empty) (x : Fin n → M) (y : M) :
    (totalize φ c).Realize (fun o => o.elim y x) ↔
      (φ.Realize (fun o => o.elim y x) ∧ ∀ y' : M, φ.Realize (fun o => o.elim y' x) → y' = y) ∨
      ((¬ ∃ y₀ : M, φ.Realize (fun o => o.elim y₀ x) ∧
          ∀ y' : M, φ.Realize (fun o => o.elim y' x) → y' = y₀) ∧
        y = c.realize (Empty.elim : Empty → M)) := by
  have hx : ((fun o : Option (Fin n) => o.elim y x) ∘ some) = x := rfl
  have hc : ((fun o : Option (Fin n) => o.elim y x) ∘ (Empty.elim : Empty → Option (Fin n))) =
      (Empty.elim : Empty → M) := funext fun e => e.elim
  simp only [totalize, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
    Formula.realize_relabel, hx, realize_existsOutput, realize_uniqOutput, Formula.realize_equal,
    Term.realize_var, Term.realize_relabel, hc, Option.elim_none]

theorem totalize_total {M : Type*} [L.Structure M] {n : ℕ} (φ : L.Formula (Option (Fin n)))
    (c : L.Term Empty) (x : Fin n → M) :
    ∃ y : M, (totalize φ c).Realize (fun o => o.elim y x) ∧
      ∀ y' : M, (totalize φ c).Realize (fun o => o.elim y' x) → y' = y := by
  by_cases h : ∃ y₀ : M, φ.Realize (fun o => o.elim y₀ x) ∧
      ∀ y' : M, φ.Realize (fun o => o.elim y' x) → y' = y₀
  · obtain ⟨y₀, hy₀, hu⟩ := h
    refine ⟨y₀, (realize_totalize φ c x y₀).mpr (Or.inl ⟨hy₀, hu⟩), fun y' hy' => ?_⟩
    rcases (realize_totalize φ c x y').mp hy' with ⟨hy', -⟩ | ⟨hno, -⟩
    · exact hu y' hy'
    · exact absurd ⟨y₀, hy₀, hu⟩ hno
  · refine ⟨c.realize (Empty.elim : Empty → M),
      (realize_totalize φ c x _).mpr (Or.inr ⟨h, rfl⟩), fun y' hy' => ?_⟩
    rcases (realize_totalize φ c x y').mp hy' with ⟨hy', hu⟩ | ⟨-, rfl⟩
    · exact absurd ⟨y', hy', hu⟩ h
    · rfl

end Syntax

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {Texp : (Lexp L).Theory}

/-- Corollary 2.15 with parameters: let `φ(x, a, y)` define a function `f` on a model `M` of
`TKVF`, with parameters `a` from `M`. Then there are finitely many `L_TK`-terms `t(x, z)` such that
for every `x`, `f(x) = t(x, a)` for one of them. Assumes the cited hypotheses of
`eliminatesQuantifiers_TKVF`. -/
theorem terms_cover_params_TKVF (hT : Hypogenous T E) (hexp : Epigenous T Texp hT.terms)
    {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    {M : Type u} [(LTK L).Structure M] [Nonempty M] (hM : M ⊨ TKVF hT Texp) {n k : ℕ}
    (φ : (LTK L).Formula (Option (Fin (n + k)))) (a : Fin k → M) (f : (Fin n → M) → M)
    (hf : ∀ x, φ.Realize (fun o => o.elim (f x) (Fin.append x a)) ∧
      ∀ y, φ.Realize (fun o => o.elim y (Fin.append x a)) → y = f x) :
    ∃ ts : Finset ((LTK L).Term (Fin (n + k))),
      ∀ x : Fin n → M, ∃ t ∈ ts, f x = t.realize (Fin.append x a) := by
  let c : (LTK L).Term Empty := (LHom.sumInl : L →ᴸ LTK L).onTerm hT.terms.zero
  obtain ⟨ts, hts⟩ := terms_cover_TKVF hT hexp hTc hres hval (totalize φ c)
    (fun N z => totalize_total φ c z)
  have : M ⊨ TKVF hT Texp := hM
  refine ⟨ts, fun x => ?_⟩
  obtain ⟨t, ht, htφ⟩ := hts (Theory.ModelType.of (TKVF hT Texp) M) (Fin.append x a)
  refine ⟨t, ht, ?_⟩
  rcases (realize_totalize φ c _ _).mp htφ with ⟨htφ', -⟩ | ⟨hno, -⟩
  · exact ((hf x).2 _ htφ').symm
  · exact absurd ⟨f x, (hf x).1, (hf x).2⟩ hno

end PseudoExp.Section2
