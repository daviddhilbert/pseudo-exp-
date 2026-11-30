module

public import PseudoExpSection1.LanguageAn
public import Mathlib.Algebra.Field.MinimalAxioms

/-!
# Models of `T` are ordered fields

Every model of `T = TanD`, the universal part of `Th(ℝ_an^D)`, is an ordered field through the
terms `termsD` (`hasOrderedFieldStructure_TanD`): the ordered-field axioms are universal
`L_an^D`-sentences true in `ℝ`, so they belong to `T`. No cited result is used.

In a model with a given ordered field structure interpreting `termsD`, the symbols `+` and `-` of
`L_an^D` are the field operations (`funMap_add_eq`, `funMap_neg_eq`); the terms `termsD` name
`x - y`, not `x + y`, so this needs two axioms of `T`. The roots `ⁿ√` are positive roots of
positive elements (`root_spec`, `exists_pos_root`, in `ModelPowers`).
-/

@[expose] public section

noncomputable section

set_option linter.style.haveILetI false

namespace PseudoExp.Section1

open FirstOrder FirstOrder.Language GeneralizedEuler.Section2

/-! ### Building quantifier-free formulas -/

/-- The `i`-th bound variable. -/
abbrev xv {n : ℕ} (i : Fin n) : LanD.Term (Empty ⊕ Fin n) := Term.var (Sum.inr i)

/-- The atomic formula `t ≤ s`. -/
abbrev fle {n : ℕ} (t s : LanD.Term (Empty ⊕ Fin n)) : LanD.BoundedFormula Empty n :=
  Relations.boundedFormula₂ (L := LanD) AnRel.le t s

/-- Proves that a formula built from `=`, `≤`, `⟹`, `∼`, `⊓` and `⊥` is quantifier-free. -/
macro "qf_tac" : tactic =>
  `(tactic| repeat (first
    | exact BoundedFormula.IsQF.falsum
    | exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | exact (BoundedFormula.IsAtomic.rel _ _).isQF
    | apply BoundedFormula.IsQF.inf
    | apply BoundedFormula.IsQF.imp
    | apply BoundedFormula.IsQF.not))

variable {N : Type*} [LanD.Structure N]

/-- Transfer from `ℝ` to a model of `T` of a quantifier-free formula holding for all tuples. -/
theorem transfer_TanD [h : N ⊨ TanD] {n : ℕ} (φ : LanD.BoundedFormula Empty n) (hφ : φ.IsQF)
    (hR : ∀ (v : Empty → ℝ) (xs : Fin n → ℝ), φ.Realize v xs) (xs : Fin n → N) :
    φ.Realize (Empty.elim : Empty → N) xs :=
  realize_of_univTheory (M := ℝ) (hN := h) φ hφ hR _ xs

/-! ### The operations of a model -/

namespace ModelOps

variable (N)

/-- `0` in an `L_an^D`-structure. -/
abbrev zero : N := Structure.funMap (L := LanD) AnFunc.zero (Fin.elim0 : Fin 0 → N)
/-- `1` in an `L_an^D`-structure. -/
abbrev one : N := Structure.funMap (L := LanD) AnFunc.one (Fin.elim0 : Fin 0 → N)

variable {N}

/-- `-a` in an `L_an^D`-structure. -/
abbrev neg (a : N) : N := Structure.funMap (L := LanD) AnFunc.neg ![a]
/-- `a⁻¹` in an `L_an^D`-structure. -/
abbrev inv (a : N) : N := Structure.funMap (L := LanD) AnFunc.inv ![a]
/-- `a + b` in an `L_an^D`-structure. -/
abbrev add (a b : N) : N := Structure.funMap (L := LanD) AnFunc.add ![a, b]
/-- `a · b` in an `L_an^D`-structure. -/
abbrev mul (a b : N) : N := Structure.funMap (L := LanD) AnFunc.mul ![a, b]
/-- `a ≤ b` in an `L_an^D`-structure. -/
abbrev le (a b : N) : Prop := Structure.RelMap (L := LanD) AnRel.le ![a, b]

end ModelOps

open ModelOps

section Axioms

variable [N ⊨ TanD]

theorem tr_add_assoc (a b c : N) : add (add a b) c = add a (add b c) := by
  have h := transfer_TanD (N := N)
    ((tAdd (tAdd (xv 0) (xv 1)) (xv 2)) =' (tAdd (xv 0) (tAdd (xv 1) (xv 2))))
    (by qf_tac) (fun _ ys => by simp; ring) ![a, b, c]
  simpa using h

theorem tr_zero_add (a : N) : add (zero N) a = a := by
  have h := transfer_TanD (N := N) ((tAdd tZero (xv 0)) =' (xv 0 : LanD.Term (Empty ⊕ Fin 1)))
    (by qf_tac) (fun _ ys => by simp) ![a]
  simpa using h

theorem tr_add_zero (a : N) : add a (zero N) = a := by
  have h := transfer_TanD (N := N) ((tAdd (xv 0) tZero) =' (xv 0 : LanD.Term (Empty ⊕ Fin 1)))
    (by qf_tac) (fun _ ys => by simp) ![a]
  simpa using h

theorem tr_add_comm (a b : N) : add a b = add b a := by
  have h := transfer_TanD (N := N)
    ((tAdd (xv 0) (xv 1)) =' (tAdd (xv 1) (xv 0) : LanD.Term (Empty ⊕ Fin 2)))
    (by qf_tac) (fun _ ys => by simp; ring) ![a, b]
  simpa using h

theorem tr_neg_add_cancel (a : N) : add (neg a) a = zero N := by
  have h := transfer_TanD (N := N)
    ((tAdd (tNeg (xv 0)) (xv 0)) =' (tZero : LanD.Term (Empty ⊕ Fin 1)))
    (by qf_tac) (fun _ ys => by simp) ![a]
  simpa using h

theorem tr_neg_neg (a : N) : neg (neg a) = a := by
  have h := transfer_TanD (N := N) ((tNeg (tNeg (xv 0))) =' (xv 0 : LanD.Term (Empty ⊕ Fin 1)))
    (by qf_tac) (fun _ ys => by simp) ![a]
  simpa using h

theorem tr_mul_assoc (a b c : N) : mul (mul a b) c = mul a (mul b c) := by
  have h := transfer_TanD (N := N)
    ((tMul (tMul (xv 0) (xv 1)) (xv 2)) =' (tMul (xv 0) (tMul (xv 1) (xv 2))))
    (by qf_tac) (fun _ ys => by simp; ring) ![a, b, c]
  simpa using h

theorem tr_one_mul (a : N) : mul (one N) a = a := by
  have h := transfer_TanD (N := N) ((tMul tOne (xv 0)) =' (xv 0 : LanD.Term (Empty ⊕ Fin 1)))
    (by qf_tac) (fun _ ys => by simp) ![a]
  simpa using h

theorem tr_mul_one (a : N) : mul a (one N) = a := by
  have h := transfer_TanD (N := N) ((tMul (xv 0) tOne) =' (xv 0 : LanD.Term (Empty ⊕ Fin 1)))
    (by qf_tac) (fun _ ys => by simp) ![a]
  simpa using h

theorem tr_mul_comm (a b : N) : mul a b = mul b a := by
  have h := transfer_TanD (N := N)
    ((tMul (xv 0) (xv 1)) =' (tMul (xv 1) (xv 0) : LanD.Term (Empty ⊕ Fin 2)))
    (by qf_tac) (fun _ ys => by simp; ring) ![a, b]
  simpa using h

theorem tr_left_distrib (a b c : N) : mul a (add b c) = add (mul a b) (mul a c) := by
  have h := transfer_TanD (N := N)
    ((tMul (xv 0) (tAdd (xv 1) (xv 2))) =' (tAdd (tMul (xv 0) (xv 1)) (tMul (xv 0) (xv 2))))
    (by qf_tac) (fun _ ys => by simp; ring) ![a, b, c]
  simpa using h

theorem tr_right_distrib (a b c : N) : mul (add a b) c = add (mul a c) (mul b c) := by
  have h := transfer_TanD (N := N)
    ((tMul (tAdd (xv 0) (xv 1)) (xv 2)) =' (tAdd (tMul (xv 0) (xv 2)) (tMul (xv 1) (xv 2))))
    (by qf_tac) (fun _ ys => by simp; ring) ![a, b, c]
  simpa using h

theorem tr_zero_mul (a : N) : mul (zero N) a = zero N := by
  have h := transfer_TanD (N := N) ((tMul tZero (xv 0)) =' (tZero : LanD.Term (Empty ⊕ Fin 1)))
    (by qf_tac) (fun _ ys => by simp) ![a]
  simpa using h

theorem tr_mul_zero (a : N) : mul a (zero N) = zero N := by
  have h := transfer_TanD (N := N) ((tMul (xv 0) tZero) =' (tZero : LanD.Term (Empty ⊕ Fin 1)))
    (by qf_tac) (fun _ ys => by simp) ![a]
  simpa using h

theorem tr_zero_ne_one : zero N ≠ one N := by
  have h := transfer_TanD (N := N) (∼((tZero : LanD.Term (Empty ⊕ Fin 0)) =' tOne)) (by qf_tac)
    (fun _ ys => by simp) Fin.elim0
  simpa using h

theorem tr_mul_inv_cancel (a : N) (ha : a ≠ zero N) : mul a (inv a) = one N := by
  have h := transfer_TanD (N := N)
    ((∼((xv 0 : LanD.Term (Empty ⊕ Fin 1)) =' tZero)) ⟹ ((tMul (xv 0) (tInv (xv 0))) =' tOne))
    (by qf_tac) (fun _ ys => by simp; intro h; field_simp) ![a]
  simp at h
  exact h ha

theorem tr_inv_zero : inv (zero N) = zero N := by
  have h := transfer_TanD (N := N) ((tInv (tZero : LanD.Term (Empty ⊕ Fin 0))) =' tZero)
    (by qf_tac) (fun _ ys => by simp) Fin.elim0
  simpa using h

theorem tr_le_refl (a : N) : le a a := by
  have h := transfer_TanD (N := N) (fle (xv 0) (xv 0 : LanD.Term (Empty ⊕ Fin 1)))
    (by qf_tac) (fun _ ys => by simp) ![a]
  simpa using h

theorem tr_le_trans (a b c : N) (h₁ : le a b) (h₂ : le b c) : le a c := by
  have h := transfer_TanD (N := N)
    ((fle (xv 0) (xv 1)) ⟹ ((fle (xv 1) (xv 2)) ⟹ (fle (xv 0) (xv 2))))
    (by qf_tac) (fun _ ys => by simp; intro h h'; linarith) ![a, b, c]
  simp at h
  exact h h₁ h₂

theorem tr_le_antisymm (a b : N) (h₁ : le a b) (h₂ : le b a) : a = b := by
  have h := transfer_TanD (N := N)
    ((fle (xv 0) (xv 1)) ⟹ ((fle (xv 1) (xv 0)) ⟹ ((xv 0) =' (xv 1))))
    (by qf_tac) (fun _ ys => by simp; intro h h'; linarith) ![a, b]
  simp at h
  exact h h₁ h₂

theorem tr_le_total (a b : N) : le a b ∨ le b a := by
  have h := transfer_TanD (N := N) ((∼(fle (xv 0) (xv 1))) ⟹ (fle (xv 1) (xv 0)))
    (by qf_tac) (fun _ ys => by simp; intro h; linarith) ![a, b]
  simp at h
  by_cases hab : le a b
  · exact Or.inl hab
  · exact Or.inr (h hab)

theorem tr_add_le_add_left (a b c : N) (h₁ : le a b) : le (add c a) (add c b) := by
  have h := transfer_TanD (N := N)
    ((fle (xv 0) (xv 1)) ⟹ (fle (tAdd (xv 2) (xv 0)) (tAdd (xv 2) (xv 1))))
    (by qf_tac) (fun _ ys => by simp) ![a, b, c]
  simp at h
  exact h h₁

theorem tr_zero_le_one : le (zero N) (one N) := by
  have h := transfer_TanD (N := N) (fle (tZero : LanD.Term (Empty ⊕ Fin 0)) tOne)
    (by qf_tac) (fun _ ys => by simp) Fin.elim0
  simpa using h

theorem tr_mul_pos (a b : N) (ha : ¬ le a (zero N)) (hb : ¬ le b (zero N)) :
    ¬ le (mul a b) (zero N) := by
  have h := transfer_TanD (N := N)
    ((∼(fle (xv 0) tZero)) ⟹ ((∼(fle (xv 1) tZero)) ⟹ (∼(fle (tMul (xv 0) (xv 1)) tZero))))
    (by qf_tac) (fun _ ys => by simp; intro h h'; positivity) ![a, b]
  simp at h
  exact h ha hb

end Axioms

/-! ### The ordered field of a model -/

variable (N) [N ⊨ TanD]

/-- The field structure of a model of `T`, given by the symbols of `L_an^D`. -/
@[instance_reducible] def modelField : Field N :=
  letI : Zero N := ⟨zero N⟩
  letI : One N := ⟨one N⟩
  letI : Add N := ⟨add⟩
  letI : Neg N := ⟨neg⟩
  letI : Mul N := ⟨mul⟩
  letI : Inv N := ⟨inv⟩
  Field.ofMinimalAxioms N tr_add_assoc tr_zero_add tr_neg_add_cancel tr_mul_assoc tr_mul_comm
    tr_one_mul tr_mul_inv_cancel tr_inv_zero tr_left_distrib ⟨zero N, one N, tr_zero_ne_one⟩

/-- The order of a model of `T`, given by the symbol `≤` of `L_an^D`. -/
@[instance_reducible] def modelLinearOrder : LinearOrder N where
  le := le
  le_refl := tr_le_refl
  le_trans := tr_le_trans
  le_antisymm := tr_le_antisymm
  le_total := tr_le_total
  toDecidableLE := Classical.decRel _

theorem modelIsStrictOrderedRing :
    letI := modelField N
    letI := modelLinearOrder N
    IsStrictOrderedRing N := by
  let _ := modelField N
  let _ := modelLinearOrder N
  haveI : IsOrderedAddMonoid N :=
    { add_le_add_left := fun a b h c => by
        have := tr_add_le_add_left a b c h
        change le (add a c) (add b c)
        rwa [tr_add_comm a c, tr_add_comm b c]
      add_le_add_right := fun a b h c => tr_add_le_add_left a b c h }
  haveI : ZeroLEOneClass N := ⟨tr_zero_le_one⟩
  exact IsStrictOrderedRing.of_mul_pos fun a b ha hb => by
    have ha' : ¬ le a (zero N) := not_le.mpr ha
    have hb' : ¬ le b (zero N) := not_le.mpr hb
    exact not_le.mp (tr_mul_pos a b ha' hb')

theorem modelInterprets :
    letI := modelField N
    letI := modelLinearOrder N
    InterpretsOrderedFieldTerms (A := N) termsD := by
  letI := modelField N
  letI := modelLinearOrder N
  refine
    { zero := ?_
      sub := fun x => ?_
      mul := fun x => ?_
      inv := fun x => ?_
      one := ?_
      le := fun x => ?_ }
  · simp only [termsD, realize_tZero]; rfl
  · simp only [termsD, realize_tAdd, realize_tNeg, Term.realize_var]; rfl
  · simp only [termsD, realize_tMul, Term.realize_var]; rfl
  · simp only [termsD, realize_tInv, Term.realize_var]; rfl
  · simp only [termsD, realize_tOne]; rfl
  · show Structure.RelMap (L := LanD) AnRel.le x ↔ Structure.RelMap (L := LanD) AnRel.le ![x 0, x 1]
    have hx : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
    rw [hx]

/-- **Every model of `T` is an ordered field through `termsD`.** -/
theorem hasOrderedFieldStructure_TanD : PseudoExp.Section2.HasOrderedFieldStructure termsD N :=
  ⟨modelField N, modelLinearOrder N, modelIsStrictOrderedRing N, modelInterprets N⟩

end PseudoExp.Section1
