module

public import PseudoExpSection1.HahnRV
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The restricted exponential on `ℝ((t^ℝ))`

`expRA` is the restricted analytic function `exp ↾ [-1, 1]` (`0` off the interval), a function
symbol of `L_an^D`. On `ℝ((t^ℝ))`, with an `L_an^D`-structure that is an elementary extension of
`ℝ_an^D` through the constant series, its interpretation `hE` is the restricted exponential of the
paper. Its properties are transferred from `ℝ` by elementarity:

* `hE_add`: `E(x + y) = E(x) E(y)` when `x`, `y`, `x + y ∈ [-1, 1]`;
* `abs_hE_sub_one_sub_le`: `|E(x) - 1 - x| ≤ x²` on `[-1, 1]`;
* `hE_pos`: `E(x) > 0` on `[-1, 1]`;
* `exists_hE_eq`: every `y ∈ [1/2, 2]` is `E(x)` for some `x ∈ [-1, 1]`;
* `hE_hC`: on the constants, `E` is the real exponential.
-/

@[expose] public section

noncomputable section

set_option linter.style.haveILetI false

namespace PseudoExp.Section1

open FirstOrder FirstOrder.Language GeneralizedEuler.Section2 PseudoExp.Section2 HahnSeries

/-! ### `exp ↾ [-1, 1]` is a restricted analytic function -/

theorem real_exp_eq_tsum (x : ℝ) : Real.exp x = ∑' n : ℕ, x ^ n / (n.factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

open Classical in
/-- `exp ↾ [-1, 1]`, extended by `0`. -/
def expRAFun (x : Fin 1 → ℝ) : ℝ := if x ∈ cube 1 then Real.exp (x 0) else 0

theorem isRestrictedAnalytic_expRAFun : IsRestrictedAnalytic expRAFun := by
  classical
  let e : (Fin 1 → ℕ) ≃ ℕ := Equiv.funUnique (Fin 1) ℕ
  refine ⟨fun α => 1 / ((α 0).factorial : ℝ), 2, by norm_num, ?_, fun x => ?_⟩
  · have hs := (e.summable_iff (f := fun n : ℕ => (2 : ℝ) ^ n / (n.factorial : ℝ))).mpr
      (Real.summable_pow_div_factorial 2)
    refine hs.congr (fun α => ?_)
    simp only [Function.comp_apply, e, Equiv.funUnique_apply, Fin.sum_univ_one]
    rw [abs_of_pos (by positivity)]
    simp only [Fin.default_eq_zero]
    rw [div_eq_mul_inv, one_div, mul_comm]
  · unfold expRAFun
    by_cases hx : x ∈ cube 1
    · rw [ite_eq_left hx, ite_eq_left hx, real_exp_eq_tsum,
        ← e.tsum_eq (fun n : ℕ => x 0 ^ n / (n.factorial : ℝ))]
      congr 1
      funext α
      simp only [e, Equiv.funUnique_apply, monomial, Fin.prod_univ_one, Fin.default_eq_zero]
      ring
    · rw [ite_eq_right hx, ite_eq_right hx]

/-- The restricted analytic function `exp ↾ [-1, 1]`. -/
def expRA : RestrictedAnalytic 1 := ⟨expRAFun, isRestrictedAnalytic_expRAFun⟩

theorem expRA_apply (x : ℝ) : expRA.1 ![x] = if |x| ≤ 1 then Real.exp x else 0 := by
  classical
  change expRAFun ![x] = _
  unfold expRAFun
  have : (![x] ∈ cube 1) ↔ |x| ≤ 1 := by
    simp [cube, Fin.forall_fin_one]
  by_cases hx : |x| ≤ 1
  · rw [ite_eq_left (this.mpr hx), ite_eq_left hx]; rfl
  · rw [ite_eq_right (fun h => hx (this.mp h)), ite_eq_right hx]

/-- The term `E(t)` of `L_an^D`. -/
def tE {α : Type*} (t : LanD.Term α) : LanD.Term α := Functions.apply₁ (L := LanD) (AnFunc.an expRA) t

@[simp] theorem realize_tE {α : Type*} {M : Type*} [LanD.Structure M] (v : α → M) (t : LanD.Term α) :
    (tE t).realize v = Structure.funMap (L := LanD) (AnFunc.an expRA) ![t.realize v] := by
  simp [tE]

/-! ### Transfer to `ℝ((t^ℝ))` -/

section Transfer

variable [LanD.Structure RealHahn] (e : ℝ ↪ₑ[LanD] RealHahn) (he : ∀ r, e r = hC r)
  (hF : InterpretsOrderedFieldTerms (A := RealHahn) termsD)

/-- The restricted exponential `E` of `ℝ((t^ℝ))`. -/
def hE (x : RealHahn) : RealHahn := Structure.funMap (L := LanD) (AnFunc.an expRA) ![x]

omit [LanD.Structure RealHahn] in
theorem models_TanD_hahn [LanD.Structure RealHahn] (e : ℝ ↪ₑ[LanD] RealHahn) : RealHahn ⊨ TanD :=
  ⟨fun φ hφ => (e.map_sentence φ).mp ((model_univTheory LanD ℝ).realize_of_mem φ hφ)⟩

include e hF in
/-- The order-field operations of `ℝ((t^ℝ))` read through the symbols of `L_an^D`. -/
theorem hahn_ops (a b : RealHahn) :
    Structure.funMap (L := LanD) AnFunc.add ![a, b] = a + b ∧
    Structure.funMap (L := LanD) AnFunc.mul ![a, b] = a * b ∧
    Structure.funMap (L := LanD) AnFunc.neg ![a] = -a ∧
    Structure.funMap (L := LanD) AnFunc.inv ![a] = a⁻¹ ∧
    Structure.funMap (L := LanD) AnFunc.zero (Fin.elim0 : Fin 0 → RealHahn) = 0 ∧
    Structure.funMap (L := LanD) AnFunc.one (Fin.elim0 : Fin 0 → RealHahn) = 1 ∧
    (Structure.RelMap (L := LanD) AnRel.le ![a, b] ↔ a ≤ b) := by
  haveI := models_TanD_hahn e
  exact ⟨funMap_add_eq hF a b, funMap_mul_eq hF a b, funMap_neg_eq hF a, funMap_inv_eq hF a,
    funMap_zero_eq hF, funMap_one_eq hF, funMap_le_iff hF a b⟩

include e in
/-- Transfer of a universal statement in `n` variables from `ℝ` to `ℝ((t^ℝ))`. -/
theorem transfer_alls {n : ℕ} (φ : LanD.BoundedFormula Empty n)
    (hR : ∀ xs : Fin n → ℝ, φ.Realize Empty.elim xs) (xs : Fin n → RealHahn) :
    φ.Realize Empty.elim xs := by
  have h0 : ∀ v : Empty → ℝ, (φ.alls : LanD.Formula Empty).Realize v := fun v => by
    rw [BoundedFormula.realize_alls]
    intro ys
    rw [show v = Empty.elim from Subsingleton.elim _ _]
    exact hR ys
  have h1 : ℝ ⊨ (φ.alls : LanD.Sentence) := by unfold Sentence.Realize; exact h0 _
  have h2 := (e.map_sentence _).mp h1
  have h3 : (φ.alls : LanD.Formula Empty).Realize (Empty.elim : Empty → RealHahn) := by
    unfold Sentence.Realize at h2
    convert h2
  rw [BoundedFormula.realize_alls] at h3
  exact h3 xs

/-- The interval condition `-1 ≤ x ≤ 1`. -/
def fUnit {n : ℕ} (t : LanD.Term (Empty ⊕ Fin n)) : LanD.BoundedFormula Empty n :=
  fle (tNeg tOne) t ⊓ fle t tOne

omit [LanD.Structure RealHahn] in
theorem realize_fUnit_real {n : ℕ} (t : LanD.Term (Empty ⊕ Fin n)) (xs : Fin n → ℝ) :
    (fUnit t).Realize Empty.elim xs ↔ |t.realize (Sum.elim Empty.elim xs)| ≤ 1 := by
  simp [fUnit, abs_le]

include e hF in
theorem realize_fUnit_hahn {n : ℕ} (t : LanD.Term (Empty ⊕ Fin n)) (xs : Fin n → RealHahn) :
    (fUnit t).Realize Empty.elim xs ↔ |t.realize (Sum.elim Empty.elim xs)| ≤ 1 := by
  obtain ⟨-, -, hneg, -, -, hone, hle⟩ := hahn_ops e hF 0 0
  have hle' : ∀ a b : RealHahn, Structure.RelMap (L := LanD) AnRel.le ![a, b] ↔ a ≤ b :=
    fun a b => (hahn_ops e hF a b).2.2.2.2.2.2
  have hneg' : ∀ a : RealHahn, Structure.funMap (L := LanD) AnFunc.neg ![a] = -a :=
    fun a => (hahn_ops e hF a a).2.2.1
  simp only [fUnit, BoundedFormula.realize_inf, BoundedFormula.realize_rel₂, realize_tNeg,
    realize_tOne, hone, hneg', hle', abs_le]

omit [LanD.Structure RealHahn] in
theorem expRA_eq_of_abs_le {x : ℝ} (hx : |x| ≤ 1) :
    Structure.funMap (L := LanD) (AnFunc.an expRA) ![x] = Real.exp x := by
  rw [funMap_an, expRA_apply, ite_eq_left hx]

include e hF in
/-- `E(x + y) = E(x) E(y)` for `x`, `y`, `x + y ∈ [-1, 1]`. -/
theorem hE_add {x y : RealHahn} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hxy : |x + y| ≤ 1) :
    hE (x + y) = hE x * hE y := by
  have h := transfer_alls e
    ((fUnit (xv 0) ⟹ (fUnit (xv 1) ⟹ (fUnit (tAdd (xv 0) (xv 1)) ⟹
      ((tE (tAdd (xv 0) (xv 1))) =' (tMul (tE (xv 0)) (tE (xv 1))))))) :
      LanD.BoundedFormula Empty 2)
    (fun ys => by
      simp only [BoundedFormula.realize_imp, realize_fUnit_real, BoundedFormula.realize_bdEqual,
        realize_tE, realize_tAdd, realize_tMul, Term.realize_var, Sum.elim_inr, funMap_add,
        funMap_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      intro h0 h1 h01
      rw [expRA_eq_of_abs_le h01, expRA_eq_of_abs_le h0, expRA_eq_of_abs_le h1, Real.exp_add])
    ![x, y]
  have hadd : ∀ a b : RealHahn, Structure.funMap (L := LanD) AnFunc.add ![a, b] = a + b :=
    fun a b => (hahn_ops e hF a b).1
  have hmul : ∀ a b : RealHahn, Structure.funMap (L := LanD) AnFunc.mul ![a, b] = a * b :=
    fun a b => (hahn_ops e hF a b).2.1
  simp only [BoundedFormula.realize_imp, realize_fUnit_hahn e hF, BoundedFormula.realize_bdEqual,
    realize_tE, realize_tAdd, realize_tMul, Term.realize_var, Sum.elim_inr, hadd, hmul,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact h hx hy hxy

include e hF in
/-- `|E(x) - 1 - x| ≤ x²` on `[-1, 1]`. -/
theorem abs_hE_sub_one_sub_le {x : RealHahn} (hx : |x| ≤ 1) : |hE x - 1 - x| ≤ x * x := by
  have h := transfer_alls e
    ((fUnit (xv 0) ⟹ ((fle (tNeg (tMul (xv 0) (xv 0)))
        (tAdd (tE (xv 0)) (tNeg (tAdd tOne (xv 0))))) ⊓
      (fle (tAdd (tE (xv 0)) (tNeg (tAdd tOne (xv 0)))) (tMul (xv 0) (xv 0))))) :
      LanD.BoundedFormula Empty 1)
    (fun ys => by
      simp only [BoundedFormula.realize_imp, realize_fUnit_real, BoundedFormula.realize_inf,
        BoundedFormula.realize_rel₂, realize_tE, realize_tAdd, realize_tMul, realize_tNeg,
        realize_tOne, Term.realize_var, Sum.elim_inr, funMap_add, funMap_mul, funMap_neg,
        funMap_one, relMap_le, Matrix.cons_val_zero, Matrix.cons_val_one]
      intro h0
      rw [expRA_eq_of_abs_le h0]
      have := Real.abs_exp_sub_one_sub_id_le h0
      rw [abs_le] at this
      constructor <;> nlinarith [this.1, this.2])
    ![x]
  have hops := hahn_ops e hF
  simp only [BoundedFormula.realize_imp, realize_fUnit_hahn e hF, BoundedFormula.realize_inf,
    BoundedFormula.realize_rel₂, realize_tE, realize_tAdd, realize_tMul, realize_tNeg,
    realize_tOne, Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero] at h
  obtain ⟨h1, h2⟩ := h (by simpa using hx)
  have e1 := fun a b => (hops a b).1
  have e2 := fun a b => (hops a b).2.1
  have e3 := fun a => (hops a a).2.2.1
  have e5 := (hops 0 0).2.2.2.2.2.1
  have e6 := fun a b => (hops a b).2.2.2.2.2.2
  simp only [e1, e2, e3, e5, e6] at h1 h2
  rw [abs_le]
  change -(x * x) ≤ hE x + -(1 + x) at h1
  change hE x + -(1 + x) ≤ x * x at h2
  constructor <;> linarith

include e hF in
/-- `E(x) > 0` on `[-1, 1]`. -/
theorem hE_pos {x : RealHahn} (hx : |x| ≤ 1) : 0 < hE x := by
  have h := transfer_alls e
    ((fUnit (xv 0) ⟹ ∼(fle (tE (xv 0)) tZero)) : LanD.BoundedFormula Empty 1)
    (fun ys => by
      simp only [BoundedFormula.realize_imp, realize_fUnit_real, BoundedFormula.realize_not,
        BoundedFormula.realize_rel₂, realize_tE, realize_tZero, Term.realize_var, Sum.elim_inr,
        funMap_zero, relMap_le, Matrix.cons_val_zero, Matrix.cons_val_one, not_le]
      intro h0
      rw [expRA_eq_of_abs_le h0]
      exact Real.exp_pos _)
    ![x]
  have hops := hahn_ops e hF
  simp only [BoundedFormula.realize_imp, realize_fUnit_hahn e hF, BoundedFormula.realize_not,
    BoundedFormula.realize_rel₂, realize_tE, realize_tZero, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, (hops 0 0).2.2.2.2.1,
    fun a b => (hops a b).2.2.2.2.2.2, not_le] at h
  exact h (by simpa using hx)

include he in
/-- On the constants, `E` is the real exponential. -/
theorem hE_hC {r : ℝ} (hr : |r| ≤ 1) : hE (hC r) = hC (Real.exp r) := by
  rw [hE, ← he, show ![e r] = e ∘ ![r] by ext i; fin_cases i; rfl, ← e.map_fun,
    expRA_eq_of_abs_le hr, he]

omit [LanD.Structure RealHahn] in
theorem snoc_one {M : Type*} (ys : Fin 1 → M) (x : M) : (Fin.snoc ys x : Fin 2 → M) 1 = x := by
  simp [Fin.snoc]

omit [LanD.Structure RealHahn] in
theorem snoc_zero {M : Type*} (ys : Fin 1 → M) (x : M) : (Fin.snoc ys x : Fin 2 → M) 0 = ys 0 := by
  simp [Fin.snoc]

omit [LanD.Structure RealHahn] in
theorem real_log_bounds {y : ℝ} (h1 : (1 + 1 : ℝ)⁻¹ ≤ y) (h2 : y ≤ 1 + 1) :
    |Real.log y| ≤ 1 ∧ 0 < y := by
  have hpos : 0 < y := lt_of_lt_of_le (by norm_num) h1
  refine ⟨?_, hpos⟩
  rw [abs_le]
  constructor
  · have : Real.log (1 / 2) ≤ Real.log y := Real.log_le_log (by norm_num) (by norm_num at h1 ⊢; linarith)
    rw [one_div, Real.log_inv] at this
    have := Real.log_two_lt_d9
    linarith
  · have := Real.log_le_sub_one_of_pos hpos
    linarith

include e hF in
/-- Every `y ∈ [1/2, 2]` is `E(x)` for some `x ∈ [-1, 1]`. -/
theorem exists_hE_eq {y : RealHahn} (hy1 : hC (1 / 2) ≤ y) (hy2 : y ≤ hC 2) :
    ∃ x, |x| ≤ 1 ∧ hE x = y := by
  -- the sentence `∀ y, 1/2 ≤ y ≤ 2 → ∃ x ∈ [-1, 1], E(x) = y`
  let φ : LanD.BoundedFormula Empty 1 :=
    (fle (tInv (tAdd tOne tOne)) (xv 0) ⊓ fle (xv 0) (tAdd tOne tOne)) ⟹
      BoundedFormula.ex (fUnit (xv 1) ⊓ ((tE (xv 1)) =' (xv 0)))
  have hR : ∀ ys : Fin 1 → ℝ, φ.Realize Empty.elim ys := by
    intro ys
    simp only [φ, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_rel₂, BoundedFormula.realize_ex, realize_fUnit_real,
      BoundedFormula.realize_bdEqual, realize_tE, realize_tInv, realize_tAdd, realize_tOne,
      Term.realize_var, funMap_add, funMap_inv, funMap_one, relMap_le, Matrix.cons_val_zero,
      Matrix.cons_val_one, Sum.elim_inr, snoc_one, snoc_zero]
    rintro ⟨h1, h2⟩
    obtain ⟨hlog, hpos⟩ := real_log_bounds h1 h2
    refine ⟨Real.log (ys 0), ?_⟩
    exact ⟨hlog, by rw [expRA_eq_of_abs_le hlog, Real.exp_log hpos]⟩
  have h := transfer_alls e φ hR ![y]
  have hops := hahn_ops e hF
  have e1 := fun a b => (hops a b).1
  have e4 := fun a => (hops a a).2.2.2.1
  have e6 := (hops 0 0).2.2.2.2.2.1
  have e7 := fun a b => (hops a b).2.2.2.2.2.2
  simp only [φ, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_rel₂, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    realize_tE, realize_tInv, realize_tAdd, realize_tOne, Term.realize_var,
    Matrix.cons_val_zero, Sum.elim_inr, snoc_one, snoc_zero, e1, e4, e6, e7] at h
  have hhalf : (1 + 1 : RealHahn)⁻¹ = hC (1 / 2) := by
    rw [one_div, map_inv₀, show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]
  have htwo : (1 + 1 : RealHahn) = hC 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]
  rw [hhalf, htwo] at h
  obtain ⟨x, hx, hxy⟩ := h ⟨hy1, hy2⟩
  refine ⟨x, ?_, ?_⟩
  · rw [realize_fUnit_hahn e hF] at hx
    simpa [snoc_one] using hx
  · exact hxy

end Transfer

end PseudoExp.Section1
