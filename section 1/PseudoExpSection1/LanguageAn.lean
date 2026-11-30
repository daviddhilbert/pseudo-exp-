module

public import PseudoExpSection1.RestrictedAnalytic
public import PseudoExpSection1.Universal
public import PseudoExpSection2.Setting
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import all PseudoExpSection2.Setting

/-!
# The languages `L_an` and `L_an^D`, and the real field `ℝ_an^D`

Section 1 of the paper: `L_an` extends the language of ordered rings by a function symbol for each
restricted analytic function, `ℝ_an` is the real field with its natural `L_an`-structure, and
`T_an = Th(ℝ_an)`. By van den Dries–Macintyre–Marker (DMM94), `T_an` is universally axiomatizable
and eliminates quantifiers in the enlarged language `L_an^D = L_an((-)^{-1}, (ⁿ√-)_{n ≥ 2})`.

* `LanD`: the language `L_an^D`. Function symbols: `0`, `1`, `-`, `+`, `·`, `⁻¹`, `ⁿ√` for
  `n ≥ 2` (`root k` is the `(k + 2)`-th root), and one symbol for each restricted analytic
  function. The only relation symbol is `≤`, so the language is functional in the sense of
  Section 2.
* `ℝ` is an `LanD`-structure in the natural way, with `0⁻¹ = 0` and `ⁿ√x = 0` for `x < 0`.
* `Lan`: the language `L_an`, with the inclusion `Lan →ᴸ LanD`.
* `termsD`: the ordered-field operations of `LanD` as terms.
* `realExpLog`: the `L_exp = L_an^D ∪ {exp, log}`-structure on `ℝ`, with `log x = 0` for `x ≤ 0`.
-/

@[expose] public section

noncomputable section

namespace PseudoExp.Section1

open FirstOrder FirstOrder.Language GeneralizedEuler.Section2 PseudoExp.Section2

/-! ### The language `L_an^D` -/

/-- The function symbols of `L_an^D`. `root k` is the `(k + 2)`-th root. -/
inductive AnFunc : ℕ → Type
  | zero : AnFunc 0
  | one : AnFunc 0
  | neg : AnFunc 1
  | inv : AnFunc 1
  | root (k : ℕ) : AnFunc 1
  | add : AnFunc 2
  | mul : AnFunc 2
  | an {m : ℕ} (f : RestrictedAnalytic m) : AnFunc m

/-- The relation symbols of `L_an^D`: only the order. -/
inductive AnRel : ℕ → Type
  | le : AnRel 2

/-- The language `L_an^D = L_an((-)^{-1}, (ⁿ√-)_{n ≥ 2})`. -/
abbrev LanD : Language.{0, 0} := ⟨AnFunc, AnRel⟩

/-- The function symbols of `L_an`. -/
inductive LanFunc : ℕ → Type
  | zero : LanFunc 0
  | one : LanFunc 0
  | neg : LanFunc 1
  | add : LanFunc 2
  | mul : LanFunc 2
  | an {m : ℕ} (f : RestrictedAnalytic m) : LanFunc m

/-- The language `L_an`: the language of ordered rings with a function symbol for each restricted
analytic function. -/
abbrev Lan : Language.{0, 0} := ⟨LanFunc, AnRel⟩

/-- The inclusion `L_an →ᴸ L_an^D`. -/
def lanToLanD : Lan →ᴸ LanD where
  onFunction {_n} f := match _n, f with
    | _, .zero => .zero
    | _, .one => .one
    | _, .neg => .neg
    | _, .add => .add
    | _, .mul => .mul
    | _, .an f => .an f
  onRelation {_n} r := r

/-! ### The real field `ℝ_an^D` -/

/-- The `n`-th root on `ℝ`: the nonnegative root of `x ≥ 0`, and `0` for `x < 0`. -/
def realRoot (n : ℕ) (x : ℝ) : ℝ := if 0 ≤ x then x ^ ((n : ℝ)⁻¹) else 0

/-- The interpretation of the function symbols of `L_an^D` in `ℝ`. -/
def AnFunc.real : ∀ {n : ℕ}, AnFunc n → (Fin n → ℝ) → ℝ
  | _, .zero, _ => 0
  | _, .one, _ => 1
  | _, .neg, x => -x 0
  | _, .inv, x => (x 0)⁻¹
  | _, .root k, x => realRoot (k + 2) (x 0)
  | _, .add, x => x 0 + x 1
  | _, .mul, x => x 0 * x 1
  | _, .an f, x => f.1 x

/-- `ℝ_an^D`: the natural `L_an^D`-structure on `ℝ`. -/
instance realLanD : LanD.Structure ℝ where
  funMap f x := AnFunc.real f x
  RelMap {_n} r x := match _n, r with
    | _, .le => x 0 ≤ x 1

/-- `ℝ_an`: the natural `L_an`-structure on `ℝ`, the reduct of `ℝ_an^D`. -/
instance realLan : Lan.Structure ℝ := lanToLanD.reduct ℝ

instance : lanToLanD.IsExpansionOn ℝ := LHom.isExpansionOn_reduct _ _

@[simp] theorem funMap_zero (x : Fin 0 → ℝ) :
    Structure.funMap (L := LanD) AnFunc.zero x = 0 := rfl
@[simp] theorem funMap_one (x : Fin 0 → ℝ) :
    Structure.funMap (L := LanD) AnFunc.one x = 1 := rfl
@[simp] theorem funMap_neg (x : Fin 1 → ℝ) :
    Structure.funMap (L := LanD) AnFunc.neg x = -x 0 := rfl
@[simp] theorem funMap_inv (x : Fin 1 → ℝ) :
    Structure.funMap (L := LanD) AnFunc.inv x = (x 0)⁻¹ := rfl
@[simp] theorem funMap_root (k : ℕ) (x : Fin 1 → ℝ) :
    Structure.funMap (L := LanD) (AnFunc.root k) x = realRoot (k + 2) (x 0) := rfl
@[simp] theorem funMap_add (x : Fin 2 → ℝ) :
    Structure.funMap (L := LanD) AnFunc.add x = x 0 + x 1 := rfl
@[simp] theorem funMap_mul (x : Fin 2 → ℝ) :
    Structure.funMap (L := LanD) AnFunc.mul x = x 0 * x 1 := rfl
@[simp] theorem funMap_an {m : ℕ} (f : RestrictedAnalytic m) (x : Fin m → ℝ) :
    Structure.funMap (L := LanD) (AnFunc.an f) x = f.1 x := rfl
@[simp] theorem relMap_le (x : Fin 2 → ℝ) :
    Structure.RelMap (L := LanD) AnRel.le x ↔ x 0 ≤ x 1 := Iff.rfl

theorem realRoot_pos {n : ℕ} {x : ℝ} (hx : 0 < x) : 0 < realRoot n x := by
  rw [realRoot, ite_eq_left (show (0:ℝ) ≤ x from hx.le)]
  exact Real.rpow_pos_of_pos hx _

theorem realRoot_pow {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : 0 ≤ x) : realRoot n x ^ n = x := by
  rw [realRoot, ite_eq_left hx, ← Real.rpow_natCast, ← Real.rpow_mul hx, inv_mul_cancel₀
    (by exact_mod_cast hn), Real.rpow_one]

/-! ### Terms -/

section Terms

variable {α : Type*}

/-- The term `0`. -/
def tZero : LanD.Term α := Term.func (L := LanD) AnFunc.zero Fin.elim0
/-- The term `1`. -/
def tOne : LanD.Term α := Term.func (L := LanD) AnFunc.one Fin.elim0
/-- The term `-t`. -/
def tNeg (t : LanD.Term α) : LanD.Term α := Functions.apply₁ (L := LanD) AnFunc.neg t
/-- The term `t⁻¹`. -/
def tInv (t : LanD.Term α) : LanD.Term α := Functions.apply₁ (L := LanD) AnFunc.inv t
/-- The term `ᵏ⁺²√t`. -/
def tRoot (k : ℕ) (t : LanD.Term α) : LanD.Term α := Functions.apply₁ (L := LanD) (AnFunc.root k) t
/-- The term `t + s`. -/
def tAdd (t s : LanD.Term α) : LanD.Term α := Functions.apply₂ (L := LanD) AnFunc.add t s
/-- The term `t · s`. -/
def tMul (t s : LanD.Term α) : LanD.Term α := Functions.apply₂ (L := LanD) AnFunc.mul t s
/-- The term `t ^ n`, as an iterated product. -/
def tPow (t : LanD.Term α) : ℕ → LanD.Term α
  | 0 => tOne
  | n + 1 => tMul (tPow t n) t

variable {M : Type*} [LanD.Structure M] (v : α → M)

@[simp] theorem realize_tZero : (tZero : LanD.Term α).realize v =
    Structure.funMap (L := LanD) AnFunc.zero (Fin.elim0 : Fin 0 → M) := by
  simp only [tZero, Term.realize_func]
  congr 1
  funext i
  exact i.elim0
@[simp] theorem realize_tOne : (tOne : LanD.Term α).realize v =
    Structure.funMap (L := LanD) AnFunc.one (Fin.elim0 : Fin 0 → M) := by
  simp only [tOne, Term.realize_func]
  congr 1
  funext i
  exact i.elim0
@[simp] theorem realize_tNeg (t : LanD.Term α) :
    (tNeg t).realize v = Structure.funMap (L := LanD) AnFunc.neg ![t.realize v] := by
  simp [tNeg]
@[simp] theorem realize_tInv (t : LanD.Term α) :
    (tInv t).realize v = Structure.funMap (L := LanD) AnFunc.inv ![t.realize v] := by
  simp [tInv]
@[simp] theorem realize_tRoot (k : ℕ) (t : LanD.Term α) :
    (tRoot k t).realize v = Structure.funMap (L := LanD) (AnFunc.root k) ![t.realize v] := by
  simp [tRoot]
@[simp] theorem realize_tAdd (t s : LanD.Term α) :
    (tAdd t s).realize v = Structure.funMap (L := LanD) AnFunc.add ![t.realize v, s.realize v] := by
  simp [tAdd]
@[simp] theorem realize_tMul (t s : LanD.Term α) :
    (tMul t s).realize v = Structure.funMap (L := LanD) AnFunc.mul ![t.realize v, s.realize v] := by
  simp [tMul]

theorem realize_tPow_real (v : α → ℝ) (t : LanD.Term α) (n : ℕ) :
    (tPow t n).realize v = t.realize v ^ n := by
  induction n with
  | zero => simp [tPow]
  | succ n ih => simp [tPow, ih, pow_succ]

end Terms

/-- The ordered-field operations of `L_an^D` as terms: `x - y = x + (-y)`, `x · y`, `x⁻¹`, `0`,
`1`, and the order symbol. -/
def termsD : OrderedFieldTerms LanD where
  zero := tZero
  sub := tAdd (Term.var 0) (tNeg (Term.var 1))
  mul := tMul (Term.var 0) (Term.var 1)
  inv := tInv (Term.var 0)
  one := tOne
  le := AnRel.le

/-- The terms of `L_an^D` are interpreted in `ℝ` as its ordered-field operations. -/
theorem interprets_termsD_real : InterpretsOrderedFieldTerms (A := ℝ) termsD where
  zero := by simp [termsD]
  sub x := by simp [termsD, sub_eq_add_neg]
  mul x := by simp [termsD]
  inv x := by simp [termsD]
  one := by simp [termsD]
  le x := by simp [termsD]

/-! ### `ℝ` with `exp` and `log` -/

/-- The real logarithm with the convention `log x = 0` for `x ≤ 0`. -/
def realLog (x : ℝ) : ℝ := if 0 < x then Real.log x else 0

/-- `exp` and `log` on `ℝ`. -/
instance realExpLogFns : expLogLanguage.Structure ℝ where
  funMap {n} f x := match n, f with
    | _, ExpLogFunctions.exp => Real.exp (x 0)
    | _, ExpLogFunctions.log => realLog (x 0)
  RelMap r := r.elim

/-- `(ℝ_an^D, exp, log)` as an `L_exp`-structure. -/
instance realExpLog : (Lexp LanD).Structure ℝ := Language.sumStructure _ _ ℝ

@[simp] theorem expMap_real (x : ℝ) : expMap (L := LanD) x = Real.exp x := by
  unfold expMap; rfl
@[simp] theorem logMap_real (x : ℝ) : logMap (L := LanD) x = realLog x := by
  unfold logMap; rfl

/-! ### The intended theories -/

/-- `T`: the universal sentences of `L_an^D` true in `ℝ_an^D`. By DMM94 it axiomatizes
`Th(ℝ_an^D)` (cited, `DMMFacts.universal_Tan`). -/
def TanD : LanD.Theory := univTheory LanD ℝ

/-- `T_exp`: the universal sentences of `L_an^D ∪ {exp, log}` true in `(ℝ_an^D, exp, log)`. By
DMM94 it axiomatizes `Th(ℝ_an^D, exp, log)` (cited, `DMMFacts.universal_Texp`). -/
def TexpD : (Lexp LanD).Theory := univTheory (Lexp LanD) ℝ

/-- `T_an`: the complete theory of `ℝ_an`. -/
def Tan : Lan.Theory := Lan.completeTheory ℝ

end PseudoExp.Section1
