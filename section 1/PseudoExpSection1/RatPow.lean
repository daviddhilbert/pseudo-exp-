module

public import Section2.PowerBounded
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Rational powers in an ordered field with positive roots

In an ordered field in which every positive element has positive `n`-th roots, `y = x ^ q` for
`x > 0` and `q ∈ ℚ` is characterized by `y > 0` and `y ^ den(q) = x ^ num(q)` (`IsRatPow`), since
positive roots are unique. `ratPow` is this power, as a monoid homomorphism of the positive
elements, with the scalar laws `x ^ 0 = 1`, `x ^ 1 = x`, `x ^ (e + d) = x ^ e x ^ d`,
`x ^ (e d) = (x ^ d) ^ e`. Pure algebra; no model theory.
-/

@[expose] public section

noncomputable section

namespace PseudoExp.Section1

open GeneralizedEuler.Section2

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `y` is the `q`-th power of `x`: `y > 0` and `y ^ den(q) = x ^ num(q)`. -/
def IsRatPow (q : ℚ) (x y : K) : Prop := 0 < y ∧ y ^ q.den = x ^ q.num

theorem IsRatPow.unique {q : ℚ} {x y z : K} (hy : IsRatPow q x y) (hz : IsRatPow q x z) :
    y = z :=
  (pow_left_inj₀ hy.1.le hz.1.le q.den_ne_zero).mp (hy.2.trans hz.2.symm)

/-- Any presentation `q = m / n` can be used to recognize the `q`-th power. -/
theorem isRatPow_of_eq {q : ℚ} {x y : K} (hx : 0 < x) {m : ℤ} {n : ℕ} (hn : 0 < n)
    (hq : q = m / n) (hy : 0 < y) (h : y ^ n = x ^ m) {z : K} (_hz : IsRatPow q x z) :
    IsRatPow q x y := by
  refine ⟨hy, ?_⟩
  have hx0 : x ≠ 0 := hx.ne'
  have hmn : m * (q.den : ℤ) = q.num * n := by
    have h1 : (q.num : ℚ) / q.den = m / n := (Rat.num_div_den q).trans hq
    have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp at h1
    exact_mod_cast (by linarith : (m : ℚ) * q.den = q.num * n)
  have key : (y ^ q.den) ^ n = (x ^ q.num) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, h, ← zpow_natCast, ← zpow_natCast (x ^ q.num), ← zpow_mul,
      ← zpow_mul, hmn]
  exact (pow_left_inj₀ (pow_pos hy _).le (zpow_pos hx _).le hn.ne').mp key

variable (hroot : ∀ (n : ℕ) (x : K), 0 < n → 0 < x → ∃ y, 0 < y ∧ y ^ n = x)
include hroot

theorem exists_isRatPow (q : ℚ) {x : K} (hx : 0 < x) : ∃ y, IsRatPow q x y := by
  obtain ⟨r, hr, hrn⟩ := hroot q.den x q.den_pos hx
  refine ⟨r ^ q.num, zpow_pos hr _, ?_⟩
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hrn]

/-- The `q`-th power of a positive element. -/
def ratPowVal (q : ℚ) (x : PositiveField K) : K :=
  Classical.choose (exists_isRatPow hroot q x.2)

theorem isRatPow_ratPowVal (q : ℚ) (x : PositiveField K) :
    IsRatPow q (x : K) (ratPowVal hroot q x) :=
  Classical.choose_spec (exists_isRatPow hroot q x.2)

theorem ratPowVal_eq {q : ℚ} {x : PositiveField K} {y : K} (h : IsRatPow q (x : K) y) :
    ratPowVal hroot q x = y :=
  (isRatPow_ratPowVal hroot q x).unique h

theorem ratPowVal_eq_of {q : ℚ} {x : PositiveField K} {y : K} {m : ℤ} {n : ℕ} (hn : 0 < n)
    (hq : q = m / n) (hy : 0 < y) (h : y ^ n = (x : K) ^ m) : ratPowVal hroot q x = y :=
  ratPowVal_eq hroot (isRatPow_of_eq x.2 hn hq hy h (isRatPow_ratPowVal hroot q x))

/-- The `q`-th power, as an endomorphism of the multiplicative group of positive elements. -/
def ratPow (q : ℚ) : PositiveField K →* PositiveField K where
  toFun x := ⟨ratPowVal hroot q x, (isRatPow_ratPowVal hroot q x).1⟩
  map_one' := by
    apply Subtype.ext
    exact ratPowVal_eq hroot ⟨one_pos, by simp⟩
  map_mul' x y := by
    apply Subtype.ext
    have hx := isRatPow_ratPowVal hroot q x
    have hy := isRatPow_ratPowVal hroot q y
    refine ratPowVal_eq hroot ⟨mul_pos hx.1 hy.1, ?_⟩
    change (ratPowVal hroot q x * ratPowVal hroot q y) ^ q.den = ((x : K) * y) ^ q.num
    rw [mul_pow, hx.2, hy.2, mul_zpow]

theorem coe_ratPow (q : ℚ) (x : PositiveField K) : (ratPow hroot q x : K) = ratPowVal hroot q x :=
  rfl

theorem ratPow_zero (x : PositiveField K) : ratPow hroot 0 x = 1 := by
  apply Subtype.ext
  exact ratPowVal_eq hroot ⟨one_pos, by simp⟩

theorem ratPow_one (x : PositiveField K) : ratPow hroot 1 x = x := by
  apply Subtype.ext
  exact ratPowVal_eq hroot ⟨x.2, by simp⟩

theorem ratPow_add (e d : ℚ) (x : PositiveField K) :
    ratPow hroot (e + d) x = ratPow hroot e x * ratPow hroot d x := by
  apply Subtype.ext
  have he := isRatPow_ratPowVal hroot e x
  have hd := isRatPow_ratPowVal hroot d x
  change ratPowVal hroot (e + d) x = ratPowVal hroot e x * ratPowVal hroot d x
  refine ratPowVal_eq_of hroot (m := e.num * d.den + d.num * e.den) (n := e.den * d.den)
    (Nat.mul_pos e.den_pos d.den_pos) ?_ (mul_pos he.1 hd.1) ?_
  · have hed : (e.den : ℚ) ≠ 0 := by exact_mod_cast e.den_ne_zero
    have hdd : (d.den : ℚ) ≠ 0 := by exact_mod_cast d.den_ne_zero
    conv_lhs => rw [← Rat.num_div_den e, ← Rat.num_div_den d]
    push_cast
    (try field_simp)
  · have hx0 : (x : K) ≠ 0 := x.2.ne'
    rw [mul_pow, pow_mul, mul_comm e.den d.den, pow_mul, hd.2, he.2, ← zpow_natCast,
      ← zpow_natCast (_ ^ d.num), ← zpow_mul, ← zpow_mul, ← zpow_add₀ hx0]

theorem ratPow_mul (e d : ℚ) (x : PositiveField K) :
    ratPow hroot (e * d) x = ratPow hroot e (ratPow hroot d x) := by
  apply Subtype.ext
  have hd := isRatPow_ratPowVal hroot d x
  have he := isRatPow_ratPowVal hroot e (ratPow hroot d x)
  change ratPowVal hroot (e * d) x = ratPowVal hroot e (ratPow hroot d x)
  refine ratPowVal_eq_of hroot (m := e.num * d.num) (n := e.den * d.den)
    (Nat.mul_pos e.den_pos d.den_pos) ?_ he.1 ?_
  · have hed : (e.den : ℚ) ≠ 0 := by exact_mod_cast e.den_ne_zero
    have hdd : (d.den : ℚ) ≠ 0 := by exact_mod_cast d.den_ne_zero
    conv_lhs => rw [← Rat.num_div_den e, ← Rat.num_div_den d]
    push_cast
    (try field_simp)
  · have hx0 : (x : K) ≠ 0 := x.2.ne'
    have hpd : (ratPow hroot d x : K) ≠ 0 := (ratPow hroot d x).2.ne'
    rw [pow_mul, he.2, ← zpow_natCast, ← zpow_mul, mul_comm (e.num : ℤ), zpow_mul,
      zpow_natCast, coe_ratPow, hd.2, ← zpow_mul]
    ring_nf

end PseudoExp.Section1
