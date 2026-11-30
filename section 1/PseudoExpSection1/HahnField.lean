module

public import Mathlib.RingTheory.HahnSeries.Lex
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.HahnSeries.Valuation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.Basic

/-!
# The Hahn field `ℝ((t^ℝ))`

Section 1 of the paper: generalized power series `x = ∑ a_q t^q` with real coefficients and
well-ordered support in `ℝ` form the Hahn field `ℝ((t^ℝ))` (Mathlib's `HahnSeries ℝ ℝ`). With the
lexicographic order (positive when the leading coefficient is) it is an ordered field
(`RealHahn := Lex (HahnSeries ℝ ℝ)`), with `t = t^1` positive and infinitesimal.

* `hC : ℝ →+* RealHahn`, `a ↦ a t^0`, embeds `ℝ` as the constant series; it preserves and
  reflects the order (`hC_le_hC`).
* `lc x`, `ord x`, `cst x`: the leading coefficient, the leading exponent `min supp(x)` and the
  constant coefficient.
* The leading exponent decreases along the positive elements (`ord_le_ord_of_le`), and the valuation
  ring `{ord ≥ 0}` is the convex hull of the constants (`exists_hC_le_le_iff`).

Written for `HahnSeries ℝ ℝ`; it corresponds to generalized Euler's `ℚ`-version in section 2,
`HahnExample.lean` (`hahnLinearOrder`, `hahnIsStrictOrderedRing`,
`hahnRing_iff_between_real_constants`).
-/

@[expose] public section

noncomputable section

namespace PseudoExp.Section1

open HahnSeries

/-- The Hahn field `ℝ((t^ℝ))` with its lexicographic order. -/
abbrev RealHahn : Type := Lex (HahnSeries ℝ ℝ)

/-- The order topology of `ℝ((t^ℝ))`. -/
instance : TopologicalSpace RealHahn := Preorder.topology RealHahn

instance : OrderTopology RealHahn := ⟨rfl⟩

/-- The embedding `a ↦ a t^0` of `ℝ` as the constant series. -/
def hC : ℝ →+* RealHahn := HahnSeries.C

/-- The leading coefficient `a_q` of `x = a_q t^q + ⋯` (`0` for `x = 0`). -/
def lc (x : RealHahn) : ℝ := (ofLex x).leadingCoeff

/-- The leading exponent `q = min supp(x)` (`0` for `x = 0`). -/
def ord (x : RealHahn) : ℝ := (ofLex x).order

/-- The constant coefficient `a_0`. -/
def cst (x : RealHahn) : ℝ := (ofLex x).coeff 0

/-- The coefficient of `t^i`. -/
def co (x : RealHahn) (i : ℝ) : ℝ := (ofLex x).coeff i

theorem hC_apply (r : ℝ) : ofLex (hC r) = single 0 r := C_apply r

@[simp] theorem co_hC (r i : ℝ) : co (hC r) i = if i = 0 then r else 0 := by
  rw [co, hC_apply]
  by_cases hi : i = 0
  · subst hi; simp
  · rw [ite_eq_right hi, coeff_single_of_ne hi]

@[simp] theorem co_add (x y : RealHahn) (i : ℝ) : co (x + y) i = co x i + co y i := rfl
@[simp] theorem co_sub (x y : RealHahn) (i : ℝ) : co (x - y) i = co x i - co y i := rfl
@[simp] theorem co_neg (x : RealHahn) (i : ℝ) : co (-x) i = -co x i := rfl
@[simp] theorem co_zero (i : ℝ) : co 0 i = 0 := rfl

theorem cst_hC (r : ℝ) : cst (hC r) = r := by
  show co (hC r) 0 = r
  rw [co_hC, ite_eq_left rfl]

@[simp] theorem lc_hC (r : ℝ) : lc (hC r) = r := by
  rw [lc, hC_apply, leadingCoeff_of_single]

theorem ord_hC {r : ℝ} (hr : r ≠ 0) : ord (hC r) = 0 := by
  rw [ord, hC_apply, order_single hr]

theorem lc_ne_zero {x : RealHahn} (hx : x ≠ 0) : lc x ≠ 0 :=
  leadingCoeff_ne_zero.mpr (by simpa using hx)

@[simp] theorem lc_zero : lc 0 = 0 := leadingCoeff_zero

@[simp] theorem ord_zero : ord 0 = 0 := order_zero

theorem lc_mul (x y : RealHahn) : lc (x * y) = lc x * lc y := leadingCoeff_mul _ _

theorem ord_mul {x y : RealHahn} (hx : x ≠ 0) (hy : y ≠ 0) : ord (x * y) = ord x + ord y :=
  order_mul (x := ofLex x) (y := ofLex y) (by simpa using hx) (by simpa using hy)

@[simp] theorem lc_neg (x : RealHahn) : lc (-x) = -lc x := leadingCoeff_neg

@[simp] theorem ord_neg (x : RealHahn) : ord (-x) = ord x := order_neg

theorem lc_eq_co_ord (x : RealHahn) : lc x = co x (ord x) := leadingCoeff_eq

theorem co_eq_zero_of_lt_ord {x : RealHahn} (hx : x ≠ 0) {i : ℝ} (hi : i < ord x) : co x i = 0 := by
  apply coeff_eq_zero_of_lt_orderTop
  rw [← order_eq_orderTop_of_ne_zero (by simpa using hx)]
  exact_mod_cast hi

theorem ord_le_of_co_ne_zero {x : RealHahn} {i : ℝ} (h : co x i ≠ 0) : ord x ≤ i :=
  order_le_of_coeff_ne_zero h

/-- If `c ≠ 0` is the coefficient of `t^j` and all lower coefficients vanish, then `j` is the
leading exponent and `c` the leading coefficient. -/
theorem ord_lc_of_co {z : RealHahn} {j : ℝ} (hj : co z j ≠ 0) (hlow : ∀ i < j, co z i = 0) :
    ord z = j ∧ lc z = co z j := by
  have hz : z ≠ 0 := by
    intro h; rw [h] at hj; exact hj rfl
  have hle : ord z ≤ j := ord_le_of_co_ne_zero hj
  have hge : j ≤ ord z := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 := hlow _ hlt
    have h2 : co z (ord z) ≠ 0 := by rw [← lc_eq_co_ord]; exact lc_ne_zero hz
    exact h2 h1
  have hord : ord z = j := le_antisymm hle hge
  exact ⟨hord, by rw [lc_eq_co_ord, hord]⟩

/-- A series whose coefficients vanish at all `i ≤ 0` has positive leading exponent. -/
theorem ord_pos_of_co {z : RealHahn} (hz : z ≠ 0) (h : ∀ i ≤ 0, co z i = 0) : 0 < ord z := by
  by_contra hle
  rw [not_lt] at hle
  have h2 : co z (ord z) ≠ 0 := by rw [← lc_eq_co_ord]; exact lc_ne_zero hz
  exact h2 (h _ hle)

/-! ### The order -/

theorem pos_iff_lc_pos (x : RealHahn) : 0 < x ↔ 0 < lc x := leadingCoeff_pos_iff.symm

theorem nonneg_iff_lc_nonneg (x : RealHahn) : 0 ≤ x ↔ 0 ≤ lc x := leadingCoeff_nonneg_iff.symm

theorem hC_nonneg_iff (r : ℝ) : 0 ≤ hC r ↔ 0 ≤ r := by
  rw [nonneg_iff_lc_nonneg, lc_hC]

theorem hC_pos_iff (r : ℝ) : 0 < hC r ↔ 0 < r := by
  rw [pos_iff_lc_pos, lc_hC]

/-- The constant series preserve and reflect the order. -/
theorem hC_le_hC (r s : ℝ) : hC r ≤ hC s ↔ r ≤ s := by
  rw [← sub_nonneg, ← map_sub, hC_nonneg_iff, sub_nonneg]

theorem hC_lt_hC (r s : ℝ) : hC r < hC s ↔ r < s := by
  rw [← sub_pos, ← map_sub, hC_pos_iff, sub_pos]

theorem hC_injective : Function.Injective hC := HahnSeries.C_injective

theorem abs_hC (r : ℝ) : |hC r| = hC |r| := by
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg ((hC_nonneg_iff r).mpr h)]
  · rw [abs_of_nonpos h, map_neg, abs_of_nonpos]
    rw [← neg_nonneg, ← map_neg, hC_nonneg_iff]
    linarith

/-- The leading exponent decreases along the positive elements: `0 < x ≤ y → ord y ≤ ord x`. -/
theorem ord_le_ord_of_le {x y : RealHahn} (hx : 0 < x) (hxy : x ≤ y) : ord y ≤ ord x := by
  by_contra hlt
  rw [not_le] at hlt
  have hy : 0 < y := hx.trans_le hxy
  have htop : (ofLex x).orderTop < (ofLex y).orderTop := by
    rw [← order_eq_orderTop_of_ne_zero (by simpa using hx.ne'),
      ← order_eq_orderTop_of_ne_zero (by simpa using hy.ne')]
    exact_mod_cast hlt
  have := abs_lt_abs_of_orderTop_ofLex (x := y) (y := x) htop
  rw [abs_of_pos hx, abs_of_pos hy] at this
  exact absurd hxy (not_le.mpr this)

/-- A series with no negative exponents and positive constant coefficient is positive. -/
theorem pos_of_co {z : RealHahn} (hlow : ∀ i < 0, co z i = 0) (h0 : 0 < co z 0) : 0 < z := by
  obtain ⟨-, hlc⟩ := ord_lc_of_co h0.ne' hlow
  rw [pos_iff_lc_pos, hlc]
  exact h0

/-- **The valuation ring is the convex hull of the constants**: `x = 0` or `ord x ≥ 0` exactly when
`x` lies between two constants. -/
theorem exists_hC_le_le_iff (x : RealHahn) :
    (x = 0 ∨ 0 ≤ ord x) ↔ ∃ a b : ℝ, hC a ≤ x ∧ x ≤ hC b := by
  constructor
  · rintro (rfl | hx)
    · exact ⟨0, 0, by simp, by simp⟩
    · by_cases hx0 : x = 0
      · exact ⟨0, 0, by simp [hx0], by simp [hx0]⟩
      have hlow : ∀ i < 0, co x i = 0 := fun i hi =>
        co_eq_zero_of_lt_ord hx0 (hi.trans_le hx)
      refine ⟨-(|cst x| + 1), |cst x| + 1, ?_, ?_⟩
      · rw [← sub_nonneg]
        refine (pos_of_co (fun i hi => ?_) ?_).le
        · rw [co_sub, hlow i hi, co_hC, ite_eq_right hi.ne]; ring
        · rw [co_sub, co_hC, ite_eq_left rfl]
          change 0 < cst x - -(|cst x| + 1)
          have := neg_abs_le (cst x)
          linarith
      · rw [← sub_nonneg]
        refine (pos_of_co (fun i hi => ?_) ?_).le
        · rw [co_sub, hlow i hi, co_hC, ite_eq_right hi.ne]; ring
        · rw [co_sub, co_hC, ite_eq_left rfl]
          change 0 < |cst x| + 1 - cst x
          have := le_abs_self (cst x)
          linarith
  · rintro ⟨a, b, ha, hb⟩
    by_contra h
    obtain ⟨hx0, hneg'⟩ := not_or.mp h
    have hneg : ord x < 0 := not_le.mp hneg'
    have hlcx := lc_ne_zero hx0
    -- the leading term of `hC b - x` is `-lc x · t^{ord x}`
    have hb' : 0 ≤ hC b - x := sub_nonneg.mpr hb
    have ha' : 0 ≤ x - hC a := sub_nonneg.mpr ha
    have hco1 : co (hC b - x) (ord x) = -lc x := by
      rw [co_sub, co_hC, ite_eq_right hneg.ne, lc_eq_co_ord]; ring
    have hlow1 : ∀ i < ord x, co (hC b - x) i = 0 := by
      intro i hi
      rw [co_sub, co_hC, ite_eq_right (hi.trans hneg).ne, co_eq_zero_of_lt_ord hx0 hi]; ring
    have hco2 : co (x - hC a) (ord x) = lc x := by
      rw [co_sub, co_hC, ite_eq_right hneg.ne, lc_eq_co_ord]; ring
    have hlow2 : ∀ i < ord x, co (x - hC a) i = 0 := by
      intro i hi
      rw [co_sub, co_hC, ite_eq_right (hi.trans hneg).ne, co_eq_zero_of_lt_ord hx0 hi]; ring
    have h1 := (ord_lc_of_co (by rw [hco1]; exact neg_ne_zero.mpr hlcx) hlow1).2
    have h2 := (ord_lc_of_co (by rw [hco2]; exact hlcx) hlow2).2
    rw [nonneg_iff_lc_nonneg, h1, hco1] at hb'
    rw [nonneg_iff_lc_nonneg, h2, hco2] at ha'
    exact hlcx (by linarith)

end PseudoExp.Section1
