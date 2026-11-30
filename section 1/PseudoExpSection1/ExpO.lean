module

public import PseudoExpSection1.RestrictedExp

/-!
# P8: `exp` on `𝒪`, `log` on `U⁺`, and the power functions (1.1), (1.2)

On `ℝ((t^ℝ))`, with `𝒪 = {a | a = 0 ∨ ord a ≥ 0}` (`IsBdd`) and `𝔪 = {a | a = 0 ∨ ord a > 0}`
(`IsInf`), Section 1 of the paper defines, for `a ∈ 𝒪` with standard part `cst a`:

`exp(a) = exp(cst a) · E(a - cst a)`  (1.1)

The first factor is the real exponential on `K`. The second is the restricted exponential `E` of
the `L_an`-structure, applied to the infinitesimal `a - cst a`. For `a ∈ U` the standard part is
`ac(a)`; for `a ∈ 𝔪` it is `0`, so `E` alone gives `exp(a)`.

* `expO_add`, `bijOn_expO`: `exp` is a group isomorphism `(𝒪, +) → (U⁺, ·)`, where `U⁺ = {b > 0,
  ord b = 0}` (`IsUPos`);
* `expO_eq_hE`: it agrees with the restricted exponential on `[-1, 1]`;
* `logU`: the inverse `U⁺ → 𝒪`, which extends the real logarithm (`logU_hC`);
* `powU a b = exp(a log b)` for `a ∈ 𝒪`, `b ∈ U⁺` (1.2), with the power laws;
* `abs_powU_one_add_sub_le`: `|(1 + ε)^c - 1 - cε| ≤ (4|c| + 4c²) ε²` for `c ∈ K`, `ε ∈ 𝔪`,
  the estimate behind the derivative of the tempered powers.
-/

@[expose] public section

noncomputable section

set_option linter.style.haveILetI false

namespace PseudoExp.Section1

open FirstOrder FirstOrder.Language GeneralizedEuler.Section2 PseudoExp.Section2 HahnSeries

/-! ### `𝒪` and `𝔪` on `ℝ((t^ℝ))` -/

/-- `a ∈ 𝒪`. -/
def IsBdd (a : RealHahn) : Prop := a = 0 ∨ 0 ≤ ord a

/-- `a ∈ 𝔪`. -/
def IsInf (a : RealHahn) : Prop := a = 0 ∨ 0 < ord a

/-- `b ∈ U⁺`: a positive unit of `𝒪`. -/
def IsUPos (b : RealHahn) : Prop := 0 < b ∧ ord b = 0

theorem isBdd_iff_mem (a : RealHahn) : IsBdd a ↔ a ∈ hahnRing := by
  rw [hahn_valuationSubring_iff, ← exists_hC_le_le_iff]; rfl

theorem isUPos_iff (b : RealHahn) : IsUPos b ↔ 0 < b ∧ |hvv b| = 1 := by
  rw [abs_hvv_eq_one_iff, IsUPos]
  constructor
  · rintro ⟨h, h'⟩; exact ⟨h, h.ne', h'⟩
  · rintro ⟨h, -, h'⟩; exact ⟨h, h'⟩

theorem IsInf.isBdd {a : RealHahn} (h : IsInf a) : IsBdd a := h.imp id le_of_lt

theorem co_eq_zero_of_isInf {a : RealHahn} (h : IsInf a) {i : ℝ} (hi : i ≤ 0) : co a i = 0 := by
  rcases h with rfl | h
  · rfl
  · exact co_eq_zero_of_lt_ord (fun h0 => by rw [h0, ord_zero] at h; exact lt_irrefl _ h)
      (hi.trans_lt h)

theorem co_eq_zero_of_isBdd {a : RealHahn} (h : IsBdd a) {i : ℝ} (hi : i < 0) : co a i = 0 := by
  by_cases ha : a = 0
  · rw [ha]; rfl
  rcases h with h | h
  · exact absurd h ha
  · exact co_eq_zero_of_lt_ord ha (hi.trans_le h)

theorem isInf_of_co {a : RealHahn} (h : ∀ i ≤ 0, co a i = 0) : IsInf a := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · exact Or.inr (ord_pos_of_co ha h)

theorem isBdd_of_co {a : RealHahn} (h : ∀ i < 0, co a i = 0) : IsBdd a := by
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  by_contra hlt
  rw [not_le] at hlt
  have h2 : co a (ord a) ≠ 0 := by rw [← lc_eq_co_ord]; exact lc_ne_zero ha
  exact h2 (h _ hlt)

theorem isInf_add {a b : RealHahn} (ha : IsInf a) (hb : IsInf b) : IsInf (a + b) :=
  isInf_of_co fun i hi => by rw [co_add, co_eq_zero_of_isInf ha hi, co_eq_zero_of_isInf hb hi]; ring

theorem isInf_neg {a : RealHahn} (ha : IsInf a) : IsInf (-a) :=
  isInf_of_co fun i hi => by rw [co_neg, co_eq_zero_of_isInf ha hi]; ring

theorem isInf_sub {a b : RealHahn} (ha : IsInf a) (hb : IsInf b) : IsInf (a - b) := by
  rw [sub_eq_add_neg]; exact isInf_add ha (isInf_neg hb)

theorem isBdd_add {a b : RealHahn} (ha : IsBdd a) (hb : IsBdd b) : IsBdd (a + b) :=
  isBdd_of_co fun i hi => by rw [co_add, co_eq_zero_of_isBdd ha hi, co_eq_zero_of_isBdd hb hi]; ring

theorem isBdd_neg {a : RealHahn} (ha : IsBdd a) : IsBdd (-a) :=
  isBdd_of_co fun i hi => by rw [co_neg, co_eq_zero_of_isBdd ha hi]; ring

theorem isBdd_hC (r : ℝ) : IsBdd (hC r) :=
  isBdd_of_co fun i hi => by rw [co_hC, ite_eq_right hi.ne]

theorem isBdd_mul {a b : RealHahn} (ha : IsBdd a) (hb : IsBdd b) : IsBdd (a * b) := by
  rcases ha with rfl | ha
  · left; ring
  rcases hb with rfl | hb
  · left; ring
  by_cases ha0 : a = 0
  · left; rw [ha0, zero_mul]
  by_cases hb0 : b = 0
  · left; rw [hb0, mul_zero]
  right; rw [ord_mul ha0 hb0]; linarith

theorem isInf_mul {a b : RealHahn} (ha : IsInf a) (hb : IsBdd b) : IsInf (a * b) := by
  rcases ha with rfl | ha
  · left; ring
  rcases hb with rfl | hb
  · left; ring
  by_cases ha0 : a = 0
  · left; rw [ha0, zero_mul]
  by_cases hb0 : b = 0
  · left; rw [hb0, mul_zero]
  right; rw [ord_mul ha0 hb0]; linarith

theorem ord_abs (x : RealHahn) : ord |x| = ord x := order_abs x

theorem isInf_of_abs_le {z w : RealHahn} (h : |z| ≤ |w|) (hw : IsInf w) : IsInf z := by
  by_cases hz : z = 0
  · exact Or.inl hz
  right
  rcases hw with rfl | hw
  · rw [abs_zero] at h; exact absurd (abs_nonpos_iff.mp h) hz
  have := ord_le_ord_of_le (abs_pos.mpr hz) h
  rw [ord_abs, ord_abs] at this
  linarith

/-- An infinitesimal is smaller than every positive constant. -/
theorem abs_lt_hC_of_isInf {a : RealHahn} (ha : IsInf a) {r : ℝ} (hr : 0 < r) : |a| < hC r := by
  rw [← sub_pos]
  refine pos_of_co (fun i hi => ?_) ?_
  · rw [co_sub, co_hC, ite_eq_right hi.ne]
    rcases abs_choice a with h | h <;> rw [h]
    · rw [co_eq_zero_of_isInf ha hi.le]; ring
    · rw [co_neg, co_eq_zero_of_isInf ha hi.le]; ring
  · rw [co_sub, co_hC, ite_eq_left rfl]
    rcases abs_choice a with h | h <;> rw [h]
    · rw [co_eq_zero_of_isInf ha le_rfl]; linarith
    · rw [co_neg, co_eq_zero_of_isInf ha le_rfl]; linarith

theorem abs_le_one_of_isInf {a : RealHahn} (ha : IsInf a) : |a| ≤ 1 := by
  have := abs_lt_hC_of_isInf ha one_pos
  rw [map_one] at this; exact this.le

theorem cst_add (a b : RealHahn) : cst (a + b) = cst a + cst b := co_add a b 0

theorem cst_eq_zero_of_isInf {a : RealHahn} (ha : IsInf a) : cst a = 0 :=
  co_eq_zero_of_isInf ha le_rfl

/-- `a - cst a ∈ 𝔪` for `a ∈ 𝒪`. -/
theorem isInf_sub_cst {a : RealHahn} (ha : IsBdd a) : IsInf (a - hC (cst a)) := by
  refine isInf_of_co fun i hi => ?_
  rcases hi.lt_or_eq with hi | rfl
  · rw [co_sub, co_hC, ite_eq_right hi.ne, co_eq_zero_of_isBdd ha hi]; ring
  · rw [co_sub, co_hC, ite_eq_left rfl]; exact sub_self _

/-- An element of `𝒪` whose standard part vanishes is infinitesimal. -/
theorem isInf_of_cst_eq_zero {a : RealHahn} (ha : IsBdd a) (h : cst a = 0) : IsInf a := by
  have := isInf_sub_cst ha
  rwa [h, map_zero, sub_zero] at this

theorem eq_hC_add_of_isBdd {a : RealHahn} : a = hC (cst a) + (a - hC (cst a)) := by ring

/-- `1 + ε ∈ U⁺` for `ε ∈ 𝔪`, and conversely `b / cst b - 1 ∈ 𝔪` for `b ∈ U⁺`. -/
theorem isUPos_one_add {ε : RealHahn} (hε : IsInf ε) : IsUPos (1 + ε) := by
  have h := abs_lt_hC_of_isInf hε one_pos
  rw [map_one, abs_lt] at h
  refine ⟨by linarith, ?_⟩
  have hco : co (1 + ε) 0 = 1 := by
    rw [co_add, ← map_one hC, co_hC, ite_eq_left rfl, co_eq_zero_of_isInf hε le_rfl]; ring
  refine (ord_lc_of_co (by rw [hco]; exact one_ne_zero) (fun i hi => ?_)).1
  rw [co_add, ← map_one hC, co_hC, ite_eq_right hi.ne, co_eq_zero_of_isInf hε hi.le]; ring

theorem isBdd_of_isUPos {b : RealHahn} (hb : IsUPos b) : IsBdd b := Or.inr hb.2.ge

theorem cst_pos_of_isUPos {b : RealHahn} (hb : IsUPos b) : 0 < cst b := by
  have h := (pos_iff_lc_pos b).mp hb.1
  rwa [lc_eq_co_ord, hb.2] at h

/-! ### `exp` on `𝒪` -/

section Exp

variable [LanD.Structure RealHahn] (e : ℝ ↪ₑ[LanD] RealHahn) (he : ∀ r, e r = hC r)
  (hF : InterpretsOrderedFieldTerms (A := RealHahn) termsD)

include e hF in
/-- For `m ∈ 𝔪`, `E(m) - 1 ∈ 𝔪` and `E(m) > 0`. -/
theorem hE_isInf {m : RealHahn} (hm : IsInf m) : IsInf (hE m - 1) ∧ 0 < hE m := by
  have h1 := abs_hE_sub_one_sub_le e hF (abs_le_one_of_isInf hm)
  have hmm : IsInf (m * m) := isInf_mul hm hm.isBdd
  have h2 : IsInf (hE m - 1 - m) := isInf_of_abs_le (h1.trans (le_abs_self _)) hmm
  refine ⟨by simpa using isInf_add h2 hm, hE_pos e hF (abs_le_one_of_isInf hm)⟩

include he in
theorem hE_zero : hE 0 = 1 := by
  have := hE_hC e he (r := 0) (by simp)
  rwa [map_zero, Real.exp_zero, map_one] at this

open Classical in
/-- **(1.1)** `exp(a) = exp(cst a) · E(a - cst a)` for `a ∈ 𝒪`, and `0` elsewhere. -/
def expO (a : RealHahn) : RealHahn :=
  if IsBdd a then hC (Real.exp (cst a)) * hE (a - hC (cst a)) else 0

theorem expO_of_isBdd {a : RealHahn} (ha : IsBdd a) :
    expO a = hC (Real.exp (cst a)) * hE (a - hC (cst a)) := by
  rw [expO, ite_eq_left ha]

include e hF in
theorem expO_pos {a : RealHahn} (ha : IsBdd a) : 0 < expO a := by
  rw [expO_of_isBdd ha]
  exact mul_pos ((hC_pos_iff _).mpr (Real.exp_pos _)) (hE_isInf e hF (isInf_sub_cst ha)).2

/-- For `m ∈ 𝔪`, `exp(m) = E(m)`: the restricted exponential alone. -/
theorem expO_of_isInf {m : RealHahn} (hm : IsInf m) : expO m = hE m := by
  rw [expO_of_isBdd hm.isBdd, cst_eq_zero_of_isInf hm, Real.exp_zero, map_one, one_mul, map_zero,
    sub_zero]

include e hF in
/-- **`exp(a + b) = exp(a) exp(b)`** on `𝒪`. -/
theorem expO_add {a b : RealHahn} (ha : IsBdd a) (hb : IsBdd b) :
    expO (a + b) = expO a * expO b := by
  rw [expO_of_isBdd (isBdd_add ha hb), expO_of_isBdd ha, expO_of_isBdd hb, cst_add, Real.exp_add,
    map_mul]
  have hma := isInf_sub_cst ha
  have hmb := isInf_sub_cst hb
  have hsum : a + b - hC (cst a + cst b) = (a - hC (cst a)) + (b - hC (cst b)) := by
    rw [map_add]; ring
  rw [hsum, hE_add e hF (abs_le_one_of_isInf hma) (abs_le_one_of_isInf hmb)
    (abs_le_one_of_isInf (isInf_add hma hmb))]
  ring

include e he in
/-- `exp` extends the real exponential: `exp(c) = e^c` for `c ∈ K`. -/
theorem expO_hC (r : ℝ) : expO (hC r) = hC (Real.exp r) := by
  rw [expO_of_isBdd (isBdd_hC r), cst_hC, sub_self, hE_zero e he, mul_one]

include e hF in
/-- `exp(a) ∈ U⁺` for `a ∈ 𝒪`. -/
theorem isUPos_expO {a : RealHahn} (ha : IsBdd a) : IsUPos (expO a) := by
  refine ⟨expO_pos e hF ha, ?_⟩
  rw [expO_of_isBdd ha]
  obtain ⟨hinf, -⟩ := hE_isInf e hF (isInf_sub_cst ha)
  have hu := isUPos_one_add hinf
  rw [add_sub_cancel] at hu
  have hc : hC (Real.exp (cst a)) ≠ 0 := by
    rw [Ne, map_eq_zero_iff hC hC_injective]; exact (Real.exp_pos _).ne'
  rw [ord_mul hc hu.1.ne', ord_hC (Real.exp_pos _).ne', hu.2, add_zero]

omit [LanD.Structure RealHahn] in
theorem lc_mul_one_add {c : ℝ} {ε : RealHahn} (hε : IsInf ε) :
    lc (hC c * (1 + ε)) = c := by
  rw [lc_mul, lc_hC]
  have hu := isUPos_one_add hε
  have : lc (1 + ε) = 1 := by
    rw [lc_eq_co_ord, hu.2, co_add, ← map_one hC, co_hC, ite_eq_left rfl,
      co_eq_zero_of_isInf hε le_rfl]; ring
  rw [this, mul_one]

include e hF in
/-- The leading coefficient of `exp(a)` is `e^{cst a}`. -/
theorem lc_expO {a : RealHahn} (ha : IsBdd a) : lc (expO a) = Real.exp (cst a) := by
  rw [expO_of_isBdd ha]
  obtain ⟨hinf, -⟩ := hE_isInf e hF (isInf_sub_cst ha)
  have := lc_mul_one_add (c := Real.exp (cst a)) hinf
  rwa [add_sub_cancel] at this

include e hF in
theorem expO_injOn {a b : RealHahn} (ha : IsBdd a) (hb : IsBdd b) (h : expO a = expO b) :
    a = b := by
  have hc : cst a = cst b := by
    have := congrArg lc h
    rw [lc_expO e hF ha, lc_expO e hF hb] at this
    exact Real.exp_injective this
  rw [expO_of_isBdd ha, expO_of_isBdd hb, hc] at h
  have hne : hC (Real.exp (cst b)) ≠ 0 := by
    rw [Ne, map_eq_zero_iff hC hC_injective]; exact (Real.exp_pos _).ne'
  have h' := mul_left_cancel₀ hne h
  -- `E` is injective on `𝔪`: compare through `E(x) - E(y) = E(y) (E(x - y) - 1)`
  have hma := isInf_sub_cst ha
  have hmb := isInf_sub_cst hb
  set x := a - hC (cst b)
  set y := b - hC (cst b)
  have hxa : x = a - hC (cst a) := by rw [hc]
  have hx : IsInf x := hxa ▸ hma
  have hd := isInf_sub hx hmb
  have hsplit : hE x = hE y * hE (x - y) := by
    rw [← hE_add e hF (abs_le_one_of_isInf hmb) (abs_le_one_of_isInf hd)
      (by rw [add_sub_cancel]; exact abs_le_one_of_isInf hx), add_sub_cancel]
  rw [hsplit] at h'
  have hy0 : hE y ≠ 0 := (hE_isInf e hF hmb).2.ne'
  have h1 : hE (x - y) = 1 := by
    have := mul_left_cancel₀ hy0 (h'.trans (mul_one _).symm)
    exact this
  -- `|E(d) - 1 - d| ≤ d²` with `E(d) = 1` gives `|d| ≤ d²`, so `d = 0`
  have hb2 := abs_hE_sub_one_sub_le e hF (abs_le_one_of_isInf hd)
  rw [h1, sub_self, zero_sub, abs_neg] at hb2
  have hsmall := abs_lt_hC_of_isInf hd (show (0 : ℝ) < 1 / 2 by norm_num)
  have hd0 : x - y = 0 := by
    by_contra hne0
    have hpos : 0 < |x - y| := abs_pos.mpr hne0
    have : |x - y| * |x - y| < |x - y| * 1 := by
      have h12 : hC (1 / 2) < 1 := by rw [← map_one hC, hC_lt_hC]; norm_num
      nlinarith
    have hsq : (x - y) * (x - y) = |x - y| * |x - y| := by rw [← abs_mul, abs_mul_self]
    rw [hsq] at hb2
    linarith
  have : x = y := sub_eq_zero.mp hd0
  simp only [x, y] at this
  exact sub_left_injective this

include e he hF in
/-- `exp` maps `𝒪` onto `U⁺`. -/
theorem expO_surj {b : RealHahn} (hb : IsUPos b) : ∃ a, IsBdd a ∧ expO a = b := by
  set s := cst b with hs
  have hspos : 0 < s := cst_pos_of_isUPos hb
  have hs0 : hC s ≠ 0 := by rw [Ne, map_eq_zero_iff hC hC_injective]; exact hspos.ne'
  set u := b / hC s with hu
  have hbs : b = hC s * u := by rw [hu, mul_div_cancel₀ _ hs0]
  -- `u - 1 ∈ 𝔪`
  have hu1 : IsInf (u - 1) := by
    have hbB := isBdd_of_isUPos hb
    have hm := isInf_sub_cst hbB
    have : u - 1 = (b - hC (cst b)) * (hC s)⁻¹ := by
      rw [hu, div_eq_mul_inv]; field_simp; ring
    rw [this, ← map_inv₀]
    exact isInf_mul hm (isBdd_hC _)
  -- `u ∈ [1/2, 2]`
  have hu12 := abs_lt_hC_of_isInf hu1 (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [abs_lt] at hu12
  have hlo : hC (1 / 2) ≤ u := by
    have : hC (1 / 2) = 1 - hC (1 / 2) := by
      rw [← map_one hC, ← map_sub]; norm_num
    rw [this]; linarith
  have hhi : u ≤ hC 2 := by
    have : hC 2 = 1 + hC (1 / 2) + hC (1 / 2) := by
      rw [← map_one hC, ← map_add, ← map_add]; norm_num
    have h12 : 0 < hC (1 / 2) := (hC_pos_iff _).mpr (by norm_num)
    rw [this]; linarith
  obtain ⟨x, hx1, hxu⟩ := exists_hE_eq e hF hlo hhi
  -- `x` is infinitesimal: its standard part `ξ` has `e^ξ = 1`
  have hxB : IsBdd x := by
    rw [isBdd_iff_mem, hahn_valuationSubring_iff]
    exact ⟨-1, 1, by rw [map_neg, map_one]; linarith [(abs_le.mp hx1).1],
      by rw [map_one]; linarith [(abs_le.mp hx1).2]⟩
  have hξ : |cst x| ≤ 1 := by
    by_contra hξ
    rw [not_le] at hξ
    have hm := isInf_sub_cst hxB
    have hsm := abs_lt_hC_of_isInf hm (show (0 : ℝ) < |cst x| - 1 by linarith)
    have : 1 < |x| := by
      have h1 : |hC (cst x)| ≤ |x| + |x - hC (cst x)| := by
        calc |hC (cst x)| = |x - (x - hC (cst x))| := by ring_nf
          _ ≤ |x| + |x - hC (cst x)| := abs_sub _ _
      rw [abs_hC] at h1
      have h2 : hC |cst x| - hC (|cst x| - 1) = 1 := by
        rw [← map_sub, show |cst x| - (|cst x| - 1) = 1 by ring, map_one]
      linarith
    linarith
  have hxsplit : hE x = hE (hC (cst x)) * hE (x - hC (cst x)) := by
    rw [← hE_add e hF (by rwa [abs_hC, ← map_one hC, hC_le_hC])
      (abs_le_one_of_isInf (isInf_sub_cst hxB)) (by rw [add_sub_cancel]; exact hx1),
      add_sub_cancel]
  have hlc : lc (hE x) = Real.exp (cst x) := by
    rw [hxsplit, hE_hC e he hξ]
    obtain ⟨hinf, -⟩ := hE_isInf e hF (isInf_sub_cst hxB)
    have := lc_mul_one_add (c := Real.exp (cst x)) hinf
    rwa [add_sub_cancel] at this
  have hlcu : lc u = 1 := by
    have := lc_mul_one_add (c := 1) hu1
    rwa [map_one, one_mul, add_sub_cancel] at this
  have hcx : cst x = 0 := by
    rw [hxu, hlcu] at hlc
    exact Real.exp_eq_one_iff _ |>.mp hlc.symm
  have hxI : IsInf x := isInf_of_cst_eq_zero hxB hcx
  refine ⟨hC (Real.log s) + x, isBdd_add (isBdd_hC _) hxI.isBdd, ?_⟩
  rw [expO_add e hF (isBdd_hC _) hxI.isBdd, expO_hC e he, expO_of_isInf hxI,
    Real.exp_log hspos, hxu, hbs]

include e he hF in
/-- **`exp` is a bijection of `𝒪` onto `U⁺`**; with `expO_add`, a group isomorphism
`(𝒪, +) → (U⁺, ·)`. -/
theorem bijOn_expO : Set.BijOn expO {a | IsBdd a} {b | IsUPos b} :=
  ⟨fun _ ha => isUPos_expO e hF ha, fun _ ha _ hb h => expO_injOn e hF ha hb h,
    fun _ hb => let ⟨a, ha, h⟩ := expO_surj e he hF hb; ⟨a, ha, h⟩⟩

include e he hF in
/-- `exp` agrees with the restricted exponential on `[-1, 1]`. -/
theorem expO_eq_hE {a : RealHahn} (ha : |a| ≤ 1) : expO a = hE a := by
  have haB : IsBdd a := by
    rw [isBdd_iff_mem, hahn_valuationSubring_iff]
    exact ⟨-1, 1, by rw [map_neg, map_one]; linarith [(abs_le.mp ha).1],
      by rw [map_one]; linarith [(abs_le.mp ha).2]⟩
  have hm := isInf_sub_cst haB
  have hc : |cst a| ≤ 1 := by
    by_contra hξ
    rw [not_le] at hξ
    have hsm := abs_lt_hC_of_isInf hm (show (0 : ℝ) < |cst a| - 1 by linarith)
    have h1 : |hC (cst a)| ≤ |a| + |a - hC (cst a)| := by
      calc |hC (cst a)| = |a - (a - hC (cst a))| := by ring_nf
        _ ≤ |a| + |a - hC (cst a)| := abs_sub _ _
    rw [abs_hC] at h1
    have h2 : hC |cst a| - hC (|cst a| - 1) = 1 := by
      rw [← map_sub, show |cst a| - (|cst a| - 1) = 1 by ring, map_one]
    linarith
  rw [expO_of_isBdd haB, ← hE_hC e he hc, ← hE_add e hF (by rwa [abs_hC, ← map_one hC, hC_le_hC])
    (abs_le_one_of_isInf hm) (by rw [add_sub_cancel]; exact ha), add_sub_cancel]

/-- **`log : U⁺ → 𝒪`**, the inverse of `exp`. -/
def logU (b : RealHahn) : RealHahn := Function.invFunOn expO {a | IsBdd a} b

include e he hF in
theorem isBdd_logU {b : RealHahn} (hb : IsUPos b) : IsBdd (logU b) :=
  Function.invFunOn_mem (let ⟨a, ha, h⟩ := expO_surj e he hF hb; ⟨a, ha, h⟩)

include e he hF in
theorem expO_logU {b : RealHahn} (hb : IsUPos b) : expO (logU b) = b :=
  Function.invFunOn_eq (let ⟨a, ha, h⟩ := expO_surj e he hF hb; ⟨a, ha, h⟩)

include e he hF in
theorem logU_expO {a : RealHahn} (ha : IsBdd a) : logU (expO a) = a :=
  expO_injOn e hF (isBdd_logU e he hF (isUPos_expO e hF ha)) ha
    (expO_logU e he hF (isUPos_expO e hF ha))

omit [LanD.Structure RealHahn] in
theorem isUPos_mul {b b' : RealHahn} (hb : IsUPos b) (hb' : IsUPos b') : IsUPos (b * b') :=
  ⟨mul_pos hb.1 hb'.1, by rw [ord_mul hb.1.ne' hb'.1.ne', hb.2, hb'.2, add_zero]⟩

include e he hF in
theorem logU_mul {b b' : RealHahn} (hb : IsUPos b) (hb' : IsUPos b') :
    logU (b * b') = logU b + logU b' := by
  apply expO_injOn e hF (isBdd_logU e he hF (isUPos_mul hb hb'))
    (isBdd_add (isBdd_logU e he hF hb) (isBdd_logU e he hF hb'))
  rw [expO_add e hF (isBdd_logU e he hF hb) (isBdd_logU e he hF hb'), expO_logU e he hF hb,
    expO_logU e he hF hb', expO_logU e he hF (isUPos_mul hb hb')]

include e he hF in
/-- **`log` extends the real logarithm.** -/
theorem logU_hC {r : ℝ} (hr : 0 < r) : logU (hC r) = hC (Real.log r) := by
  rw [← Real.exp_log hr, ← expO_hC e he, logU_expO e he hF (isBdd_hC _), Real.exp_log hr]

/-- **(1.2)** The power `b ^ a = exp(a log b)`, for `a ∈ 𝒪` and `b ∈ U⁺`. -/
def powU (a b : RealHahn) : RealHahn := expO (a * logU b)

include e he hF in
theorem isUPos_powU {a b : RealHahn} (ha : IsBdd a) (hb : IsUPos b) : IsUPos (powU a b) :=
  isUPos_expO e hF (isBdd_mul ha (isBdd_logU e he hF hb))

include e he hF in
theorem logU_powU {a b : RealHahn} (ha : IsBdd a) (hb : IsUPos b) :
    logU (powU a b) = a * logU b :=
  logU_expO e he hF (isBdd_mul ha (isBdd_logU e he hF hb))

include e he hF in
theorem powU_mul_right {a b b' : RealHahn} (ha : IsBdd a) (hb : IsUPos b) (hb' : IsUPos b') :
    powU a (b * b') = powU a b * powU a b' := by
  rw [powU, powU, powU, logU_mul e he hF hb hb', mul_add,
    expO_add e hF (isBdd_mul ha (isBdd_logU e he hF hb)) (isBdd_mul ha (isBdd_logU e he hF hb'))]

include e he hF in
theorem powU_add_left {a a' b : RealHahn} (ha : IsBdd a) (ha' : IsBdd a') (hb : IsUPos b) :
    powU (a + a') b = powU a b * powU a' b := by
  rw [powU, powU, powU, add_mul,
    expO_add e hF (isBdd_mul ha (isBdd_logU e he hF hb)) (isBdd_mul ha' (isBdd_logU e he hF hb))]

include e he hF in
theorem powU_powU {a a' b : RealHahn} (ha' : IsBdd a') (hb : IsUPos b) :
    powU a (powU a' b) = powU (a * a') b := by
  rw [powU, logU_powU e he hF ha' hb, powU, mul_assoc]

include e he hF in
theorem powU_one_left {b : RealHahn} (hb : IsUPos b) : powU 1 b = b := by
  rw [powU, one_mul, expO_logU e he hF hb]

include e he in
theorem powU_zero_left (b : RealHahn) : powU 0 b = 1 := by
  rw [powU, zero_mul, ← map_zero hC, expO_hC e he, Real.exp_zero, map_one]

include e he hF in
theorem powU_one_right (a : RealHahn) : powU a 1 = 1 := by
  have h1 : logU 1 = 0 := by
    rw [← map_one hC, logU_hC e he hF one_pos, Real.log_one, map_zero]
  rw [powU, h1, mul_zero, ← map_zero hC, expO_hC e he, Real.exp_zero, map_one]

include e he hF in
/-- On `K`, the power is the real power: `(hC r) ^ (hC c) = hC (r ^ c)` for `r > 0`. -/
theorem powU_hC_hC (c : ℝ) {r : ℝ} (hr : 0 < r) : powU (hC c) (hC r) = hC (r ^ c) := by
  rw [powU, logU_hC e he hF hr, ← map_mul, expO_hC e he, Real.rpow_def_of_pos hr, mul_comm]

include e he hF in
/-- `log(1 + ε) ∈ 𝔪` and `|log(1 + ε) - ε| ≤ 4 ε²` for `ε ∈ 𝔪`. -/
theorem logU_one_add {ε : RealHahn} (hε : IsInf ε) :
    IsInf (logU (1 + ε)) ∧ |logU (1 + ε) - ε| ≤ hC 4 * (ε * ε) := by
  have hu := isUPos_one_add hε
  set η := logU (1 + ε) with hη
  have hηB : IsBdd η := isBdd_logU e he hF hu
  have hexp : expO η = 1 + ε := expO_logU e he hF hu
  have hlc : lc (1 + ε) = 1 := by
    have := lc_mul_one_add (c := 1) hε
    rwa [map_one, one_mul] at this
  have hc : cst η = 0 := by
    have := lc_expO e hF hηB
    rw [hexp, hlc] at this
    exact (Real.exp_eq_one_iff _).mp this.symm
  have hηI : IsInf η := isInf_of_cst_eq_zero hηB hc
  refine ⟨hηI, ?_⟩
  have hE1 : hE η = 1 + ε := by rw [← expO_of_isInf hηI, hexp]
  have hb := abs_hE_sub_one_sub_le e hF (abs_le_one_of_isInf hηI)
  rw [hE1, show 1 + ε - 1 - η = -(η - ε) by ring, abs_neg] at hb
  -- `|η| ≤ 2 |ε|`
  have hsmall := abs_lt_hC_of_isInf hηI (show (0 : ℝ) < 1 / 2 by norm_num)
  have hηη : η * η = |η| * |η| := by rw [← abs_mul, abs_mul_self]
  have h12 : hC (1 / 2) * |η| = |η| / 2 := by
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, map_inv₀, show (2 : ℝ) = 1 + 1 by norm_num, map_add,
      map_one]; ring
  have hsq : η * η ≤ |η| / 2 := by
    rw [hηη, ← h12]
    exact mul_le_mul_of_nonneg_right hsmall.le (abs_nonneg _)
  have hle : |η| ≤ 2 * |ε| := by
    have : |η| ≤ |ε| + |η - ε| := by
      calc |η| = |ε + (η - ε)| := by ring_nf
        _ ≤ |ε| + |η - ε| := abs_add_le _ _
    linarith
  have h4 : hC 4 = 4 := by
    rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num, map_add, map_add, map_add, map_one]; ring
  rw [h4]
  have hεε : ε * ε = |ε| * |ε| := by rw [← abs_mul, abs_mul_self]
  rw [hηη] at hb
  rw [hεε]
  nlinarith [abs_nonneg η, abs_nonneg ε]

include e he hF in
/-- **The key estimate**: `|(1 + ε)^c - 1 - cε| ≤ (4|c| + 4c²) ε²` for `c ∈ K` and `ε ∈ 𝔪`. -/
theorem abs_powU_one_add_sub_le (c : ℝ) {ε : RealHahn} (hε : IsInf ε) :
    |powU (hC c) (1 + ε) - 1 - hC c * ε| ≤ hC (4 * |c| + 4 * c ^ 2) * (ε * ε) := by
  obtain ⟨hηI, hηε⟩ := logU_one_add e he hF hε
  set η := logU (1 + ε)
  have hcη : IsInf (hC c * η) := by rw [mul_comm]; exact isInf_mul hηI (isBdd_hC c)
  have hpow : powU (hC c) (1 + ε) = hE (hC c * η) := by rw [powU, expO_of_isInf hcη]
  have hb := abs_hE_sub_one_sub_le e hF (abs_le_one_of_isInf hcη)
  rw [hpow]
  have htri : |hE (hC c * η) - 1 - hC c * ε| ≤
      |hE (hC c * η) - 1 - hC c * η| + |hC c| * |η - ε| := by
    rw [← abs_mul]
    calc |hE (hC c * η) - 1 - hC c * ε|
        = |(hE (hC c * η) - 1 - hC c * η) + hC c * (η - ε)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have hηη : (hC c * η) * (hC c * η) = hC (c ^ 2) * (η * η) := by rw [map_pow]; ring
  have hηle : η * η ≤ hC 4 * (ε * ε) := by
    have hη2 : |η| ≤ 2 * |ε| := by
      have : |η| ≤ |ε| + |η - ε| := by
        calc |η| = |ε + (η - ε)| := by ring_nf
          _ ≤ |ε| + |η - ε| := abs_add_le _ _
      have hsm := abs_lt_hC_of_isInf hε (show (0 : ℝ) < 1 / 8 by norm_num)
      have h4 : hC 4 = 4 := by
        rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num, map_add, map_add, map_add, map_one]; ring
      have h8 : hC (1 / 8) * 4 = 1 / 2 := by
        rw [show (1 / 8 : ℝ) = 8⁻¹ by norm_num, map_inv₀,
          show (8 : ℝ) = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by norm_num]
        simp only [map_add, map_one]; ring
      have hεε : ε * ε = |ε| * |ε| := by rw [← abs_mul, abs_mul_self]
      rw [h4, hεε] at hηε
      nlinarith [abs_nonneg ε, abs_nonneg η, abs_nonneg (η - ε)]
    have h4 : hC 4 = 4 := by
      rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num, map_add, map_add, map_add, map_one]; ring
    have hq1 : η * η = |η| * |η| := by rw [← abs_mul, abs_mul_self]
    have hq2 : ε * ε = |ε| * |ε| := by rw [← abs_mul, abs_mul_self]
    rw [h4, hq1, hq2]
    nlinarith [abs_nonneg ε, abs_nonneg η, hη2]
  rw [hηη] at hb
  have hc2 : 0 ≤ hC (c ^ 2) := (hC_nonneg_iff _).mpr (sq_nonneg c)
  have habsc : |hC c| = hC |c| := abs_hC c
  rw [habsc] at htri
  have hc0 : 0 ≤ hC |c| := (hC_nonneg_iff _).mpr (abs_nonneg c)
  have hεε0 : 0 ≤ ε * ε := mul_self_nonneg ε
  have hsplit : hC (4 * |c| + 4 * c ^ 2) * (ε * ε) =
      hC (c ^ 2) * (hC 4 * (ε * ε)) + hC |c| * (hC 4 * (ε * ε)) := by
    rw [map_add, map_mul, map_mul]; ring
  rw [hsplit]
  calc |hE (hC c * η) - 1 - hC c * ε|
      ≤ |hE (hC c * η) - 1 - hC c * η| + hC |c| * |η - ε| := htri
    _ ≤ hC (c ^ 2) * (η * η) + hC |c| * (hC 4 * (ε * ε)) := by
        gcongr
    _ ≤ hC (c ^ 2) * (hC 4 * (ε * ε)) + hC |c| * (hC 4 * (ε * ε)) := by
        gcongr

end Exp

end PseudoExp.Section1
