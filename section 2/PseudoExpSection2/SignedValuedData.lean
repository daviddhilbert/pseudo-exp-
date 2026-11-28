module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The maps `vv`, `ac` and `π` of a model of `TKVF`

Definition 2.11 of the paper axiomatizes `TKVF` in the one-sorted language `L_TK`. Its axioms
(Ax. 2)–(Ax. 4) say how the three functions `vv`, `ac`, `π : VF → VF` and the subfield `K`
interact with the ordered field `VF`. This file records exactly those axioms, as the structure
`SignedValuedData`, and derives the algebraic facts of Section 2 that use nothing else:

* the paragraph after Remark 2.3: `ac(VF⁺) = K⁺`, so `ac a` and `vv a` have the same sign
  (`pos_ac_iff`, `sign_ac_eq_sign_vv`);
* Remark 2.3: `vv` is surjective onto `K^×` and `VF` is nontrivially valued (`vv_surjOn`,
  `exists_abs_vv_ne_one`);
* Remark 2.12: the equalizer of `ac` and `vv` is `π(K^×)·(1 + 𝔪)`, and the quotients
  `ac x / vv x` are exactly the elements of `K⁺` (`equalizer_eq`, `range_ac_div_vv`);
* Remark 2.17: `x ∈ K ↔ ac x = x` (`mem_K_iff_ac_eq`);
* Notation 2.16: properties of `lg` and of the binary coordinates `av` on `KΔ`.

The `L_T`-structure, the `T_exp`-structure, T-convexity and the power scheme are added on top of
this structure where they are needed.

## Encoding of the signed valuation

(Ax. 2) asks that `vv : VF^× → K^×`, extended by `vv 0 = 0`, be a signed valuation map. Here this
is encoded as: `vv` is multiplicative, monotone, takes nonzero values in `K` on nonzero arguments,
and `K` lies in `𝒪 = {x | |vv x| ≤ 1}`. Under these conditions `𝒪` is a convex valuation ring
(`abs_vv_add_le`), and the kernel of `vv` on `VF^×` is the group of its positive units. So `vv`
is the signed valuation of `(VF, 𝒪)` followed by an isomorphism of ordered groups from the signed
value group onto `K^×`. Conversely, every signed valuation followed by such an isomorphism has
these properties.
-/

public section

namespace PseudoExp.Section2

/-- The axioms (Ax. 2)–(Ax. 4) of Definition 2.11, without the power scheme in (Ax. 4).

* (Ax. 2) `vv : VF^× → K^×`, extended by `vv 0 = 0`, is a signed valuation map, and `K` is a
  subfield of `𝒪 = {x | |vv x| ≤ 1}`.
* (Ax. 3) `ac : VF^× → K^×`, extended by `ac 0 = 0`, is an angular component map: a group
  homomorphism with, for all units `a`, `b` of `𝒪`, `res (ac a) = res a`, `ac a = a` if
  `a ∈ K^×`, and `ac a = ac b` if `res a = res b`. The residue conditions are stated through the
  maximal ideal `𝔪 = {x | |vv x| < 1}`.
* (Ax. 4) `π : K^× → VF^×`, extended by `π x = 0` for `x ∉ K^×`, is a group homomorphism with
  `vv ∘ π = ac ∘ π = id`. -/
structure SignedValuedData (M : Type*) [Field M] [LinearOrder M] [IsStrictOrderedRing M] where
  /-- The predicate `K`, a subfield of `VF`. -/
  K : Subfield M
  /-- The signed valuation, with values in `K`. -/
  vv : M → M
  /-- The angular component map, with values in `K`. -/
  ac : M → M
  /-- The diagonal cross-section, defined on `K`. -/
  π : M → M
  vv_zero : vv 0 = 0
  vv_mem : ∀ x, x ≠ 0 → vv x ∈ K
  vv_ne_zero : ∀ x, x ≠ 0 → vv x ≠ 0
  vv_mul : ∀ x y, vv (x * y) = vv x * vv y
  vv_mono : Monotone vv
  abs_vv_le_one_of_mem : ∀ x ∈ K, |vv x| ≤ 1
  ac_zero : ac 0 = 0
  ac_mem : ∀ x, x ≠ 0 → ac x ∈ K
  ac_ne_zero : ∀ x, x ≠ 0 → ac x ≠ 0
  ac_mul : ∀ x y, ac (x * y) = ac x * ac y
  ac_res : ∀ a, |vv a| = 1 → |vv (ac a - a)| < 1
  ac_of_mem : ∀ a ∈ K, a ≠ 0 → ac a = a
  ac_congr : ∀ a b, |vv a| = 1 → |vv b| = 1 → |vv (a - b)| < 1 → ac a = ac b
  π_of_not_mem : ∀ x, x ∉ K → π x = 0
  π_zero : π 0 = 0
  π_mul : ∀ x ∈ K, ∀ y ∈ K, x ≠ 0 → y ≠ 0 → π (x * y) = π x * π y
  vv_π : ∀ x ∈ K, x ≠ 0 → vv (π x) = x
  ac_π : ∀ x ∈ K, x ≠ 0 → ac (π x) = x

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] (D : SignedValuedData M)

/-! ### The signed valuation -/

theorem vv_one : D.vv 1 = 1 := by
  have h := D.vv_mul 1 1
  rw [one_mul] at h
  have hne := D.vv_ne_zero 1 one_ne_zero
  exact (mul_eq_left₀ hne).mp h.symm

theorem vv_nonneg_of_nonneg {x : M} (hx : 0 ≤ x) : 0 ≤ D.vv x := by
  simpa [D.vv_zero] using D.vv_mono hx

theorem vv_nonpos_of_nonpos {x : M} (hx : x ≤ 0) : D.vv x ≤ 0 := by
  simpa [D.vv_zero] using D.vv_mono hx

theorem vv_pos {x : M} (hx : 0 < x) : 0 < D.vv x :=
  lt_of_le_of_ne (D.vv_nonneg_of_nonneg hx.le) (D.vv_ne_zero x hx.ne').symm

theorem vv_neg_of_neg {x : M} (hx : x < 0) : D.vv x < 0 :=
  lt_of_le_of_ne (D.vv_nonpos_of_nonpos hx.le) (D.vv_ne_zero x hx.ne)

theorem vv_neg_one : D.vv (-1) = -1 := by
  have hsq : D.vv (-1) * D.vv (-1) = 1 := by
    rw [← D.vv_mul, neg_one_mul, neg_neg, D.vv_one]
  have hneg : D.vv (-1) < 0 := D.vv_neg_of_neg (by norm_num)
  have h : (D.vv (-1) - 1) * (D.vv (-1) + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · linarith

theorem vv_neg (x : M) : D.vv (-x) = -D.vv x := by
  rw [show -x = -1 * x by ring, D.vv_mul, D.vv_neg_one, neg_one_mul]

theorem vv_abs (x : M) : D.vv |x| = |D.vv x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (D.vv_nonneg_of_nonneg hx)]
  · rw [abs_of_nonpos hx, abs_of_nonpos (D.vv_nonpos_of_nonpos hx), D.vv_neg]

theorem vv_inv {x : M} (hx : x ≠ 0) : D.vv x⁻¹ = (D.vv x)⁻¹ := by
  have h := D.vv_mul x x⁻¹
  rw [mul_inv_cancel₀ hx, D.vv_one] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

theorem vv_div {x y : M} (hy : y ≠ 0) : D.vv (x / y) = D.vv x / D.vv y := by
  rw [div_eq_mul_inv, D.vv_mul, D.vv_inv hy, div_eq_mul_inv]

/-- A nonzero element of `K` has value `±1`. -/
theorem abs_vv_of_mem {k : M} (hk : k ∈ D.K) (hk0 : k ≠ 0) : |D.vv k| = 1 := by
  have h1 := D.abs_vv_le_one_of_mem k hk
  have h2 := D.abs_vv_le_one_of_mem k⁻¹ (D.K.inv_mem hk)
  rw [D.vv_inv hk0, abs_inv] at h2
  have hpos : 0 < |D.vv k| := abs_pos.mpr (D.vv_ne_zero k hk0)
  have : 1 ≤ |D.vv k| := by
    rwa [inv_le_one₀ hpos] at h2
  exact le_antisymm h1 this

/-- A positive element of `K` has value `1`. -/
theorem vv_of_mem_of_pos {k : M} (hk : k ∈ D.K) (hk0 : 0 < k) : D.vv k = 1 := by
  have h := D.abs_vv_of_mem hk hk0.ne'
  rwa [abs_of_pos (D.vv_pos hk0)] at h

theorem vv_two : D.vv 2 = 1 :=
  D.vv_of_mem_of_pos (ofNat_mem D.K 2) two_pos

/-- The ultrametric inequality, derived from monotonicity. -/
theorem abs_vv_add_le (x y : M) : |D.vv (x + y)| ≤ max |D.vv x| |D.vv y| := by
  have key : ∀ a b : M, |a| ≤ |b| → |D.vv (a + b)| ≤ |D.vv b| := by
    intro a b hab
    have h1 : |a + b| ≤ 2 * |b| := by
      calc |a + b| ≤ |a| + |b| := abs_add_le a b
        _ ≤ 2 * |b| := by linarith
    have h2 := D.vv_mono h1
    rwa [D.vv_abs, D.vv_mul, D.vv_two, one_mul, D.vv_abs] at h2
  rcases le_total |x| |y| with h | h
  · exact (key x y h).trans (le_max_right _ _)
  · rw [add_comm]; exact (key y x h).trans (le_max_left _ _)

/-- `1 + 𝔪` consists of elements of value `1`. -/
theorem vv_one_add {m : M} (hm : |D.vv m| < 1) : D.vv (1 + m) = 1 := by
  have hle : |D.vv (1 + m)| ≤ 1 := by
    have := D.abs_vv_add_le 1 m
    rw [D.vv_one, abs_one] at this
    exact this.trans (max_le le_rfl hm.le)
  have hge : 1 ≤ |D.vv (1 + m)| := by
    have := D.abs_vv_add_le (1 + m) (-m)
    rw [add_neg_cancel_right, D.vv_one, abs_one, D.vv_neg, abs_neg] at this
    rcases le_max_iff.mp this with h | h
    · exact h
    · exact absurd h (not_le.mpr hm)
  have hpos : 0 < 1 + m := by
    by_contra hcon
    have hm1 : |(1 : M)| ≤ |m| := by
      rw [abs_one]
      have : m ≤ -1 := by linarith [not_lt.mp hcon]
      rw [abs_of_neg (by linarith)]; linarith
    have := D.vv_mono hm1
    rw [D.vv_abs, D.vv_abs, D.vv_one, abs_one] at this
    exact absurd hm (not_lt.mpr this)
  have h := le_antisymm hle hge
  rwa [abs_of_pos (D.vv_pos hpos)] at h

/-- If `x` is smaller than `y` in value, then `x + y` has the value of `y`. -/
theorem vv_add_eq_of_lt {x y : M} (h : |D.vv x| < |D.vv y|) : D.vv (x + y) = D.vv y := by
  have hy : y ≠ 0 := by
    rintro rfl; rw [D.vv_zero, abs_zero] at h; exact absurd h (not_lt.mpr (abs_nonneg _))
  have hvy : 0 < |D.vv y| := abs_pos.mpr (D.vv_ne_zero y hy)
  have hm : |D.vv (x / y)| < 1 := by
    rw [D.vv_div hy, abs_div, div_lt_one hvy]; exact h
  have : x + y = y * (1 + x / y) := by field_simp; ring
  rw [this, D.vv_mul, D.vv_one_add hm, mul_one]

/-- `K ∩ 𝔪 = {0}`. -/
theorem eq_zero_of_mem_of_abs_vv_lt {k : M} (hk : k ∈ D.K) (hm : |D.vv k| < 1) : k = 0 := by
  by_contra h0
  rw [D.abs_vv_of_mem hk h0] at hm
  exact lt_irrefl _ hm

/-! ### The cross-section -/

theorem π_ne_zero {c : M} (hc : c ∈ D.K) (hc0 : c ≠ 0) : D.π c ≠ 0 := by
  intro h
  have := D.vv_π c hc hc0
  rw [h, D.vv_zero] at this
  exact hc0 this.symm

/-- Remark 2.3: `vv` maps `VF^×` onto `K^×`. -/
theorem vv_surjOn : Set.SurjOn D.vv {x | x ≠ 0} {c | c ∈ D.K ∧ c ≠ 0} := by
  rintro c ⟨hc, hc0⟩
  exact ⟨D.π c, D.π_ne_zero hc hc0, D.vv_π c hc hc0⟩

/-- Remark 2.3: `VF` is nontrivially valued. -/
theorem exists_abs_vv_ne_one : ∃ x, x ≠ 0 ∧ |D.vv x| ≠ 1 := by
  refine ⟨D.π 2, D.π_ne_zero (ofNat_mem D.K 2) two_ne_zero, ?_⟩
  rw [D.vv_π 2 (ofNat_mem D.K 2) two_ne_zero, abs_two]
  norm_num

theorem π_one : D.π 1 = 1 := by
  have h := D.π_mul 1 D.K.one_mem 1 D.K.one_mem one_ne_zero one_ne_zero
  rw [one_mul] at h
  exact (mul_eq_left₀ (D.π_ne_zero D.K.one_mem one_ne_zero)).mp h.symm

theorem π_neg_one : D.π (-1) = -1 := by
  have hm : (-1 : M) ∈ D.K := D.K.neg_mem D.K.one_mem
  have hsq : D.π (-1) * D.π (-1) = 1 := by
    rw [← D.π_mul _ hm _ hm (by norm_num) (by norm_num), neg_one_mul, neg_neg, D.π_one]
  have hneg : D.π (-1) < 0 := by
    by_contra h
    have := D.vv_nonneg_of_nonneg (not_lt.mp h)
    rw [D.vv_π _ hm (by norm_num)] at this
    norm_num at this
  have h : (D.π (-1) - 1) * (D.π (-1) + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · linarith

theorem π_neg {c : M} (hc : c ∈ D.K) (hc0 : c ≠ 0) : D.π (-c) = -D.π c := by
  have hm : (-1 : M) ∈ D.K := D.K.neg_mem D.K.one_mem
  rw [show -c = -1 * c by ring, D.π_mul _ hm _ hc (by norm_num) hc0, D.π_neg_one, neg_one_mul]

/-! ### The angular component -/

theorem ac_one : D.ac 1 = 1 := D.ac_of_mem 1 D.K.one_mem one_ne_zero

/-- `ac` is trivial on `1 + 𝔪`. -/
theorem ac_one_add {m : M} (hm : |D.vv m| < 1) : D.ac (1 + m) = 1 := by
  have h := D.ac_congr (1 + m) 1 (by rw [D.vv_one_add hm, abs_one]) (by rw [D.vv_one, abs_one])
    (by rwa [add_sub_cancel_left])
  rwa [D.ac_one] at h

/-- The angular component of a positive unit is positive. -/
theorem ac_pos_of_vv_eq_one {u : M} (hu : D.vv u = 1) : 0 < D.ac u := by
  have hu0 : u ≠ 0 := by rintro rfl; rw [D.vv_zero] at hu; exact zero_ne_one hu
  have hupos : 0 < u := by
    rcases lt_or_gt_of_ne hu0 with h | h
    · have := D.vv_neg_of_neg h; rw [hu] at this; norm_num at this
    · exact h
  have hres := D.ac_res u (by rw [hu, abs_one])
  rcases lt_or_gt_of_ne (D.ac_ne_zero u hu0) with h | h
  · exfalso
    have hle : u ≤ u - D.ac u := by linarith
    have := D.vv_mono hle
    rw [hu] at this
    have habs : |D.vv (D.ac u - u)| = D.vv (u - D.ac u) := by
      rw [show D.ac u - u = -(u - D.ac u) by ring, D.vv_neg, abs_neg,
        abs_of_nonneg (by linarith)]
    rw [habs] at hres
    exact absurd hres (not_lt.mpr this)
  · exact h

/-- Every nonzero element is `π (vv x)` times a positive unit. -/
theorem vv_div_π_vv {x : M} (hx : x ≠ 0) : D.vv (x / D.π (D.vv x)) = 1 := by
  have hc := D.vv_mem x hx
  have hc0 := D.vv_ne_zero x hx
  rw [D.vv_div (D.π_ne_zero hc hc0), D.vv_π _ hc hc0, div_self hc0]

theorem ac_div_π_vv {x : M} (hx : x ≠ 0) : D.ac (x / D.π (D.vv x)) = D.ac x / D.vv x := by
  have hc := D.vv_mem x hx
  have hc0 := D.vv_ne_zero x hx
  have hπ := D.π_ne_zero hc hc0
  have h := D.ac_mul (x / D.π (D.vv x)) (D.π (D.vv x))
  rw [div_mul_cancel₀ x hπ, D.ac_π _ hc hc0] at h
  rw [h, mul_div_cancel_right₀ _ hc0]

/-- The quotient `ac x / vv x` is a positive element of `K`. -/
theorem ac_div_vv_pos {x : M} (hx : x ≠ 0) : 0 < D.ac x / D.vv x := by
  rw [← D.ac_div_π_vv hx]
  exact D.ac_pos_of_vv_eq_one (D.vv_div_π_vv hx)

/-- The paragraph after Remark 2.3: `ac(VF⁺) = K⁺`. -/
theorem pos_ac_iff {x : M} (hx : x ≠ 0) : 0 < D.ac x ↔ 0 < x := by
  have hq := D.ac_div_vv_pos hx
  constructor
  · intro h
    by_contra hneg
    have hlt : x < 0 := lt_of_le_of_ne (not_lt.mp hneg) hx
    have := D.vv_neg_of_neg hlt
    have : D.ac x / D.vv x < 0 := div_neg_of_pos_of_neg h this
    linarith
  · intro h
    have hv := D.vv_pos h
    have := mul_pos hq hv
    rwa [div_mul_cancel₀ _ (D.vv_ne_zero x hx)] at this

/-- The paragraph after Remark 2.3: `ac a` and `vv a` have the same sign. -/
theorem sign_ac_eq_sign_vv (x : M) : SignType.sign (D.ac x) = SignType.sign (D.vv x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [D.ac_zero, D.vv_zero]
  · rcases lt_or_gt_of_ne hx with h | h
    · have hac : D.ac x < 0 := by
        rcases lt_or_gt_of_ne (D.ac_ne_zero x hx) with h' | h'
        · exact h'
        · exact absurd ((D.pos_ac_iff hx).mp h') (not_lt.mpr h.le)
      rw [sign_neg hac, sign_neg (D.vv_neg_of_neg h)]
    · rw [sign_pos ((D.pos_ac_iff hx).mpr h), sign_pos (D.vv_pos h)]

/-- Remark 2.17: `K(x)` is equivalent to `ac x = x`. -/
theorem mem_K_iff_ac_eq (x : M) : x ∈ D.K ↔ D.ac x = x := by
  constructor
  · intro hx
    rcases eq_or_ne x 0 with rfl | h0
    · exact D.ac_zero
    · exact D.ac_of_mem x hx h0
  · intro h
    rcases eq_or_ne x 0 with rfl | h0
    · exact D.K.zero_mem
    · rw [← h]; exact D.ac_mem x h0

/-! ### Remark 2.12 -/

/-- Remark 2.12: the equalizer of `ac` and `vv` on `VF^×` is `π(K^×)·(1 + 𝔪)`. -/
theorem equalizer_eq :
    {x : M | x ≠ 0 ∧ D.ac x = D.vv x} =
      {x | ∃ c ∈ D.K, c ≠ 0 ∧ ∃ m, |D.vv m| < 1 ∧ x = D.π c * (1 + m)} := by
  ext x
  constructor
  · rintro ⟨hx, heq⟩
    have hc := D.vv_mem x hx
    have hc0 := D.vv_ne_zero x hx
    have hπ := D.π_ne_zero hc hc0
    set u := x / D.π (D.vv x) with hu
    have hvu : D.vv u = 1 := D.vv_div_π_vv hx
    have hacu : D.ac u = 1 := by rw [hu, D.ac_div_π_vv hx, heq, div_self hc0]
    refine ⟨D.vv x, hc, hc0, u - 1, ?_, ?_⟩
    · have := D.ac_res u (by rw [hvu, abs_one])
      rwa [hacu, show (1 : M) - u = -(u - 1) by ring, D.vv_neg, abs_neg] at this
    · rw [add_sub_cancel, hu, mul_div_cancel₀ x hπ]
  · rintro ⟨c, hc, hc0, m, hm, rfl⟩
    have hπ := D.π_ne_zero hc hc0
    have h1m : 1 + m ≠ 0 := by
      intro h; have := D.vv_one_add hm; rw [h, D.vv_zero] at this; exact zero_ne_one this
    refine ⟨mul_ne_zero hπ h1m, ?_⟩
    rw [D.ac_mul, D.vv_mul, D.ac_π c hc hc0, D.vv_π c hc hc0, D.ac_one_add hm,
      D.vv_one_add hm]

/-- Remark 2.12: the quotients `ac x / vv x`, `x ∈ VF^×`, are exactly the elements of `K⁺`.
So the coequalizer of `ac` and `vv` is the sign map `K^× → {±1}`. -/
theorem range_ac_div_vv :
    {k : M | ∃ x, x ≠ 0 ∧ D.ac x / D.vv x = k} = {k | k ∈ D.K ∧ 0 < k} := by
  ext k
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨D.K.div_mem (D.ac_mem x hx) (D.vv_mem x hx), D.ac_div_vv_pos hx⟩
  · rintro ⟨hk, hk0⟩
    refine ⟨k, hk0.ne', ?_⟩
    rw [D.ac_of_mem k hk hk0.ne', D.vv_of_mem_of_pos hk hk0, div_one]

end SignedValuedData

end PseudoExp.Section2
