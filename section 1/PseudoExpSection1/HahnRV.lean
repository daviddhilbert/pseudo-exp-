module

public import PseudoExpSection1.HahnModel
public import PseudoExpSection2.RVBridge
public import PseudoExpSection2.TKVFModels
public import Section2.LeadingTermOrder

/-!
# P4, P5: `RV`, its order, `Γ ≅ ℝ^×`, and the `TCVF`-model

Section 1 of the paper, on `𝕄 = ℝ((t^ℝ))` with the valuation ring `𝒪 = {ord ≥ 0}` (`hahnRing`):

* **P4.** `RV = 𝕄^× / (1 + 𝔪)`: two series have the same `rv` exactly when they have the same
  leading term (`rv_eq_rv_iff_leading`). `RV ≅ ℝ ⊕ ℝ^×` through `a_q t^q ↦ (q, a_q)`
  (`hahnRVEquiv`), and to the subgroup of leading terms of `𝕄^×` (`rvLeadingTermsEquiv`). The order of `𝕄` induces the corrected order on `RV` (`rv_lt_rv_iff_pairLt`):
  - every element with negative second coordinate is below every element with positive second
    coordinate;
  - on the positive branch the exponents are compared in reverse;
  - on the negative branch they are compared directly;
  - this is not the lexicographic order (`rv_t_lt_rv_one`).
* **P5.** `Γ = RV / ℝ⁺ ≅ ℝ^×` through `(q, a) ↦ sgn(a) e^{-q}` (`hahnGammaEquiv`). Here `ℝ⁺` is the
  image of the positive constants (`posResidues`), a convex subgroup (`mem_posResidues_of_le_le`).
  The map is order preserving (`gamma_le_of_le`), and composed with `rv` it is the signed valuation
  `vv` (`hC_gamma_rv`). With Section 2's `exists_canonical_TCVF` the Hahn field is a `TCVF`-model
  (`hahn_TCVF`).

Written for `HahnSeries ℝ ℝ`; it corresponds to generalized Euler's `ℚ`-version in section 2,
`HahnExample.lean`: `rv_eq_rv_iff_leading` to `hahn_rv_eq_iff_leading_pair`, `leadingHom` and
`hahnRVEquiv` to `hahnLeadingCoordinates` and its `hahnRVEquiv`, `rv_lt_rv_iff_pairLt` to
`hahn_rv_single_lt_iff`, `gammaHom` to `hahnSignedValue`.
-/

@[expose] public section

noncomputable section

set_option linter.style.haveILetI false

namespace PseudoExp.Section1

open FirstOrder FirstOrder.Language GeneralizedEuler.Section2 PseudoExp.Section2 HahnSeries

/-- The units of `ℝ((t^ℝ))` commute. (Instance search does not find this through the `Lex`
synonym, which blocks the normality of subgroups of the units.) -/
instance : IsMulCommutative RealHahnˣ := ⟨⟨fun a b => mul_comm a b⟩⟩

/-- The valuation ring `𝒪 = {x | |vv x| ≤ 1}` of `ℝ((t^ℝ))`, that is, `{x = 0 ∨ ord x ≥ 0}`. -/
abbrev hahnRing : ValuationSubring RealHahn := hahnSignedValuedData.valuationSubring

theorem hahnRing_isOrderConvex : IsOrderConvex hahnRing :=
  hahnSignedValuedData.ordConnected_valuationSubring

/-! ### Leading terms -/

theorem co_sub_lt_of_lt {x y : RealHahn} {i : ℝ} (hi : i < ord (x - y)) : co x i = co y i := by
  by_cases hxy : x - y = 0
  · rw [sub_eq_zero.mp hxy]
  have := co_eq_zero_of_lt_ord hxy hi
  rw [co_sub] at this
  linarith

/-- **Same leading term.** For nonzero `x`, `y`: `x - y` is smaller than `y` (or zero) exactly when
`x` and `y` have the same leading exponent and leading coefficient. -/
theorem leading_eq_iff {x y : RealHahn} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x - y = 0 ∨ ord y < ord (x - y)) ↔ ord x = ord y ∧ lc x = lc y := by
  constructor
  · rintro (h | h)
    · rw [sub_eq_zero.mp h]; exact ⟨rfl, rfl⟩
    · have hlow : ∀ i < ord y, co x i = 0 := fun i hi => by
        rw [co_sub_lt_of_lt (hi.trans h)]; exact co_eq_zero_of_lt_ord hy hi
      have hco : co x (ord y) = lc y := by
        rw [co_sub_lt_of_lt h, lc_eq_co_ord]
      obtain ⟨h1, h2⟩ := ord_lc_of_co (by rw [hco]; exact lc_ne_zero hy) hlow
      exact ⟨h1, h2.trans hco⟩
  · rintro ⟨h1, h2⟩
    by_cases hxy : x - y = 0
    · exact Or.inl hxy
    right
    by_contra hle
    rw [not_lt] at hle
    have hz : co (x - y) (ord (x - y)) ≠ 0 := by rw [← lc_eq_co_ord]; exact lc_ne_zero hxy
    apply hz
    rcases hle.lt_or_eq with hlt | heq
    · rw [co_sub, co_eq_zero_of_lt_ord hx (h1 ▸ hlt), co_eq_zero_of_lt_ord hy hlt]; ring
    · rw [co_sub, heq, ← h1, ← lc_eq_co_ord, h1, ← lc_eq_co_ord, h2]; ring

theorem hvv_div (a b : RealHahn) : hvv (a / b) = hvv a / hvv b := by
  by_cases hb : b = 0
  · simp [hb]
  rw [eq_div_iff (hvv_ne_zero hb), ← hvv_mul, div_mul_cancel₀ _ hb]

theorem abs_hvv_lt_abs_hvv_iff {a b : RealHahn} (hb : b ≠ 0) :
    |hvv a| < |hvv b| ↔ a = 0 ∨ ord b < ord a := by
  by_cases ha : a = 0
  · simp only [ha, hvv_zero, abs_zero, true_or, iff_true]
    exact abs_pos.mpr (hvv_ne_zero hb)
  rw [abs_hvv ha, abs_hvv hb, hC_lt_hC, Real.exp_lt_exp, neg_lt_neg_iff]
  simp [ha]

/-- **P4. Two series have the same `rv` exactly when they have the same leading term.** -/
theorem rv_eq_rv_iff_leading {x y : RealHahn} (hx : x ≠ 0) (hy : y ≠ 0) :
    rv hahnRing x = rv hahnRing y ↔ ord x = ord y ∧ lc x = lc y := by
  rw [rv_eq_rv_iff hahnRing hy, ValuationSubring.mem_nonunits_iff,
    hahnSignedValuedData.valuation_lt_one_iff]
  change |hvv ((x - y) / y)| < 1 ↔ _
  rw [hvv_div, abs_div, div_lt_one (abs_pos.mpr (hvv_ne_zero hy)), abs_hvv_lt_abs_hvv_iff hy,
    leading_eq_iff hx hy]

/-! ### `RV ≅ ℝ ⊕ ℝ^×` -/

theorem ord_one : ord 1 = 0 := by
  rw [← map_one hC, ord_hC one_ne_zero]

theorem lc_one : lc 1 = 1 := by
  rw [← map_one hC, lc_hC]

/-- The leading term `a_q t^q ↦ (q, a_q)`, on the units of `ℝ((t^ℝ))`. -/
def leadingHom : RealHahnˣ →* Multiplicative ℝ × ℝˣ where
  toFun u := (Multiplicative.ofAdd (ord (u : RealHahn)), Units.mk0 (lc u) (lc_ne_zero u.ne_zero))
  map_one' := by
    ext
    · simp [ord_one]
    · simp [lc_one]
  map_mul' u v := by
    ext
    · simp [ord_mul u.ne_zero v.ne_zero, ofAdd_add]
    · simp [lc_mul]

theorem leadingHom_apply (u : RealHahnˣ) :
    leadingHom u =
      (Multiplicative.ofAdd (ord (u : RealHahn)), Units.mk0 (lc u) (lc_ne_zero u.ne_zero)) := rfl

theorem leadingHom_surjective : Function.Surjective leadingHom := by
  rintro ⟨q, c⟩
  have hs : toLex (single (Multiplicative.toAdd q) (c : ℝ)) ≠ 0 := by
    simp
  refine ⟨Units.mk0 _ hs, ?_⟩
  rw [leadingHom_apply]
  ext
  · simp [ord_single _ c.ne_zero]
  · simp [lc_single]

theorem ker_leadingHom : leadingHom.ker = hahnRing.principalUnitGroup := by
  ext u
  rw [MonoidHom.mem_ker, ValuationSubring.mem_principalUnitGroup_iff,
    hahnSignedValuedData.valuation_lt_one_iff]
  change _ ↔ |hvv ((u : RealHahn) - 1)| < 1
  rw [abs_hvv_lt_one_iff]
  have h := leading_eq_iff u.ne_zero one_ne_zero
  rw [ord_one] at h
  rw [h, lc_one, leadingHom_apply]
  simp [Prod.ext_iff, Units.ext_iff]

/-- **P4. `RV ≅ ℝ ⊕ ℝ^×`**, through `rv(a_q t^q) ↦ (q, a_q)`. -/
def hahnRVEquiv : RV hahnRing ≃* Multiplicative ℝ × ℝˣ :=
  (QuotientGroup.quotientMulEquivOfEq ker_leadingHom.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective leadingHom leadingHom_surjective)

theorem hahnRVEquiv_rvUnit (u : RealHahnˣ) : hahnRVEquiv (rvUnit hahnRing u) = leadingHom u := rfl

/-- The monomial `a t^q` of `(q, a)`, as a unit of `ℝ((t^ℝ))`. -/
def monoHom : Multiplicative ℝ × ℝˣ →* RealHahnˣ where
  toFun p := Units.mk0 (toLex (single (Multiplicative.toAdd p.1) (p.2 : ℝ))) (by simp)
  map_one' := by
    ext
    simp
  map_mul' p p' := by
    ext
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, Units.val_mul, Units.val_mk0]
    change _ = toLex (single (Multiplicative.toAdd p.1) (p.2 : ℝ) *
      single (Multiplicative.toAdd p'.1) (p'.2 : ℝ))
    rw [single_mul_single]

theorem leadingHom_monoHom (p : Multiplicative ℝ × ℝˣ) : leadingHom (monoHom p) = p := by
  rw [leadingHom_apply]
  ext
  · simp [monoHom, ord_single _ p.2.ne_zero]
  · simp [monoHom, lc_single]

theorem monoHom_injective : Function.Injective monoHom :=
  Function.LeftInverse.injective leadingHom_monoHom

/-- The subgroup of leading terms `a t^q` (`a ≠ 0`) of `ℝ((t^ℝ))^×`. -/
def leadingTerms : Subgroup RealHahnˣ := monoHom.range

/-- **P4. `RV` is isomorphic to the group of leading terms**: `rv(x) ↦ a_q t^q`. -/
noncomputable def rvLeadingTermsEquiv : RV hahnRing ≃* leadingTerms :=
  hahnRVEquiv.trans (MonoidHom.ofInjective monoHom_injective)

theorem rvLeadingTermsEquiv_rvUnit (u : RealHahnˣ) :
    ((rvLeadingTermsEquiv (rvUnit hahnRing u) : RealHahnˣ) : RealHahn) =
      toLex (single (ord (u : RealHahn)) (lc u)) :=
  rfl

/-! ### The order on `RV` -/

/-- The corrected order on `ℝ ⊕ ℝ^×`: negative second coordinates below positive ones; on the
positive branch, `(q, a) < (r, b)` iff `q > r`, or `q = r` and `a < b`; on the negative branch,
iff `q < r`, or `q = r` and `a < b`. -/
def PairLt (p p' : ℝ × ℝ) : Prop :=
  (p.2 < 0 ∧ 0 < p'.2) ∨ (0 < p.2 ∧ 0 < p'.2 ∧ (p'.1 < p.1 ∨ (p.1 = p'.1 ∧ p.2 < p'.2))) ∨
    (p.2 < 0 ∧ p'.2 < 0 ∧ (p.1 < p'.1 ∨ (p.1 = p'.1 ∧ p.2 < p'.2)))

theorem lc_ord_sub_of_ord_lt {x y : RealHahn} (hx : x ≠ 0) (h : ord x < ord y ∨ y = 0) :
    ord (y - x) = ord x ∧ lc (y - x) = -lc x := by
  have hyx : ∀ i, i ≤ ord x → co y i = 0 := fun i hi => by
    rcases h with h | h
    · by_cases hy0 : y = 0
      · rw [hy0, co_zero]
      exact co_eq_zero_of_lt_ord hy0 (hi.trans_lt h)
    · rw [h, co_zero]
  have hco : co (y - x) (ord x) = -lc x := by rw [co_sub, hyx _ le_rfl, lc_eq_co_ord]; ring
  have hlow : ∀ i < ord x, co (y - x) i = 0 := fun i hi => by
    rw [co_sub, hyx _ hi.le, co_eq_zero_of_lt_ord hx hi]; ring
  obtain ⟨h1, h2⟩ := ord_lc_of_co (by rw [hco]; exact neg_ne_zero.mpr (lc_ne_zero hx)) hlow
  exact ⟨h1, h2.trans hco⟩

theorem lc_ord_sub_of_ord_eq {x y : RealHahn} (hx : x ≠ 0) (hy : y ≠ 0) (h : ord x = ord y)
    (hl : lc x ≠ lc y) : ord (y - x) = ord x ∧ lc (y - x) = lc y - lc x := by
  have hco : co (y - x) (ord x) = lc y - lc x := by
    rw [co_sub, lc_eq_co_ord x, lc_eq_co_ord y, h]
  have hlow : ∀ i < ord x, co (y - x) i = 0 := fun i hi => by
    rw [co_sub, co_eq_zero_of_lt_ord hx hi, co_eq_zero_of_lt_ord hy (h ▸ hi)]; ring
  obtain ⟨h1, h2⟩ := ord_lc_of_co (by rw [hco]; exact sub_ne_zero.mpr hl.symm) hlow
  exact ⟨h1, h2.trans hco⟩

/-- **P4. The order induced on `RV`** is the corrected order on the leading pairs. -/
theorem rv_lt_rv_iff_pairLt {x y : RealHahn} (hx : x ≠ 0) (hy : y ≠ 0) :
    letI := rvLinearOrder hahnRing hahnRing_isOrderConvex
    rv hahnRing x < rv hahnRing y ↔ PairLt (ord x, lc x) (ord y, lc y) := by
  letI := rvLinearOrder hahnRing hahnRing_isOrderConvex
  rw [rv_lt_rv_iff hahnRing hahnRing_isOrderConvex, Ne, rv_eq_rv_iff_leading hx hy, ← sub_pos,
    pos_iff_lc_pos]
  have hlx := lc_ne_zero hx
  have hly := lc_ne_zero hy
  simp only [PairLt]
  rcases lt_trichotomy (ord x) (ord y) with h | h | h
  · rw [(lc_ord_sub_of_ord_lt hx (Or.inl h)).2, neg_pos]
    constructor
    · rintro ⟨hl, -⟩
      rcases lt_or_gt_of_ne hly with hb | hb
      · exact Or.inr (Or.inr ⟨hl, hb, Or.inl h⟩)
      · exact Or.inl ⟨hl, hb⟩
    · rintro (⟨hl, -⟩ | ⟨-, -, hr | ⟨he, -⟩⟩ | ⟨hl, -, -⟩)
      · exact ⟨hl, fun h' => absurd h'.1 h.ne⟩
      · exact absurd hr (not_lt.mpr h.le)
      · exact absurd he h.ne
      · exact ⟨hl, fun h' => absurd h'.1 h.ne⟩
  · by_cases hl : lc x = lc y
    · constructor
      · rintro ⟨-, hne⟩
        exact absurd ⟨h, hl⟩ hne
      · rintro (⟨h1, h2⟩ | ⟨-, -, h3 | ⟨-, h3⟩⟩ | ⟨-, -, h3 | ⟨-, h3⟩⟩) <;> linarith
    · rw [(lc_ord_sub_of_ord_eq hx hy h hl).2, sub_pos]
      simp only [hl, h, and_false, not_false_eq_true, and_true, lt_irrefl, true_and, false_or]
      constructor
      · intro hab
        rcases lt_or_gt_of_ne hlx with ha | ha
        · rcases lt_or_gt_of_ne hly with hb | hb
          · exact Or.inr (Or.inr ⟨ha, hb, hab⟩)
          · exact Or.inl ⟨ha, hb⟩
        · exact Or.inr (Or.inl ⟨ha, by linarith, hab⟩)
      · rintro (⟨ha, hb⟩ | ⟨-, -, hab⟩ | ⟨-, -, hab⟩)
        · linarith
        · exact hab
        · exact hab
  · rw [show y - x = -(x - y) by ring, lc_neg, (lc_ord_sub_of_ord_lt hy (Or.inl h)).2, neg_neg]
    constructor
    · rintro ⟨hl, -⟩
      rcases lt_or_gt_of_ne hlx with ha | ha
      · exact Or.inl ⟨ha, hl⟩
      · exact Or.inr (Or.inl ⟨ha, hl, Or.inl h⟩)
    · rintro (⟨-, hl⟩ | ⟨-, hl, -⟩ | ⟨-, -, hr | ⟨he, -⟩⟩)
      · exact ⟨hl, fun h' => absurd h'.1 h.ne'⟩
      · exact ⟨hl, fun h' => absurd h'.1 h.ne'⟩
      · exact absurd hr (not_lt.mpr h.le)
      · exact absurd he h.ne'

/-- **P4. The order on `RV` is not lexicographic**: `rv(t) < rv(1)`, although the leading pair
`(1, 1)` of `t` is lexicographically above the pair `(0, 1)` of `1`. -/
theorem rv_t_lt_rv_one :
    letI := rvLinearOrder hahnRing hahnRing_isOrderConvex
    rv hahnRing (toLex (single (1 : ℝ) (1 : ℝ))) < rv hahnRing 1 ∧
      toLex ((0 : ℝ), (1 : ℝ)) < toLex ((1 : ℝ), (1 : ℝ)) := by
  letI := rvLinearOrder hahnRing hahnRing_isOrderConvex
  have ht : toLex (single (1 : ℝ) (1 : ℝ)) ≠ 0 := by simp
  refine ⟨?_, ?_⟩
  · rw [rv_lt_rv_iff_pairLt ht one_ne_zero, ord_single _ one_ne_zero, lc_single, ord_one, lc_one]
    exact Or.inr (Or.inl ⟨one_pos, one_pos, Or.inl one_pos⟩)
  · exact Prod.Lex.lt_iff.mpr (Or.inl one_pos)

/-! ### `Γ = RV / ℝ⁺ ≅ ℝ^×` -/

/-- `(q, a) ↦ sgn(a) e^{-q}`. -/
def gammaPair : Multiplicative ℝ × ℝˣ →* ℝˣ where
  toFun p := Units.mk0 ((p.2 : ℝ) / |(p.2 : ℝ)| * Real.exp (-(Multiplicative.toAdd p.1)))
    (mul_ne_zero (div_ne_zero p.2.ne_zero (abs_ne_zero.mpr p.2.ne_zero)) (Real.exp_pos _).ne')
  map_one' := by ext; simp
  map_mul' p p' := by
    ext
    simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, Units.val_mk0, toAdd_mul, abs_mul,
      neg_add, Real.exp_add]
    have h1 := abs_ne_zero.mpr p.2.ne_zero
    have h2 := abs_ne_zero.mpr p'.2.ne_zero
    field_simp

/-- The map `RV → ℝ^×`, `rv(x) ↦ sgn(a_q) e^{-q}`. -/
def gammaHom : RV hahnRing →* ℝˣ := gammaPair.comp hahnRVEquiv.toMonoidHom

theorem gammaHom_rvUnit (u : RealHahnˣ) :
    (gammaHom (rvUnit hahnRing u) : ℝ) = lc u / |lc u| * Real.exp (-ord (u : RealHahn)) := rfl

/-- **P5. Composed with `rv`, `Γ → ℝ^× ≅ K^×` is the signed valuation.** -/
theorem hC_gamma_rv (u : RealHahnˣ) : hC (gammaHom (rvUnit hahnRing u)) = hvv u := rfl

theorem gammaHom_surjective : Function.Surjective gammaHom := by
  intro r
  have hr := r.ne_zero
  have hs : toLex (single (-Real.log |(r : ℝ)|) (r : ℝ)) ≠ 0 := by
    simp [hr]
  refine ⟨rvUnit hahnRing (Units.mk0 _ hs), Units.ext ?_⟩
  rw [gammaHom_rvUnit]
  simp only [Units.val_mk0, lc_single, ord_single _ hr, neg_neg,
    Real.exp_log (abs_pos.mpr hr)]
  field_simp

instance : IsMulCommutative (RV hahnRing) := ⟨⟨fun a b => by
  induction a using QuotientGroup.induction_on with
  | H x =>
    induction b using QuotientGroup.induction_on with
    | H y => rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, mul_comm x y]⟩⟩

theorem hC_ne_zero {a : ℝ} (ha : a ≠ 0) : hC a ≠ 0 := by
  rw [Ne, map_eq_zero_iff hC hC_injective]; exact ha

/-- The positive constants, as units of `ℝ((t^ℝ))`. -/
def posConst : PositiveField ℝ →* RealHahnˣ where
  toFun a := Units.mk0 (hC a) (hC_ne_zero a.2.ne')
  map_one' := by ext; simp
  map_mul' a b := by ext; simp

/-- `ℝ⁺ ⊆ RV`: the classes of the positive constants. -/
def posResidues : Subgroup (RV hahnRing) := ((rvUnit hahnRing).comp posConst).range

theorem ker_gammaHom : gammaHom.ker = posResidues := by
  ext s
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective hahnRing.principalUnitGroup s
  rw [MonoidHom.mem_ker]
  change gammaHom (rvUnit hahnRing u) = 1 ↔ _
  constructor
  · intro h
    have h' := congrArg Units.val h
    rw [gammaHom_rvUnit, Units.val_one] at h'
    have hl := lc_ne_zero u.ne_zero
    have hpos : 0 < lc (u : RealHahn) := by
      by_contra hneg
      rw [not_lt] at hneg
      have hneg' : lc (u : RealHahn) < 0 := lt_of_le_of_ne hneg hl
      rw [abs_of_neg hneg', div_neg, div_self hl] at h'
      have := Real.exp_pos (-ord (u : RealHahn))
      linarith
    rw [abs_of_pos hpos, div_self hl, one_mul, Real.exp_eq_one_iff, neg_eq_zero] at h'
    refine ⟨⟨lc u, hpos⟩, ?_⟩
    apply hahnRVEquiv.injective
    change hahnRVEquiv (rvUnit hahnRing (posConst ⟨lc u, hpos⟩)) = hahnRVEquiv (rvUnit hahnRing u)
    rw [hahnRVEquiv_rvUnit, hahnRVEquiv_rvUnit, leadingHom_apply, leadingHom_apply]
    ext
    · simp [posConst, ord_hC hl, h']
    · simp [posConst]
  · rintro ⟨a, ha⟩
    rw [show rvUnit hahnRing u = rvUnit hahnRing (posConst a) from ha.symm]
    apply Units.ext
    rw [gammaHom_rvUnit]
    simp [posConst, ord_hC a.2.ne', abs_of_pos a.2, a.2.ne']

/-- **P5. `Γ = RV / ℝ⁺ ≅ ℝ^×`**, through `(q, a) ↦ sgn(a) e^{-q}`. -/
def hahnGammaEquiv : RV hahnRing ⧸ posResidues ≃* ℝˣ :=
  (QuotientGroup.quotientMulEquivOfEq ker_gammaHom.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective gammaHom gammaHom_surjective)

/-- **P5. The identification is order preserving**: `rv x ≤ rv y` implies
`sgn(a_q) e^{-q} ≤ sgn(b_r) e^{-r}`. -/
theorem gamma_le_of_le (u v : RealHahnˣ) :
    letI := rvLinearOrder hahnRing hahnRing_isOrderConvex
    rv hahnRing (u : RealHahn) ≤ rv hahnRing (v : RealHahn) →
      (gammaHom (rvUnit hahnRing u) : ℝ) ≤ gammaHom (rvUnit hahnRing v) := by
  letI := rvLinearOrder hahnRing hahnRing_isOrderConvex
  intro h
  rw [← hC_le_hC, hC_gamma_rv, hC_gamma_rv]
  rcases h.lt_or_eq with h | h
  · exact hvv_mono ((rv_lt_rv_iff hahnRing hahnRing_isOrderConvex).mp h).1.le
  · rw [rv_coe_unit, rv_coe_unit, WithZero.coe_inj] at h
    rw [← hC_gamma_rv, ← hC_gamma_rv, h]

/-- **P5. `ℝ⁺` is convex in `RV`.** -/
theorem mem_posResidues_of_le_le (a b : PositiveField ℝ) (u : RealHahnˣ) :
    letI := rvLinearOrder hahnRing hahnRing_isOrderConvex
    rv hahnRing (hC a) ≤ rv hahnRing (u : RealHahn) →
      rv hahnRing (u : RealHahn) ≤ rv hahnRing (hC b) → rvUnit hahnRing u ∈ posResidues := by
  letI := rvLinearOrder hahnRing hahnRing_isOrderConvex
  intro h1 h2
  have g1 := gamma_le_of_le (posConst a) u h1
  have g2 := gamma_le_of_le u (posConst b) h2
  rw [← ker_gammaHom, MonoidHom.mem_ker]
  apply Units.ext
  rw [Units.val_one]
  simp only [gammaHom_rvUnit, posConst, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, lc_hC,
    ord_hC a.2.ne', ord_hC b.2.ne', abs_of_pos a.2, abs_of_pos b.2, div_self a.2.ne',
    div_self b.2.ne', neg_zero, Real.exp_zero, mul_one] at g1 g2
  rw [gammaHom_rvUnit]
  exact le_antisymm g2 g1

/-! ### The `TCVF`-model -/

theorem hahnRing_isNontrivial : hahnRing.valuation.IsNontrivial := by
  have ht : toLex (single (1 : ℝ) (1 : ℝ)) ≠ 0 := by simp
  refine ⟨toLex (single (1 : ℝ) (1 : ℝ)), (map_ne_zero _).mpr ht, ?_⟩
  apply ne_of_lt
  rw [hahnSignedValuedData.valuation_lt_one_iff]
  change |hvv _| < 1
  rw [abs_hvv_lt_one_iff, ord_single _ one_ne_zero]
  exact Or.inr one_pos

/-- **P5. The Hahn field is a `TCVF`-model** (Yin I, Example 2.10): the canonical expansion of the
proper `T`-convex pair `(ℝ((t^ℝ)), 𝒪)` to `(VF, RV₀ 𝒪)` satisfies `TCVF`, through Section 2's
`exists_canonical_TCVF`. The canonical model has the field, the order and the `L_an^D`-structure of
the Hahn field with the expansion `e`, and its valuation ring is `𝒪 = hahnRing`. Assumes the
inputs of M3, and Section 2's cited `TConvexQE` and `TCVFExpansionInputs` for `T_an^D`;
`PowersMatchOrder` is proved (`powersMatchOrder_TanD`). -/
theorem hahn_TCVF (h : DMMFacts) [LanD.Structure RealHahn] (e : ℝ ↪ₑ[LanD] RealHahn)
    (he : ∀ r, e r = hC r) (hF : InterpretsOrderedFieldTerms (A := RealHahn) termsD)
    (hull : VdDL27)
    {Tconvex : (convexLanguage LanD).Theory} (hTc : TConvexQE (hypogenous_TanD h) Tconvex)
    {G : ℕ → Type} (hin : TCVFExpansionInputs (hypogenous_TanD h) G) :
    ∃ d : CanonicalQEModel TanD Tconvex termsD graphQ RealHahn,
      d.field = (inferInstance : Field RealHahn) ∧
      d.order = (inferInstance : LinearOrder RealHahn) ∧
      d.languageStructure = ‹LanD.Structure RealHahn› ∧
      (∀ x : RealHahn, (letI := d.field; x ∈ d.ring) ↔ x ∈ hahnRing) ∧ d.satisfiesTCVF := by
  let D := hahnD h e he hF hull
  have hK : TCVFΓModel (hypogenous_TanD h) RealHahn hahnRing :=
    { models := D.models_T
      orderedTerms := D.interprets_terms
      tConvex := D.tconvex
      proper := hahnRing_isNontrivial }
  obtain ⟨d, hf, ho, hl, hring, hsat, -⟩ :=
    exists_canonical_TCVF (hypogenous_TanD h) hTc hin (powersMatchOrder_TanD h) hK
  exact ⟨d, hf, ho, hl, hring, hsat⟩

end PseudoExp.Section1
