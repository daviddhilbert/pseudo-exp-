module

public import PseudoExpSection1.ExpO
public import PseudoExpSection1.Remarks
public import Section2.TorsorDerivative
import all Section2.TorsorDerivative

/-!
# P11–P14: tempered power functions, warped cross-sections, tempered exponentials

Section 1 of the paper, on `𝕄 = ℝ((t^ℝ))` in the `TKVF` form, where `Γ₀` is `K` and `acπ = id`.
For `γ ∈ K` and `a ∈ VF⁺`:

`a^γ = π(vv(a)^γ) · (a / π(vv(a)))^{acπ(γ)}`  (1.3)

The first power is taken in the `T_exp`-model `K`, the second is (1.2) (`varpi`).

* **P11.** The four identities (`vv_varpi`, `hac_varpi_hπ`, `varpi_mul`, `varpi_varpi`).
  `ϖ_γ` is differentiable at every `a > 0`, with `d/dx ϖ_γ(a) = acπ(γ) ϖ_{γ-1}(a)`
  (`hasOrderDerivativeAt_varpi`, for generalized Euler's `HasOrderDerivativeAt`, the ε–δ
  derivative in the order topology).
* **P12.** `ϖ_{vv(b+b')} = ϖ_{vv(b)}` when `vv(b) = vv(b')` (`varpi_vv_add`).
* **P13.** For `a > 0`, `a ≠ 1`, `ϱ_a : γ ↦ a^γ` is a monomorphism from `(K, +)` into `(VF⁺, ·)`
  (`rho_add`, `rho_injective`). If `vv(a) ≠ 1`, `vv` maps `Δ_a = ϱ_a(K)` bijectively onto `K⁺`
  (`bijOn_hvv_rho`); if `a ∈ K⁺`, then `Δ_a = K⁺` (`range_rho_of_mem`).
* **P14.** The tempered exponential `exp̄_a(x) = a^{vv(x)}` (`tempExp`).
-/

@[expose] public section

noncomputable section

set_option linter.style.haveILetI false

namespace PseudoExp.Section1

open FirstOrder FirstOrder.Language GeneralizedEuler.Section2 PseudoExp.Section2 HahnSeries

/-! ### Preliminaries on `vv` and `π` -/

theorem cst_hvv_of_pos {a : RealHahn} (ha : 0 < a) : cst (hvv a) = Real.exp (-ord a) := by
  rw [hvv_of_pos ha, cst_hC]

theorem hvv_mem_hK (a : RealHahn) : hvv a ∈ hK := hC_mem_hK _

theorem hπ_hC {c : ℝ} (hc : c ≠ 0) : hπ (hC c) = toLex (single (-Real.log |c|) c) := by
  rw [hπ_of_mem (hC_mem_hK c) (by rwa [Ne, map_eq_zero_iff hC hC_injective]), cst_hC]

theorem hπ_hC_pos {c : ℝ} (hc : 0 < c) : 0 < hπ (hC c) := by
  rw [hπ_hC hc.ne', pos_iff_lc_pos, lc_single]; exact hc

theorem ord_hπ_hC {c : ℝ} (hc : c ≠ 0) : ord (hπ (hC c)) = -Real.log |c| := by
  rw [hπ_hC hc, ord_single _ hc]

theorem hπ_mul_hC {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) : hπ (hC (c * d)) = hπ (hC c) * hπ (hC d) := by
  rw [map_mul]
  exact hahnSignedValuedData.π_mul _ (hC_mem_hK c) _ (hC_mem_hK d) (hC_ne_zero hc) (hC_ne_zero hd)

theorem hvv_hπ_hC {c : ℝ} (hc : c ≠ 0) : hvv (hπ (hC c)) = hC c :=
  hahnSignedValuedData.vv_π _ (hC_mem_hK c) (hC_ne_zero hc)

theorem hac_hπ_hC {c : ℝ} (hc : c ≠ 0) : hac (hπ (hC c)) = hC c :=
  hahnSignedValuedData.ac_π _ (hC_mem_hK c) (hC_ne_zero hc)

theorem hπ_one : hπ 1 = 1 := by
  rw [← map_one hC, hπ_hC one_ne_zero, abs_one, Real.log_one, neg_zero]; rfl

theorem hvv_of_isUPos {u : RealHahn} (hu : IsUPos u) : hvv u = 1 := by
  rw [hvv_of_pos hu.1, hu.2, neg_zero, Real.exp_zero, map_one]

/-- The unit part `a / π(vv a)` of `a > 0` is in `U⁺`. -/
theorem isUPos_unitPart {a : RealHahn} (ha : 0 < a) : IsUPos (a / hπ (hvv a)) := by
  rw [hvv_of_pos ha]
  have hc := Real.exp_pos (-ord a)
  have hP := hπ_hC_pos hc
  refine ⟨div_pos ha hP, ?_⟩
  have hu0 : a / hπ (hC (Real.exp (-ord a))) ≠ 0 := (div_pos ha hP).ne'
  have h := ord_mul hu0 hP.ne'
  rw [div_mul_cancel₀ _ hP.ne', ord_hπ_hC hc.ne', abs_of_pos hc, Real.log_exp, neg_neg] at h
  linarith

/-- The power `x^g` in the `T_exp`-model `K`, for `x ∈ K⁺` and `g` real. -/
def kpow (x : RealHahn) (g : ℝ) : RealHahn := hC (cst x ^ g)

/-! ### The tempered power function (1.3) -/

section Tempered

variable [LanD.Structure RealHahn] (e : ℝ ↪ₑ[LanD] RealHahn) (he : ∀ r, e r = hC r)
  (hF : InterpretsOrderedFieldTerms (A := RealHahn) termsD)

/-- **(1.3) The tempered power** `a^γ = π(vv(a)^γ) · (a / π(vv(a)))^{acπ(γ)}`, for `γ ∈ K`, here
`γ = hC g`, and `a > 0` (`acπ = id` in the `TKVF` form). -/
def varpi (g : ℝ) (a : RealHahn) : RealHahn :=
  hπ (kpow (hvv a) g) * powU (hC g) (a / hπ (hvv a))

theorem varpi_def (g : ℝ) {a : RealHahn} (ha : 0 < a) :
    varpi g a = hπ (hC (Real.exp (-ord a) ^ g)) * powU (hC g) (a / hπ (hvv a)) := by
  rw [varpi, kpow, cst_hvv_of_pos ha]

include e he hF in
theorem varpi_pos (g : ℝ) {a : RealHahn} (ha : 0 < a) : 0 < varpi g a := by
  rw [varpi_def g ha]
  exact mul_pos (hπ_hC_pos (Real.rpow_pos_of_pos (Real.exp_pos _) _))
    (isUPos_powU e he hF (isBdd_hC g) (isUPos_unitPart ha)).1

include e he hF in
/-- **P11 (i).** `vv(a^γ) = vv(a)^γ`. -/
theorem vv_varpi (g : ℝ) {a : RealHahn} (ha : 0 < a) : hvv (varpi g a) = kpow (hvv a) g := by
  rw [varpi_def g ha, hvv_mul, hvv_hπ_hC (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne',
    hvv_of_isUPos (isUPos_powU e he hF (isBdd_hC g) (isUPos_unitPart ha)), mul_one, kpow,
    cst_hvv_of_pos ha]

include e he hF in
/-- **P11 (ii).** `ac(π(α)^γ) = acπ(α)^{acπ(γ)}` for `α ∈ K⁺`. -/
theorem hac_varpi_hπ (g : ℝ) {c : ℝ} (hc : 0 < c) :
    hac (varpi g (hπ (hC c))) = hC (c ^ g) := by
  have hP := hπ_hC_pos hc
  rw [varpi, hvv_hπ_hC hc.ne', div_self hP.ne', powU_one_right e he hF, mul_one, kpow, cst_hC,
    hac_hπ_hC (Real.rpow_pos_of_pos hc _).ne']

include e he hF in
/-- **P11 (iii).** `(ab)^γ = a^γ b^γ`. -/
theorem varpi_mul (g : ℝ) {a b : RealHahn} (ha : 0 < a) (hb : 0 < b) :
    varpi g (a * b) = varpi g a * varpi g b := by
  have hab := mul_pos ha hb
  rw [varpi_def g hab, varpi_def g ha, varpi_def g hb, ord_mul ha.ne' hb.ne', neg_add,
    Real.exp_add, Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le,
    hπ_mul_hC (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne'
      (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne']
  have hu : a * b / hπ (hvv (a * b)) = (a / hπ (hvv a)) * (b / hπ (hvv b)) := by
    rw [hvv_mul, hvv_of_pos ha, hvv_of_pos hb, ← map_mul,
      hπ_mul_hC (Real.exp_pos _).ne' (Real.exp_pos _).ne']
    field_simp
  rw [hu, powU_mul_right e he hF (isBdd_hC g) (isUPos_unitPart ha) (isUPos_unitPart hb)]
  ring

include e he hF in
/-- `a^γ / π(vv(a^γ)) = (a / π(vv a))^γ`. -/
theorem unitPart_varpi (g : ℝ) {a : RealHahn} (ha : 0 < a) :
    varpi g a / hπ (hvv (varpi g a)) = powU (hC g) (a / hπ (hvv a)) := by
  rw [vv_varpi e he hF g ha, varpi]
  have hP : 0 < hπ (kpow (hvv a) g) := by
    unfold kpow
    exact hπ_hC_pos (Real.rpow_pos_of_pos (by rw [cst_hvv_of_pos ha]; exact Real.exp_pos _) _)
  field_simp

include e he hF in
/-- **P11 (iv).** `(a^γ)^{γ'} = a^{γ γ'}`. -/
theorem varpi_varpi (g g' : ℝ) {a : RealHahn} (ha : 0 < a) :
    varpi g' (varpi g a) = varpi (g * g') a := by
  have hpos := varpi_pos e he hF g ha
  rw [varpi, unitPart_varpi e he hF g ha, vv_varpi e he hF g ha,
    powU_powU e he hF (isBdd_hC g) (isUPos_unitPart ha), ← map_mul, varpi, kpow, kpow, kpow,
    cst_hC, cst_hvv_of_pos ha, ← Real.rpow_mul (Real.exp_pos _).le, mul_comm g' g]

/-! ### The derivative -/

omit [LanD.Structure RealHahn] in
theorem ord_t : ord (toLex (single (1 : ℝ) (1 : ℝ))) = 1 := ord_single _ one_ne_zero

omit [LanD.Structure RealHahn] in
theorem t_pos : (0 : RealHahn) < toLex (single (1 : ℝ) (1 : ℝ)) := by
  rw [pos_iff_lc_pos, lc_single]; exact one_pos

omit [LanD.Structure RealHahn] in
/-- An element smaller in absolute value than `t` is infinitesimal. -/
theorem isInf_of_abs_lt_t {z : RealHahn} (h : |z| < toLex (single (1 : ℝ) (1 : ℝ))) : IsInf z := by
  by_cases hz : z = 0
  · exact Or.inl hz
  right
  have := ord_le_ord_of_le (abs_pos.mpr hz) h.le
  rw [ord_t, ord_abs] at this
  linarith

include e he hF in
/-- `ϖ_{γ-1}(a) = ϖ_γ(a) / a`. -/
theorem varpi_sub_one (g : ℝ) {a : RealHahn} (ha : 0 < a) :
    varpi (g - 1) a = varpi g a / a := by
  have hu := isUPos_unitPart ha
  have hx := Real.exp_pos (-ord a)
  have hm1 : powU (hC (g - 1)) (a / hπ (hvv a)) = powU (hC g) (a / hπ (hvv a)) / (a / hπ (hvv a)) := by
    have h := powU_add_left e he hF (isBdd_hC (g - 1)) (isBdd_hC 1) hu
    rw [← map_add, sub_add_cancel, map_one, powU_one_left e he hF hu] at h
    rw [h, mul_div_cancel_right₀ _ hu.1.ne']
  have hdiv : hπ (hC (Real.exp (-ord a) ^ g / Real.exp (-ord a))) =
      hπ (hC (Real.exp (-ord a) ^ g)) / hπ (hC (Real.exp (-ord a))) := by
    rw [eq_div_iff (hπ_hC_pos hx).ne', ← hπ_mul_hC (by positivity) hx.ne', div_mul_cancel₀ _ hx.ne']
  rw [varpi_def (g - 1) ha, varpi_def g ha, hm1, Real.rpow_sub_one hx.ne', hdiv, hvv_of_pos ha]
  have hP := hπ_hC_pos hx
  field_simp

include e he hF in
/-- **P11. The tempered power is differentiable at every `a > 0`, with
`d/dx ϖ_γ(a) = acπ(γ) ϖ_{γ-1}(a)`.** -/
theorem hasOrderDerivativeAt_varpi (g : ℝ) {a : RealHahn} (ha : 0 < a) :
    HasOrderDerivativeAt (varpi g) a (hC g * varpi (g - 1) a) := by
  unfold HasOrderDerivativeAt
  intro ε' hε'
  set W := varpi g a with hW
  have hWpos : 0 < W := varpi_pos e he hF g ha
  set Kc : RealHahn := hC (4 * |g| + 4 * g ^ 2) with hKc
  have hKc0 : 0 ≤ Kc := (hC_nonneg_iff _).mpr (by positivity)
  set t := toLex (single (1 : ℝ) (1 : ℝ)) with ht
  have htpos : 0 < t := t_pos
  -- `δ = min (a t) (ε' a² / (W Kc + 1))`
  set δ := min (a * t) (ε' * (a * a) / (W * Kc + 1)) with hδ
  have hden : 0 < W * Kc + 1 := by positivity
  refine ⟨δ, lt_min (mul_pos ha htpos) (by positivity), fun h hh0 hhδ => ?_⟩
  have hh1 : |h| < a * t := lt_of_lt_of_le hhδ (min_le_left _ _)
  have hh2 : |h| < ε' * (a * a) / (W * Kc + 1) := lt_of_lt_of_le hhδ (min_le_right _ _)
  set ε := h / a with hε
  have hεa : h = a * ε := by rw [hε, mul_div_cancel₀ _ ha.ne']
  have hεI : IsInf ε := by
    apply isInf_of_abs_lt_t
    rw [hε, abs_div, abs_of_pos ha, div_lt_iff₀ ha]
    linarith [mul_comm a t]
  have h1ε := isUPos_one_add hεI
  -- `a + h = a (1 + ε)`, with the same signed value
  have hah : a + h = a * (1 + ε) := by rw [hεa]; ring
  have hahpos : 0 < a + h := by rw [hah]; exact mul_pos ha h1ε.1
  have hvvah : hvv (a + h) = hvv a := by
    rw [hah, hvv_mul, hvv_of_isUPos h1ε, mul_one]
  have hstep : varpi g (a + h) = W * powU (hC g) (1 + ε) := by
    rw [hW, varpi, varpi, hvvah, hah, mul_div_right_comm,
      powU_mul_right e he hF (isBdd_hC g) (isUPos_unitPart ha) h1ε]
    ring
  rw [varpi_sub_one e he hF g ha, ← hW, hstep]
  -- the difference quotient
  have hkey := abs_powU_one_add_sub_le e he hF g hεI
  have hεne : ε ≠ 0 := by
    rw [hε]; exact div_ne_zero hh0 ha.ne'
  have hrw : (W * powU (hC g) (1 + ε) - W) / h - hC g * (W / a) =
      (W / (a * ε)) * (powU (hC g) (1 + ε) - 1 - hC g * ε) := by
    rw [hεa]; field_simp
  rw [hrw, abs_mul, abs_div, abs_of_pos hWpos, abs_mul, abs_of_pos ha]
  have hεpos : 0 < |ε| := abs_pos.mpr hεne
  calc W / (a * |ε|) * |powU (hC g) (1 + ε) - 1 - hC g * ε|
      ≤ W / (a * |ε|) * (Kc * (ε * ε)) := by gcongr
    _ = W * Kc * |ε| / a := by
        have hq : ε * ε = |ε| * |ε| := by rw [← abs_mul, abs_mul_self]
        rw [hq]; field_simp
    _ = W * Kc * |h| / (a * a) := by
        rw [hε, abs_div, abs_of_pos ha]; field_simp
    _ ≤ (W * Kc + 1) * |h| / (a * a) := by gcongr; linarith
    _ < ε' := by
        rw [div_lt_iff₀ (mul_pos ha ha)]
        rw [lt_div_iff₀ hden] at hh2
        linarith

/-! ### P12, P13, P14 -/

/-- **P12.** If `vv(b) = vv(b')`, the tempered powers `ϖ_{vv(b+b')}` and `ϖ_{vv(b)}` agree. -/
theorem varpi_vv_add {b b' : RealHahn} (h : hvv b = hvv b') :
    varpi (cst (hvv (b + b'))) = varpi (cst (hvv b)) := by
  rw [show hvv (b + b') = hvv b from hahnSignedValuedData.vv_add_of_vv_eq h]

theorem varpi_of_isUPos {a : RealHahn} (hua : IsUPos a) (g : ℝ) : varpi g a = powU (hC g) a := by
  have hc1 : cst (1 : RealHahn) = 1 := by rw [← map_one hC, cst_hC]
  rw [varpi, hvv_of_isUPos hua, hπ_one, div_one, kpow, hc1, Real.one_rpow, map_one, hπ_one, one_mul]

/-- **P13. The warped cross-section** `ϱ_a : γ ↦ a^γ`, for `γ = hC g ∈ K`. -/
def rho (a : RealHahn) (g : ℝ) : RealHahn := varpi g a

include e he hF in
/-- **P13.** `ϱ_a(γ + γ') = ϱ_a(γ) ϱ_a(γ')`: a homomorphism from `(K, +)` into `(VF⁺, ·)`. -/
theorem rho_add {a : RealHahn} (ha : 0 < a) (g g' : ℝ) : rho a (g + g') = rho a g * rho a g' := by
  rw [rho, rho, rho, varpi_def _ ha, varpi_def _ ha, varpi_def _ ha,
    Real.rpow_add (Real.exp_pos _), hπ_mul_hC (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne'
      (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne', map_add,
    powU_add_left e he hF (isBdd_hC g) (isBdd_hC g') (isUPos_unitPart ha)]
  ring

include e he in
theorem rho_zero {a : RealHahn} (ha : 0 < a) : rho a 0 = 1 := by
  rw [rho, varpi_def _ ha, Real.rpow_zero, map_one, hπ_one, map_zero, powU_zero_left e he, mul_one]

include e he hF in
/-- **P13. `ϱ_a` is injective for `a ≠ 1`.** -/
theorem rho_injective {a : RealHahn} (ha : 0 < a) (ha1 : a ≠ 1) : Function.Injective (rho a) := by
  intro g g' hgg
  have hd : rho a (g - g') = 1 := by
    have h1 := rho_add e he hF ha (g - g') g'
    rw [sub_add_cancel, hgg] at h1
    have hpos : rho a g' ≠ 0 := (varpi_pos e he hF g' ha).ne'
    exact (mul_eq_right₀ hpos).mp h1.symm
  -- the signed value of `ϱ_a(g - g')` is `vv(a)^{g - g'} = 1`
  have hvv1 := congrArg hvv hd
  rw [rho, vv_varpi e he hF _ ha, hvv_of_pos (one_pos), ord_one, neg_zero, Real.exp_zero, map_one,
    kpow, cst_hvv_of_pos ha] at hvv1
  have hx : Real.exp (-ord a) ^ (g - g') = 1 := by
    rw [← map_one hC] at hvv1; exact hC_injective hvv1
  rw [← Real.exp_mul] at hx
  have hprod : -ord a * (g - g') = 0 := (Real.exp_eq_one_iff _).mp hx
  rcases mul_eq_zero.mp hprod with hord | hdiff
  · -- `vv(a) = 1`: then `ϱ_a(δ) = a^δ` in `U⁺`, and `log a ≠ 0`
    have hord' : ord a = 0 := by linarith
    have hua : IsUPos a := ⟨ha, hord'⟩
    rw [rho, varpi_of_isUPos hua] at hd
    have hlog : hC (g - g') * logU a = hC 0 := by
      apply expO_injOn e hF (isBdd_mul (isBdd_hC _) (isBdd_logU e he hF hua)) (isBdd_hC 0)
      rw [expO_hC e he, Real.exp_zero, map_one]
      exact hd
    rcases mul_eq_zero.mp (hlog.trans (map_zero hC)) with h0 | h0
    · exact sub_eq_zero.mp (hC_injective (h0.trans (map_zero hC).symm))
    · exfalso
      apply ha1
      rw [← expO_logU e he hF hua, h0, ← map_zero hC, expO_hC e he, Real.exp_zero, map_one]
  · exact sub_eq_zero.mp hdiff

include e he hF in
/-- **P13.** If `vv(a) ≠ 1`, `vv` maps `Δ_a = ϱ_a(K)` bijectively onto `K⁺`
(and it is multiplicative, `hvv_mul`). -/
theorem bijOn_hvv_rho {a : RealHahn} (ha : 0 < a) (hva : hvv a ≠ 1) :
    Set.BijOn hvv (Set.range (rho a)) {k | k ∈ hK ∧ 0 < k} := by
  have hord : ord a ≠ 0 := by
    intro h0; apply hva; rw [hvv_of_pos ha, h0, neg_zero, Real.exp_zero, map_one]
  have hx := Real.exp_pos (-ord a)
  have hvvrho : ∀ g, hvv (rho a g) = hC (Real.exp (-ord a) ^ g) := fun g => by
    rw [rho, vv_varpi e he hF g ha, kpow, cst_hvv_of_pos ha]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨g, rfl⟩
    rw [hvvrho]
    exact ⟨hC_mem_hK _, (hC_pos_iff _).mpr (Real.rpow_pos_of_pos hx _)⟩
  · rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩ h
    rw [hvvrho, hvvrho] at h
    have h' := hC_injective h
    rw [← Real.exp_mul, ← Real.exp_mul] at h'
    have := Real.exp_injective h'
    have hgg : g = g' := by
      have hne : -ord a ≠ 0 := neg_ne_zero.mpr hord
      exact mul_left_cancel₀ hne this
    rw [hgg]
  · rintro k ⟨hk, hk0⟩
    obtain ⟨r, rfl⟩ := mem_hK.mp hk
    have hr : 0 < r := (hC_pos_iff r).mp hk0
    refine ⟨rho a (Real.log r / (-ord a)), ⟨_, rfl⟩, ?_⟩
    rw [hvvrho, ← Real.exp_mul, mul_div_cancel₀ _ (neg_ne_zero.mpr hord), Real.exp_log hr]

include e he hF in
/-- **P13 (corrected statement).** If `a ∈ K⁺`, then `Δ_a = K⁺`. -/
theorem range_rho_of_mem {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) :
    Set.range (rho (hC r)) = {k | k ∈ hK ∧ 0 < k} := by
  have hua : IsUPos (hC r) := ⟨(hC_pos_iff r).mpr hr, ord_hC hr.ne'⟩
  have hrho : ∀ g, rho (hC r) g = hC (r ^ g) := fun g => by
    rw [rho, varpi, hvv_of_isUPos hua, hπ_one, div_one, kpow, ← map_one hC, cst_hC,
      Real.one_rpow, map_one, hπ_one, one_mul, powU_hC_hC e he hF g hr]
  ext k
  constructor
  · rintro ⟨g, rfl⟩
    rw [hrho]
    exact ⟨hC_mem_hK _, (hC_pos_iff _).mpr (Real.rpow_pos_of_pos hr _)⟩
  · rintro ⟨hk, hk0⟩
    obtain ⟨s, rfl⟩ := mem_hK.mp hk
    have hs : 0 < s := (hC_pos_iff s).mp hk0
    have hlog : Real.log r ≠ 0 := by
      intro h0
      exact hr1 (Real.eq_one_of_pos_of_log_eq_zero hr h0)
    refine ⟨Real.log s / Real.log r, ?_⟩
    rw [hrho, Real.rpow_def_of_pos hr, mul_div_cancel₀ _ hlog, Real.exp_log hs]

/-- **P14. The tempered exponential** `exp̄_a(x) = a^{vv(x)}`, for `a > 0`, `a ≠ 1`. -/
def tempExp (a x : RealHahn) : RealHahn := varpi (cst (hvv x)) a

include e he hF in
theorem tempExp_pos {a : RealHahn} (ha : 0 < a) (x : RealHahn) : 0 < tempExp a x :=
  varpi_pos e he hF _ ha

end Tempered

end PseudoExp.Section1
