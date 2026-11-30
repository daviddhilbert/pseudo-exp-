module

public import PseudoExpSection2.KDelta
public import PseudoExpSection2.TKVFModel
public import Section2.LeadingTerm

/-!
# `RV` and the section `sn` in generalized Euler's terms

Section 2 works with `RV = VF^× / (1 + 𝔪)` (`SignedValuedData.RV`), its splitting
`RV ≅ K^× × K⁺` (`rvSplitting`) and the section `sn : RV → VF^×` with `lg = sn ∘ rv`
(`existsUnique_sn`). Generalized Euler's leading-term sort is `RV 𝒪 = VF^× / 𝒪-principal units`,
with `RV₀ 𝒪 = RV 𝒪 ∪ {0}` (`RV0`) and `rv : VF → RV₀ 𝒪`. This file identifies the two for the
valuation ring `𝒪 = {x | |vv x| ≤ 1}` of the signed valuation:

* `1 + 𝔪` is the principal unit group of `𝒪` (`oneAddMaximal_eq_principalUnitGroup`), so
  `RV ≃* RV 𝒪` (`rvEquiv`), compatibly with `rv` (`rv_eq_rvEquiv`);
* `rv(lg a) = rv(a)` in `RV₀ 𝒪` (`rv_lg`);
* the section `sn`, read on `RV 𝒪`: the unique group homomorphism `sn : RV 𝒪 → VF^×` with
  `lg = sn ∘ rv`, and it is a section of `rv` (`existsUnique_sn_RV`).
-/

public section

namespace PseudoExp.Section2

open GeneralizedEuler.Section2

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] (D : SignedValuedData M)

/-- The valuation of `𝒪` is `< 1` exactly on `𝔪 = {x | |vv x| < 1}`. -/
theorem valuation_lt_one_iff (y : M) : D.valuationSubring.valuation y < 1 ↔ |D.vv y| < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    mem_valuationSubring_iff]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [D.vv_zero]
  · have hpos : 0 < |D.vv y| := abs_pos.mpr (D.vv_ne_zero y hy)
    rw [D.vv_inv hy, abs_inv]
    simp only [hy, false_or, not_le]
    exact one_lt_inv₀ hpos

/-- `1 + 𝔪` is generalized Euler's principal unit group of `𝒪`. -/
theorem oneAddMaximal_eq_principalUnitGroup :
    D.oneAddMaximal = D.valuationSubring.principalUnitGroup := by
  ext u
  rw [ValuationSubring.mem_principalUnitGroup_iff, D.valuation_lt_one_iff]
  rfl

/-- `RV = VF^× / (1 + 𝔪)` is generalized Euler's `RV 𝒪`. -/
@[expose] noncomputable def rvEquiv : D.RV ≃* GeneralizedEuler.Section2.RV D.valuationSubring :=
  QuotientGroup.quotientMulEquivOfEq D.oneAddMaximal_eq_principalUnitGroup

theorem rvEquiv_mk (u : Mˣ) :
    D.rvEquiv (QuotientGroup.mk u) = rvUnit D.valuationSubring u := rfl

/-- `rvEquiv` is compatible with generalized Euler's `rv`. -/
theorem rv_eq_rvEquiv (u : Mˣ) :
    rv D.valuationSubring (u : M) = (D.rvEquiv (QuotientGroup.mk u) : RV0 D.valuationSubring) := by
  rw [rv_coe_unit, rvEquiv_mk]

/-- `lg a` as a unit. -/
@[expose] noncomputable def lgUnit (u : Mˣ) : Mˣ := Units.mk0 (D.lg u) (D.lg_ne_zero u.ne_zero)

/-- In `RV`, the class of `lg a` is the class of `a`. -/
theorem mk_lgUnit (u : Mˣ) :
    (QuotientGroup.mk (D.lgUnit u) : D.RV) = QuotientGroup.mk u := by
  rw [QuotientGroup.eq]
  have h : D.lgUnit u * u⁻¹ ∈ D.oneAddMaximal := by
    show |D.vv (((D.lgUnit u * u⁻¹ : Mˣ) : M) - 1)| < 1
    have e : ((D.lgUnit u * u⁻¹ : Mˣ) : M) = D.lg u / u := by
      simp [lgUnit, div_eq_mul_inv]
    rw [e]
    exact D.abs_vv_lg_div_sub_one_lt u.ne_zero
  have h' := D.oneAddMaximal.inv_mem h
  rw [mul_inv_rev, inv_inv] at h'
  rw [mul_comm]
  exact h'

/-- Notation 2.16: `rv(lg a) = rv(a)`, in generalized Euler's `RV₀ 𝒪`. -/
theorem rv_lg (x : M) : rv D.valuationSubring (D.lg x) = rv D.valuationSubring x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [D.lg_zero]
  · have h := congrArg (fun z => (D.rvEquiv z : RV0 D.valuationSubring))
      (D.mk_lgUnit (Units.mk0 x hx))
    rw [← rv_eq_rvEquiv, ← rv_eq_rvEquiv] at h
    exact h

/-- Notation 2.16, the section `sn` of `RV`, read on generalized Euler's `RV 𝒪`: there is a unique
group homomorphism `sn : RV 𝒪 → VF^×` with `lg = sn ∘ rv`, and it is a section of `rv`. -/
theorem existsUnique_sn_RV :
    ∃! sn : GeneralizedEuler.Section2.RV D.valuationSubring →* Mˣ,
      (∀ u : Mˣ, (sn (rvUnit D.valuationSubring u) : M) = D.lg u) ∧
        ∀ t, rvUnit D.valuationSubring (sn t) = t := by
  obtain ⟨sn₀, hsn₀, -⟩ := D.existsUnique_sn
  let sn : GeneralizedEuler.Section2.RV D.valuationSubring →* Mˣ :=
    sn₀.comp D.rvEquiv.symm.toMonoidHom
  have hsn : ∀ u : Mˣ, (sn (rvUnit D.valuationSubring u) : M) = D.lg u := by
    intro u
    show (sn₀ (D.rvEquiv.symm (rvUnit D.valuationSubring u)) : M) = D.lg u
    rw [← rvEquiv_mk, MulEquiv.symm_apply_apply, hsn₀]
  refine ⟨sn, ⟨hsn, fun t => ?_⟩, fun sn' hsn' => ?_⟩
  · induction t using QuotientGroup.induction_on with
    | H u =>
      have e : sn (rvUnit D.valuationSubring u) = D.lgUnit u := Units.ext (hsn u)
      show rvUnit D.valuationSubring (sn (rvUnit D.valuationSubring u)) =
        rvUnit D.valuationSubring u
      rw [e, ← rvEquiv_mk, ← rvEquiv_mk, mk_lgUnit]
  · ext u
    exact (hsn'.1 u).trans (hsn u).symm

end SignedValuedData

end PseudoExp.Section2
