module

public import PseudoExpSection2.KDelta
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# `RV ≅ Γ ⊕ 𝕜⁺` (Section 2, before Remark 2.4)

The paper notes that the cross-section `π` induces an identification `RV ≅ Γ ⊕ 𝕜⁺`. In the
one-sorted picture of `TKVF`, `Γ` is `K^×` (the values of `vv`) and `𝕜⁺` is `K⁺` (through the
residue map, `resK` in `KResidue`).

`rvSplitting` is a group isomorphism `RV ≃* K^× × K⁺`, where `RV = VF^× / (1 + 𝔪)`. It sends the
class of `x` to `(vv x, ac x / vv x)`, and its inverse sends `(c, k)` to the class of `π(c) · k`.
Its kernel computation is the equalizer of Remark 2.12.
-/

public section

namespace PseudoExp.Section2

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] (D : SignedValuedData M)

/-- `K⁺` as a subgroup of `K^×`. -/
def kPos : Subgroup (D.K)ˣ where
  carrier := {u | 0 < ((u : D.K) : M)}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Units.val_mul, Subfield.coe_mul] at *
    exact mul_pos ha hb
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [Units.val_inv_eq_inv_val, Subfield.coe_inv]
    exact inv_pos.mpr ha

/-- `x ↦ vv x` as a homomorphism `VF^× → K^×`. -/
def vvUnits : Mˣ →* (D.K)ˣ where
  toFun x := Units.mk0 ⟨D.vv x, D.vv_mem x x.ne_zero⟩ (by
    intro h; exact D.vv_ne_zero x x.ne_zero (congrArg Subtype.val h))
  map_one' := by ext; simp [D.vv_one]
  map_mul' x y := by ext; simp [D.vv_mul]

/-- `x ↦ ac x / vv x` as a homomorphism `VF^× → K⁺`. -/
def acDivVvUnits : Mˣ →* D.kPos where
  toFun x := ⟨Units.mk0 ⟨D.ac x / D.vv x, D.K.div_mem (D.ac_mem x x.ne_zero)
      (D.vv_mem x x.ne_zero)⟩ (by
        intro h
        have := congrArg Subtype.val h
        exact div_ne_zero (D.ac_ne_zero x x.ne_zero) (D.vv_ne_zero x x.ne_zero) this),
    D.ac_div_vv_pos x.ne_zero⟩
  map_one' := by ext; simp [D.vv_one, D.ac_one]
  map_mul' x y := by
    ext
    simp only [Units.val_mul, Units.val_mk0, Subgroup.coe_mul, Subfield.coe_mul,
      D.ac_mul, D.vv_mul]
    field_simp

/-- The coordinates `(vv x, ac x / vv x)`. -/
def rvCoords : Mˣ →* (D.K)ˣ × D.kPos := D.vvUnits.prod D.acDivVvUnits

theorem rvCoords_surjective : Function.Surjective D.rvCoords := by
  rintro ⟨c, k⟩
  have hc : ((c : D.K) : M) ∈ D.K := (c : D.K).2
  have hc0 : ((c : D.K) : M) ≠ 0 := fun h => c.ne_zero (Subtype.ext h)
  have hk : (((k : (D.K)ˣ) : D.K) : M) ∈ D.K := ((k : (D.K)ˣ) : D.K).2
  have hk0 : 0 < (((k : (D.K)ˣ) : D.K) : M) := k.2
  have hπ := D.π_ne_zero hc hc0
  let x : Mˣ := Units.mk0 (D.π ((c : D.K) : M) * (((k : (D.K)ˣ) : D.K) : M))
    (mul_ne_zero hπ hk0.ne')
  refine ⟨x, ?_⟩
  have hvv : D.vv (D.π ((c : D.K) : M) * (((k : (D.K)ˣ) : D.K) : M)) = ((c : D.K) : M) := by
    rw [D.vv_mul, D.vv_π _ hc hc0, D.vv_of_mem_of_pos hk hk0, mul_one]
  have hac : D.ac (D.π ((c : D.K) : M) * (((k : (D.K)ˣ) : D.K) : M)) =
      ((c : D.K) : M) * (((k : (D.K)ˣ) : D.K) : M) := by
    rw [D.ac_mul, D.ac_π _ hc hc0, D.ac_of_mem _ hk hk0.ne']
  refine Prod.ext ?_ ?_
  · ext
    exact hvv
  · ext
    show D.ac (D.π ((c : D.K) : M) * (((k : (D.K)ˣ) : D.K) : M)) /
      D.vv (D.π ((c : D.K) : M) * (((k : (D.K)ˣ) : D.K) : M)) = _
    rw [hvv, hac]
    field_simp

theorem ker_rvCoords : D.rvCoords.ker = D.oneAddMaximal := by
  ext x
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    have hvv : D.vv x = 1 := by
      have := congrArg (fun p => (((p.1 : (D.K)ˣ) : D.K) : M)) h
      exact this
    have hq : D.ac x / D.vv x = 1 := by
      have := congrArg (fun p => ((((p.2 : D.kPos) : (D.K)ˣ) : D.K) : M)) h
      exact this
    have hac : D.ac x = 1 := by rw [hvv, div_one] at hq; exact hq
    have hres := D.ac_res x (by rw [hvv, abs_one])
    show |D.vv ((x : M) - 1)| < 1
    rwa [hac, show (1 : M) - x = -((x : M) - 1) by ring, D.vv_neg, abs_neg] at hres
  · intro hx
    have hx' : |D.vv ((x : M) - 1)| < 1 := hx
    have hvv : D.vv x = 1 := by
      have := D.vv_one_add hx'
      rwa [add_sub_cancel] at this
    have hac : D.ac x = 1 := by
      have := D.ac_one_add hx'
      rwa [add_sub_cancel] at this
    refine Prod.ext ?_ ?_
    · ext
      exact hvv
    · ext
      show D.ac x / D.vv x = 1
      rw [hvv, hac, div_one]

/-- Section 2, before Remark 2.4: `RV ≅ Γ ⊕ 𝕜⁺`, in the form `RV ≃* K^× × K⁺`, induced by `π`. -/
noncomputable def rvSplitting : D.RV ≃* (D.K)ˣ × D.kPos :=
  (QuotientGroup.quotientMulEquivOfEq D.ker_rvCoords.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective D.rvCoords D.rvCoords_surjective)

theorem rvSplitting_mk (x : Mˣ) : D.rvSplitting (QuotientGroup.mk x) = D.rvCoords x := by
  simp only [rvSplitting, MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  exact QuotientGroup.kerLift_mk D.rvCoords x

end SignedValuedData

end PseudoExp.Section2
