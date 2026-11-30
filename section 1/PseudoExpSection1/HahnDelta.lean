module

public import PseudoExpSection1.Tempered

/-!
# P9: `Δ` and the diagonal cross-section `π`

* `hahnΔ = {a t^{-log|a|} | a ∈ ℝ^×}`, the image of `K^×` under `π` (`image_hπ_eq`).
* The two-sorted form, with `Γ = RV / ℝ⁺ ≅ ℝ^×` of P5: `π : ℝ^× → 𝕄^×`, `a ↦ a t^{-log|a|}`, is a
  group homomorphism (`deltaHom`) onto `Δ` (`range_deltaHom`); it is a cross-section of
  `𝕄^× → RV → Γ ≅ ℝ^×` (`gammaHom_rvUnit_deltaHom`); and `ac ∘ π` is `a ↦ a t^0`, so `ac ↾ Δ`
  with `π` gives `Γ ≅ K^×` (`hac_deltaHom`).

In the `TKVF` form (Γ read in `K`) these are the fields `π_mul`, `vv_π`, `ac_π` of
`hahnSignedValuedData`.
-/

@[expose] public section

noncomputable section

namespace PseudoExp.Section1

open HahnSeries GeneralizedEuler.Section2

/-- `Δ = {a t^{-log|a|} | a ∈ ℝ^×}`. -/
def hahnΔ : Set RealHahn := {x | ∃ a : ℝ, a ≠ 0 ∧ x = toLex (single (-Real.log |a|) a)}

/-- **P9.** `π(K^×) = Δ`. -/
theorem image_hπ_eq : hπ '' {x | x ∈ hK ∧ x ≠ 0} = hahnΔ := by
  ext y
  constructor
  · rintro ⟨x, ⟨hxK, hx0⟩, rfl⟩
    obtain ⟨a, rfl⟩ := mem_hK.mp hxK
    have ha : a ≠ 0 := fun h => hx0 (by rw [h, map_zero])
    exact ⟨a, ha, hπ_hC ha⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨hC a, ⟨hC_mem_hK a, hC_ne_zero ha⟩, hπ_hC ha⟩

/-- **P9, two-sorted.** `π : ℝ^× → 𝕄^×`, `a ↦ a t^{-log|a|}`, a group homomorphism. -/
def deltaHom : ℝˣ →* RealHahnˣ where
  toFun a := Units.mk0 (hπ (hC a)) (by rw [hπ_hC a.ne_zero]; simp [a.ne_zero])
  map_one' := by
    ext
    rw [Units.val_mk0, Units.val_one, Units.val_one, hπ_hC one_ne_zero]
    simp
  map_mul' a b := by
    ext
    simp only [Units.val_mul, Units.val_mk0]
    exact hπ_mul_hC a.ne_zero b.ne_zero

theorem deltaHom_apply (a : ℝˣ) :
    (deltaHom a : RealHahn) = toLex (single (-Real.log |(a : ℝ)|) (a : ℝ)) :=
  hπ_hC a.ne_zero

/-- **P9, two-sorted.** The image of `π` is `Δ`. -/
theorem range_deltaHom : Set.range (fun a => (deltaHom a : RealHahn)) = hahnΔ := by
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.ne_zero, deltaHom_apply a⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Units.mk0 a ha, deltaHom_apply _⟩

/-- **P9, two-sorted.** `π` is a cross-section of `𝕄^× → RV → Γ ≅ ℝ^×` (P5's `gammaHom`). -/
theorem gammaHom_rvUnit_deltaHom (a : ℝˣ) : gammaHom (rvUnit hahnRing (deltaHom a)) = a := by
  ext
  rw [gammaHom_rvUnit, deltaHom_apply, lc_single, ord_single _ a.ne_zero, neg_neg,
    Real.exp_log (abs_pos.mpr a.ne_zero), div_mul_cancel₀ _ (abs_ne_zero.mpr a.ne_zero)]

/-- **P9, two-sorted.** `ac ∘ π` is `a ↦ a t^0`: `ac ↾ Δ`, with `π`, identifies `Γ ≅ ℝ^×` with
`K^×`. -/
theorem hac_deltaHom (a : ℝˣ) : hac (deltaHom a) = hC a := by
  rw [hac, deltaHom_apply, lc_single]

end PseudoExp.Section1
