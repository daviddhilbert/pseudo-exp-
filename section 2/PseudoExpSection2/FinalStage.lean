module

public import PseudoExpSection2.KResidue

/-!
# The final stage of the quantifier-elimination proof: the algebra

The last paragraph of the proof of Theorem 2.5: once `K(𝕄) = K(𝕊')`, every embedding of
`T`-convex fields extending `σ` is an embedding of the whole structure.

This file proves the algebraic heart of that claim, for two models of `TKVF` given by their data
`D₁` on `N` and `D₂` on `V`. Suppose `f : N → V` is an injective, order-preserving ring map that
preserves and reflects the valuation ring, and agrees on `K` with `π` (and maps `K` into `K`).
Then `f` commutes with `vv`, `ac` and `π`, and preserves and reflects `K`
(`SignedValuedData.Preserves`, `preserves_of_finalStageMap`). If it also commutes with `exp` and `log`
on `K`, it commutes with them everywhere, since they vanish off `K`.
-/

public section

namespace PseudoExp.Section2

namespace SignedValuedData

variable {N V : Type*} [Field N] [LinearOrder N] [IsStrictOrderedRing N]
  [Field V] [LinearOrder V] [IsStrictOrderedRing V]
  (D₁ : SignedValuedData N) (D₂ : SignedValuedData V)

/-- The hypotheses of the final stage, for a map `f : N → V`. -/
structure FinalStageMap (f : N →+* V) : Prop where
  strictMono : StrictMono f
  mem_O : ∀ x, |D₂.vv (f x)| ≤ 1 ↔ |D₁.vv x| ≤ 1
  mem_K : ∀ c ∈ D₁.K, f c ∈ D₂.K
  map_π : ∀ c ∈ D₁.K, f (D₁.π c) = D₂.π (f c)

/-- The conclusion of the final stage. -/
structure Preserves (f : N →+* V) : Prop where
  map_vv : ∀ x, f (D₁.vv x) = D₂.vv (f x)
  map_ac : ∀ x, f (D₁.ac x) = D₂.ac (f x)
  mem_K_iff : ∀ x, f x ∈ D₂.K ↔ x ∈ D₁.K
  map_π : ∀ x, f (D₁.π x) = D₂.π (f x)

variable {D₁ D₂}

theorem FinalStageMap.abs_lt_one_iff {f : N →+* V} (hf : FinalStageMap D₁ D₂ f) (z : N) :
    |f z| < 1 ↔ |z| < 1 := by
  have h1 : f 1 = 1 := map_one f
  rw [← h1, abs_lt, abs_lt, ← map_neg, hf.strictMono.lt_iff_lt, hf.strictMono.lt_iff_lt]

theorem FinalStageMap.map_vv {f : N →+* V} (hf : FinalStageMap D₁ D₂ f) (x : N) :
    f (D₁.vv x) = D₂.vv (f x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [D₁.vv_zero, map_zero, D₂.vv_zero]
  have hc := D₁.vv_mem x hx
  have hc0 := D₁.vv_ne_zero x hx
  have hπ := D₁.π_ne_zero hc hc0
  set u := x / D₁.π (D₁.vv x) with hu
  have hvu : D₁.vv u = 1 := D₁.vv_div_π_vv hx
  have hu0 : u ≠ 0 := div_ne_zero hx hπ
  have hupos : 0 < u := by
    rcases lt_or_gt_of_ne hu0 with h | h
    · have := D₁.vv_neg_of_neg h; rw [hvu] at this; norm_num at this
    · exact h
  have hxu : x = D₁.π (D₁.vv x) * u := by rw [hu]; field_simp
  have hfc := hf.mem_K _ hc
  have hfc0 : f (D₁.vv x) ≠ 0 := (map_ne_zero f).mpr hc0
  -- `f u` is a positive unit
  have hfu : D₂.vv (f u) = 1 := by
    have hle : |D₂.vv (f u)| ≤ 1 := (hf.mem_O u).mpr (by rw [hvu, abs_one])
    have hle' : |D₂.vv (f u⁻¹)| ≤ 1 :=
      (hf.mem_O u⁻¹).mpr (by rw [D₁.vv_inv hu0, hvu, inv_one, abs_one])
    have hfu0 : f u ≠ 0 := (map_ne_zero f).mpr hu0
    rw [map_inv₀, D₂.vv_inv hfu0, abs_inv] at hle'
    have hpos : 0 < |D₂.vv (f u)| := abs_pos.mpr (D₂.vv_ne_zero _ hfu0)
    have hge : 1 ≤ |D₂.vv (f u)| := by rwa [inv_le_one₀ hpos] at hle'
    have habs := le_antisymm hle hge
    have hfupos : 0 < f u := by rw [← map_zero f]; exact hf.strictMono hupos
    rwa [abs_of_pos (D₂.vv_pos hfupos)] at habs
  rw [hxu, map_mul, hf.map_π _ hc, D₂.vv_mul, D₂.vv_π _ hfc hfc0, hfu, mul_one,
    show D₁.vv (D₁.π (D₁.vv x) * u) = D₁.vv x by rw [← hxu]]

theorem FinalStageMap.abs_vv_lt_one_iff {f : N →+* V} (hf : FinalStageMap D₁ D₂ f) (y : N) :
    |D₂.vv (f y)| < 1 ↔ |D₁.vv y| < 1 := by
  rw [← hf.map_vv, hf.abs_lt_one_iff]

theorem FinalStageMap.map_ac {f : N →+* V} (hf : FinalStageMap D₁ D₂ f) (x : N) :
    f (D₁.ac x) = D₂.ac (f x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [D₁.ac_zero, map_zero, D₂.ac_zero]
  have hc := D₁.vv_mem x hx
  have hc0 := D₁.vv_ne_zero x hx
  have hπ := D₁.π_ne_zero hc hc0
  set u := x / D₁.π (D₁.vv x) with hu
  have hvu : D₁.vv u = 1 := D₁.vv_div_π_vv hx
  have hu0 : u ≠ 0 := div_ne_zero hx hπ
  have hxu : x = D₁.π (D₁.vv x) * u := by rw [hu]; field_simp
  have hfc := hf.mem_K _ hc
  have hfc0 : f (D₁.vv x) ≠ 0 := (map_ne_zero f).mpr hc0
  have hfu0 : f u ≠ 0 := (map_ne_zero f).mpr hu0
  -- the angular component of the unit
  set k := D₁.ac u with hk
  have hkK : k ∈ D₁.K := D₁.ac_mem u hu0
  have hres₁ : |D₁.vv (k - u)| < 1 := D₁.ac_res u (by rw [hvu, abs_one])
  have hfuv : |D₂.vv (f u)| = 1 := by rw [← hf.map_vv, hvu, map_one, abs_one]
  have hres₂ : |D₂.vv (D₂.ac (f u) - f u)| < 1 := D₂.ac_res _ hfuv
  have hfk : |D₂.vv (f k - f u)| < 1 := by
    rw [← map_sub]; exact (hf.abs_vv_lt_one_iff _).mpr hres₁
  have hdiff : |D₂.vv (D₂.ac (f u) - f k)| < 1 := by
    have : D₂.ac (f u) - f k = (D₂.ac (f u) - f u) + -(f k - f u) := by ring
    rw [this]
    refine (D₂.abs_vv_add_le _ _).trans_lt (max_lt hres₂ ?_)
    rwa [D₂.vv_neg, abs_neg]
  have hacu : D₂.ac (f u) = f k := by
    have hmem : D₂.ac (f u) - f k ∈ D₂.K := D₂.K.sub_mem (D₂.ac_mem _ hfu0) (hf.mem_K _ hkK)
    exact sub_eq_zero.mp (D₂.eq_zero_of_mem_of_abs_vv_lt hmem hdiff)
  have hac₁ : D₁.ac x = D₁.vv x * k := by
    rw [hxu, D₁.ac_mul, D₁.ac_π _ hc hc0, show D₁.vv (D₁.π (D₁.vv x) * u) = D₁.vv x by
      rw [← hxu]]
  rw [hac₁, map_mul, hxu, map_mul, hf.map_π _ hc, D₂.ac_mul, D₂.ac_π _ hfc hfc0, hacu,
    show D₁.vv (D₁.π (D₁.vv x) * u) = D₁.vv x by rw [← hxu]]

theorem FinalStageMap.mem_K_iff {f : N →+* V} (hf : FinalStageMap D₁ D₂ f) (x : N) :
    f x ∈ D₂.K ↔ x ∈ D₁.K := by
  constructor
  · intro h
    rw [D₁.mem_K_iff_ac_eq]
    apply (RingHom.injective f)
    rw [hf.map_ac]
    exact (D₂.mem_K_iff_ac_eq _).mp h
  · exact hf.mem_K x

theorem FinalStageMap.map_π_all {f : N →+* V} (hf : FinalStageMap D₁ D₂ f) (x : N) :
    f (D₁.π x) = D₂.π (f x) := by
  by_cases hx : x ∈ D₁.K
  · exact hf.map_π x hx
  · rw [D₁.π_of_not_mem x hx, map_zero, D₂.π_of_not_mem _ (fun h => hx ((hf.mem_K_iff x).mp h))]

/-- The final stage: such a map preserves `vv`, `ac`, `K` and `π`. -/
theorem preserves_of_finalStageMap {f : N →+* V} (hf : FinalStageMap D₁ D₂ f) :
    Preserves D₁ D₂ f :=
  ⟨hf.map_vv, hf.map_ac, hf.mem_K_iff, hf.map_π_all⟩

/-- A function that vanishes off `K` and is respected on `K` is respected everywhere. -/
theorem map_of_vanishing_off_K {f : N →+* V} (hf : FinalStageMap D₁ D₂ f) (g₁ : N → N)
    (g₂ : V → V) (hg₁ : ∀ x, x ∉ D₁.K → g₁ x = 0) (hg₂ : ∀ y, y ∉ D₂.K → g₂ y = 0)
    (hK : ∀ c ∈ D₁.K, f (g₁ c) = g₂ (f c)) (x : N) : f (g₁ x) = g₂ (f x) := by
  by_cases hx : x ∈ D₁.K
  · exact hK x hx
  · rw [hg₁ x hx, map_zero, hg₂ _ (fun h => hx ((hf.mem_K_iff x).mp h))]

end SignedValuedData

end PseudoExp.Section2
