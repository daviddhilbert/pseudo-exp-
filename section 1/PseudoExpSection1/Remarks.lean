module

public import PseudoExpSection2.SignedValuedData
public import PseudoExpSection2.TKVFModel

/-!
# P10, P12: two remarks of Section 1, in every model of `TKVF`

* **P12, "idempotence".** If `vv(b) = vv(b')` then `vv(b + b') = vv(b)`: the valuation is signed,
  so the leading terms of `b` and `b'` cannot cancel (`vv_add_of_vv_eq`). Hence the tempered power
  functions `ϖ_{vv(b + b')}` and `ϖ_{vv(b)}` agree (`varpi_vv_add`, in `Tempered`).
* **P10.** A cross-section `π` induces a reduced angular component, the residue of `x / π(vv x)`,
  which is `1` on `π(Γ)`; `acπ` is not of this kind, since `ac(π(γ)) = γ` (`div_π_vv_π`,
  `SignedValuedData.ac_π`).

Both are stated for Section 2's `SignedValuedData`, so they hold in every model of `TKVF`, in
particular in the Hahn model.
-/

@[expose] public section

namespace PseudoExp.Section2.SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] (D : SignedValuedData M)

/-- **P12.** If `vv(b) = vv(b')` then `vv(b + b') = vv(b)`. -/
theorem vv_add_of_vv_eq {b b' : M} (h : D.vv b = D.vv b') : D.vv (b + b') = D.vv b := by
  by_cases hb : b = 0
  · have hb' : b' = 0 := by
      by_contra hb'
      exact D.vv_ne_zero b' hb' (by rw [← h, hb, D.vv_zero])
    rw [hb, hb', add_zero]
  have hb' : b' ≠ 0 := fun hb' => D.vv_ne_zero b hb (by rw [h, hb', D.vv_zero])
  set u := b' / b with hu
  have hbu : b' = b * u := by rw [hu, mul_div_cancel₀ _ hb]
  have hvb := D.vv_ne_zero b hb
  have hvu : D.vv u = 1 := by
    have := D.vv_mul b u
    rw [← hbu, ← h] at this
    exact ((mul_eq_left₀ hvb).mp this.symm)
  have hu0 : 0 < u := by
    rcases lt_trichotomy u 0 with hlt | heq | hgt
    · have := D.vv_neg_of_neg hlt; rw [hvu] at this; norm_num at this
    · rw [heq, D.vv_zero] at hvu; norm_num at hvu
    · exact hgt
  have h1u : D.vv (1 + u) = 1 := by
    apply le_antisymm
    · have habs := D.abs_vv_add_le 1 u
      rw [D.vv_one, hvu, abs_one, max_self] at habs
      exact (le_abs_self _).trans habs
    · have := D.vv_mono (show (1 : M) ≤ 1 + u by linarith)
      rwa [D.vv_one] at this
  rw [hbu, show b + b * u = b * (1 + u) by ring, D.vv_mul, h1u, mul_one]

/-- **P10.** The unit `x / π(vv x)`, whose residue is the reduced angular component induced by the
cross-section `π`, is `1` at every point `π(γ)` of the image of `π`. -/
theorem div_π_vv_π {γ : M} (hγ : γ ∈ D.K) (hγ0 : γ ≠ 0) : D.π γ / D.π (D.vv (D.π γ)) = 1 := by
  rw [D.vv_π γ hγ hγ0]
  have : D.π γ ≠ 0 := by
    intro h0
    have := D.vv_π γ hγ hγ0
    rw [h0, D.vv_zero] at this
    exact hγ0 this.symm
  exact div_self this

end PseudoExp.Section2.SignedValuedData
