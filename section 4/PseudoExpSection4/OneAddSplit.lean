module

public import PseudoExpSection2.KDelta

/-!
# `(1 + 𝔪) ∖ {1} ≅ (1 + 𝔪) × Q`

The bijection behind Lemma 4.20 (and the computation in Lemma 4.14): for `t ∈ 1 + 𝔪`, `t ≠ 1`, put
`s = t − 1 ∈ 𝔪 ∖ {0}`; then `t ↦ (s / lg(s), ac(s), vv(s))` is a bijection onto `(1 + 𝔪) × Q`,
`Q = (K⁺ × (0, 1)) ∪ (K⁻ × (−1, 0))`, with inverse `(r, a, b) ↦ 1 + r · (a / b) · π(b)`.
-/

@[expose] public section

namespace PseudoExp.Section2

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] (D : SignedValuedData M)

/-- `(a, b) ∈ Q`. -/
def InQ (a b : M) : Prop :=
  a ∈ D.K ∧ b ∈ D.K ∧ ((0 < a ∧ 0 < b ∧ b < 1) ∨ (a < 0 ∧ -1 < b ∧ b < 0))

/-- The point of `KΔ` with binary coordinates `(a, b)`. -/
def qPt (a b : M) : M := a / b * D.π b

variable {D}

theorem InQ.ne_zero {a b : M} (h : D.InQ a b) : a ≠ 0 ∧ b ≠ 0 := by
  rcases h.2.2 with ⟨ha, hb, -⟩ | ⟨ha, -, hb⟩
  · exact ⟨ha.ne', hb.ne'⟩
  · exact ⟨ha.ne, hb.ne⟩

theorem InQ.div_pos {a b : M} (h : D.InQ a b) : 0 < a / b := by
  rcases h.2.2 with ⟨ha, hb, -⟩ | ⟨ha, -, hb⟩
  · exact _root_.div_pos ha hb
  · exact div_pos_of_neg_of_neg ha hb

theorem ac_qPt {a b : M} (h : D.InQ a b) : D.ac (D.qPt a b) = a := by
  obtain ⟨ha0, hb0⟩ := h.ne_zero
  have hq : a / b ∈ D.K := D.K.div_mem h.1 h.2.1
  rw [qPt, D.ac_mul, D.ac_of_mem _ hq h.div_pos.ne', D.ac_π b h.2.1 hb0]
  field_simp

theorem vv_qPt {a b : M} (h : D.InQ a b) : D.vv (D.qPt a b) = b := by
  obtain ⟨-, hb0⟩ := h.ne_zero
  have hq : a / b ∈ D.K := D.K.div_mem h.1 h.2.1
  rw [qPt, D.vv_mul, D.vv_of_mem_of_pos hq h.div_pos, D.vv_π b h.2.1 hb0, one_mul]

theorem qPt_ne_zero {a b : M} (h : D.InQ a b) : D.qPt a b ≠ 0 := by
  intro h0
  have := D.vv_qPt h
  rw [h0, D.vv_zero] at this
  exact h.ne_zero.2 this.symm

theorem qPt_mem_KΔ {a b : M} (h : D.InQ a b) : D.qPt a b ∈ D.KΔ :=
  ⟨a / b, D.K.div_mem h.1 h.2.1, b, h.2.1, rfl⟩

theorem lg_one_add {m : M} (hm : |D.vv m| < 1) : D.lg (1 + m) = 1 := by
  rw [lg, D.vv_one_add hm, D.ac_one_add hm, D.π_one, div_one, one_mul]

theorem vv_eq_one_of {r : M} (hr : |D.vv (r - 1)| < 1) : D.vv r = 1 := by
  have := D.vv_one_add hr; rwa [add_sub_cancel] at this

theorem ac_eq_one_of {r : M} (hr : |D.vv (r - 1)| < 1) : D.ac r = 1 := by
  have := D.ac_one_add hr; rwa [add_sub_cancel] at this

theorem lg_eq_one_of {r : M} (hr : |D.vv (r - 1)| < 1) : D.lg r = 1 := by
  have := D.lg_one_add hr; rwa [add_sub_cancel] at this

/-- `qPt (ac s) (vv s) = lg s`. -/
theorem qPt_ac_vv (s : M) : D.qPt (D.ac s) (D.vv s) = D.lg s := by
  rw [qPt, lg]; ring

/-- The forward map lands in `(1 + 𝔪) × Q`. -/
theorem split_forward {t : M} (ht : |D.vv (t - 1)| < 1) (ht1 : t ≠ 1) :
    |D.vv ((t - 1) / D.lg (t - 1) - 1)| < 1 ∧ D.InQ (D.ac (t - 1)) (D.vv (t - 1)) := by
  set s := t - 1 with hs
  have hs0 : s ≠ 0 := sub_ne_zero.mpr ht1
  have hlg := D.abs_vv_lg_div_sub_one_lt hs0
  have hlg0 := D.lg_ne_zero hs0
  have hu : D.vv (D.lg s / s) = 1 := D.vv_eq_one_of hlg
  refine ⟨?_, D.ac_mem s hs0, D.vv_mem s hs0, ?_⟩
  · have e : s / D.lg s - 1 = -(D.lg s / s - 1) / (D.lg s / s) := by field_simp; ring
    rw [e, D.vv_div (div_ne_zero hlg0 hs0), hu, div_one, D.vv_neg, abs_neg]
    exact hlg
  · rcases lt_or_gt_of_ne hs0 with h | h
    · right
      refine ⟨?_, ?_, D.vv_neg_of_neg h⟩
      · rcases lt_or_gt_of_ne (D.ac_ne_zero s hs0) with h' | h'
        · exact h'
        · exact absurd ((D.pos_ac_iff hs0).mp h') (not_lt.mpr h.le)
      · have := abs_lt.mp ht; linarith [this.1]
    · left
      exact ⟨(D.pos_ac_iff hs0).mpr h, D.vv_pos h, (abs_lt.mp ht).2⟩

/-- The inverse map lands in `(1 + 𝔪) ∖ {1}` and inverts the forward map. -/
theorem split_inv {r a b : M} (hr : |D.vv (r - 1)| < 1) (hQ : D.InQ a b) :
    |D.vv (1 + r * D.qPt a b - 1)| < 1 ∧ 1 + r * D.qPt a b ≠ 1 ∧
      (1 + r * D.qPt a b - 1) / D.lg (1 + r * D.qPt a b - 1) = r ∧
      D.ac (1 + r * D.qPt a b - 1) = a ∧ D.vv (1 + r * D.qPt a b - 1) = b := by
  have e : 1 + r * D.qPt a b - 1 = r * D.qPt a b := by ring
  have hr0 : r ≠ 0 := by
    intro h0; have := D.vv_eq_one_of hr; rw [h0, D.vv_zero] at this; exact zero_ne_one this
  have hq0 := qPt_ne_zero hQ
  have hvv : D.vv (r * D.qPt a b) = b := by rw [D.vv_mul, D.vv_eq_one_of hr, one_mul, vv_qPt hQ]
  rw [e]
  refine ⟨?_, ?_, ?_, ?_, hvv⟩
  · rw [hvv]
    rcases hQ.2.2 with ⟨-, hb, hb1⟩ | ⟨-, hb, hb1⟩
    · rw [abs_of_pos hb]; exact hb1
    · rw [abs_of_neg hb1]; linarith
  · intro h; exact mul_ne_zero hr0 hq0 (by linarith)
  · rw [D.lg_mul, D.lg_eq_one_of hr, D.lg_of_mem_KΔ (qPt_mem_KΔ hQ), one_mul]
    field_simp
  · rw [D.ac_mul, D.ac_eq_one_of hr, one_mul, ac_qPt hQ]

/-- The forward map followed by the inverse is the identity. -/
theorem split_left_inv {t : M} (ht1 : t ≠ 1) :
    1 + (t - 1) / D.lg (t - 1) * D.qPt (D.ac (t - 1)) (D.vv (t - 1)) = t := by
  have hs0 : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
  rw [qPt_ac_vv, div_mul_cancel₀ _ (D.lg_ne_zero hs0)]
  ring

end SignedValuedData

end PseudoExp.Section2
