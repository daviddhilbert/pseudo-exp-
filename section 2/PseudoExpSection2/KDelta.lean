module

public import PseudoExpSection2.SignedValuedData
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Notation 2.16: `KΔ`, the binary coordinates `av`, and the section `lg`

This file covers the parts of Notation 2.16 of the paper that concern the whole field `K`, that
is, the case `dcl_K(A) = K`:

* `KΔ = {k · π(c) | k, c ∈ K}`;
* `Λ₀`, the set of pairs in `K × K` whose coordinates have the same sign, together with `(0, 0)`;
* `av a = (ac a, vv a)` restricts to a bijection `KΔ → Λ₀` (`bijOn_av`);
* `lg a = π(vv a) · ac a / vv a` satisfies `lg(VF) = KΔ` (`range_lg`), `lg a = a ↔ a ∈ KΔ`
  (`lg_eq_self_iff`) and `rv (lg a) = rv a` (`abs_vv_lg_div_sub_one_lt`);
* there is a unique group homomorphism `sn : RV → VF^×` with `lg = sn ∘ rv`
  (`existsUnique_sn`). Here `RV = VF^× / (1 + 𝔪)`.

The relative statements over a set `A`, with `dcl_K(A)` in place of `K`, are added together with
the definable closure.
-/

public section

namespace PseudoExp.Section2

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] (D : SignedValuedData M)

/-- `KΔ`: the products of an element of `K` and an element of `Δ = π(K)`. -/
@[expose] def KΔ : Set M := {x | ∃ k ∈ D.K, ∃ c ∈ D.K, x = k * D.π c}

/-- `Λ₀ = (K⁺ × K⁺) ∪ (K⁻ × K⁻) ∪ {(0, 0)}`. -/
def Λ₀ : Set (M × M) :=
  {p | p.1 ∈ D.K ∧ p.2 ∈ D.K ∧
    ((0 < p.1 ∧ 0 < p.2) ∨ (p.1 < 0 ∧ p.2 < 0) ∨ (p.1 = 0 ∧ p.2 = 0))}

/-- The binary coordinates `av a = (ȧ, ä) = (ac a, vv a)`. -/
def av (x : M) : M × M := (D.ac x, D.vv x)

/-- `lg a = π(ä) · ȧ / ä`. At `0` this is `0`, as in the paper. -/
@[expose] def lg (x : M) : M := D.π (D.vv x) * (D.ac x / D.vv x)

theorem lg_zero : D.lg 0 = 0 := by simp [lg, D.vv_zero, D.π_zero]

theorem lg_ne_zero {x : M} (hx : x ≠ 0) : D.lg x ≠ 0 :=
  mul_ne_zero (D.π_ne_zero (D.vv_mem x hx) (D.vv_ne_zero x hx))
    (div_ne_zero (D.ac_ne_zero x hx) (D.vv_ne_zero x hx))

theorem lg_mem_KΔ (x : M) : D.lg x ∈ D.KΔ := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, D.K.zero_mem, 0, D.K.zero_mem, by simp [D.lg_zero]⟩
  · exact ⟨D.ac x / D.vv x, D.K.div_mem (D.ac_mem x hx) (D.vv_mem x hx), D.vv x,
      D.vv_mem x hx, by rw [lg, mul_comm]⟩

/-- `lg` is the identity on `KΔ`. -/
theorem lg_of_mem_KΔ {x : M} (hx : x ∈ D.KΔ) : D.lg x = x := by
  obtain ⟨k, hk, c, hc, rfl⟩ := hx
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [zero_mul, D.lg_zero]
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [D.π_zero, mul_zero, D.lg_zero]
  have hπ := D.π_ne_zero hc hc0
  have hac : D.ac (k * D.π c) = k * c := by
    rw [D.ac_mul, D.ac_of_mem k hk hk0, D.ac_π c hc hc0]
  rcases lt_or_gt_of_ne hk0 with hneg | hpos
  · have hvk : D.vv k = -1 := by
      have h := D.vv_of_mem_of_pos (D.K.neg_mem hk) (neg_pos.mpr hneg)
      rw [D.vv_neg] at h; linarith
    have hvv : D.vv (k * D.π c) = -c := by rw [D.vv_mul, hvk, D.vv_π c hc hc0]; ring
    rw [lg, hac, hvv, D.π_neg hc hc0]
    field_simp
  · have hvv : D.vv (k * D.π c) = c := by
      rw [D.vv_mul, D.vv_of_mem_of_pos hk hpos, D.vv_π c hc hc0, one_mul]
    rw [lg, hac, hvv]
    field_simp

/-- Notation 2.16: `lg a = a` if and only if `a ∈ KΔ`. -/
theorem lg_eq_self_iff (x : M) : D.lg x = x ↔ x ∈ D.KΔ :=
  ⟨fun h => h ▸ D.lg_mem_KΔ x, D.lg_of_mem_KΔ⟩

/-- Notation 2.16: `lg(VF) = KΔ`. -/
theorem range_lg : Set.range D.lg = D.KΔ := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩; exact D.lg_mem_KΔ y
  · intro hx; exact ⟨x, D.lg_of_mem_KΔ hx⟩

/-- Notation 2.16: `rv (lg a) = rv a`, that is, `lg a / a ∈ 1 + 𝔪`. -/
theorem abs_vv_lg_div_sub_one_lt {x : M} (hx : x ≠ 0) : |D.vv (D.lg x / x - 1)| < 1 := by
  have hc := D.vv_mem x hx
  have hc0 := D.vv_ne_zero x hx
  have hπ := D.π_ne_zero hc hc0
  set u := x / D.π (D.vv x) with hu
  have hu0 : u ≠ 0 := div_ne_zero hx hπ
  have hvu : D.vv u = 1 := D.vv_div_π_vv hx
  have hacu : D.ac u = D.ac x / D.vv x := D.ac_div_π_vv hx
  have heq : D.lg x / x - 1 = (D.ac u - u) / u := by
    rw [lg, ← hacu, hu]; field_simp
  rw [heq, D.vv_div hu0, hvu, div_one]
  exact D.ac_res u (by rw [hvu, abs_one])

theorem lg_mul (x y : M) : D.lg (x * y) = D.lg x * D.lg y := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_mul, D.lg_zero, zero_mul]
  rcases eq_or_ne y 0 with rfl | hy
  · rw [mul_zero, D.lg_zero, mul_zero]
  have hvx := D.vv_ne_zero x hx
  have hvy := D.vv_ne_zero y hy
  simp only [lg, D.vv_mul, D.ac_mul]
  rw [D.π_mul _ (D.vv_mem x hx) _ (D.vv_mem y hy) hvx hvy]
  field_simp

/-- `lg` is constant on the classes of `1 + 𝔪`, that is, it factors through `rv`. -/
theorem lg_eq_of_abs_vv_div_sub_one_lt {x y : M} (hx : x ≠ 0) (h : |D.vv (y / x - 1)| < 1) :
    D.lg y = D.lg x := by
  have hy : y = x * (1 + (y / x - 1)) := by field_simp; ring
  rw [hy, D.lg_mul]
  have : D.lg (1 + (y / x - 1)) = 1 := by
    rw [lg, D.vv_one_add h, D.ac_one_add h, D.π_one, div_one, one_mul]
  rw [this, mul_one]

/-! ### The binary coordinates -/

/-- Notation 2.16: `av` restricts to a bijection `KΔ → Λ₀`. -/
theorem bijOn_av : Set.BijOn D.av D.KΔ D.Λ₀ := by
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    rcases eq_or_ne x 0 with rfl | hx
    · refine ⟨?_, ?_, Or.inr (Or.inr ⟨D.ac_zero, D.vv_zero⟩)⟩
      · show D.ac 0 ∈ D.K; rw [D.ac_zero]; exact D.K.zero_mem
      · show D.vv 0 ∈ D.K; rw [D.vv_zero]; exact D.K.zero_mem
    · refine ⟨D.ac_mem x hx, D.vv_mem x hx, ?_⟩
      rcases lt_or_gt_of_ne hx with h | h
      · refine Or.inr (Or.inl ⟨?_, D.vv_neg_of_neg h⟩)
        rcases lt_or_gt_of_ne (D.ac_ne_zero x hx) with h' | h'
        · exact h'
        · exact absurd ((D.pos_ac_iff hx).mp h') (not_lt.mpr h.le)
      · exact Or.inl ⟨(D.pos_ac_iff hx).mpr h, D.vv_pos h⟩
  · intro x hx y hy hxy
    have hac : D.ac x = D.ac y := congrArg Prod.fst hxy
    have hvv : D.vv x = D.vv y := congrArg Prod.snd hxy
    rw [← D.lg_of_mem_KΔ hx, ← D.lg_of_mem_KΔ hy, lg, lg, hac, hvv]
  · rintro ⟨k, c⟩ ⟨hk, hc, hsign⟩
    simp only at hk hc hsign
    rcases hsign with ⟨hk0, hc0⟩ | ⟨hk0, hc0⟩ | ⟨rfl, rfl⟩
    rotate_right
    · exact ⟨0, ⟨0, D.K.zero_mem, 0, D.K.zero_mem, by simp⟩, by simp [av, D.ac_zero, D.vv_zero]⟩
    all_goals
      have hc0' : c ≠ 0 := by intro h; simp [h] at hc0
      have hk0' : k ≠ 0 := by intro h; simp [h] at hk0
      have hq : 0 < k / c := by first | exact div_pos hk0 hc0 | exact div_pos_of_neg_of_neg hk0 hc0
      have hqK : k / c ∈ D.K := D.K.div_mem hk hc
      refine ⟨k / c * D.π c, ⟨k / c, hqK, c, hc, rfl⟩, ?_⟩
      simp only [av, Prod.mk.injEq]
      constructor
      · rw [D.ac_mul, D.ac_of_mem _ hqK hq.ne', D.ac_π c hc hc0']; field_simp
      · rw [D.vv_mul, D.vv_of_mem_of_pos hqK hq, D.vv_π c hc hc0', one_mul]

/-! ### The section `sn` of `RV` -/

/-- The subgroup `1 + 𝔪` of `VF^×`. -/
@[expose] def oneAddMaximal : Subgroup Mˣ where
  carrier := {u | |D.vv ((u : M) - 1)| < 1}
  one_mem' := by simp [D.vv_zero]
  mul_mem' := by
    intro u v hu hv
    simp only [Set.mem_ofPred_eq, Units.val_mul] at *
    have h : (u : M) * v - 1 = (u - 1) * (v - 1) + ((u - 1) + (v - 1)) := by ring
    rw [h]
    refine (D.abs_vv_add_le _ _).trans_lt (max_lt ?_ ((D.abs_vv_add_le _ _).trans_lt
      (max_lt hu hv)))
    rw [D.vv_mul, abs_mul]
    nlinarith [abs_nonneg (D.vv ((u : M) - 1)), abs_nonneg (D.vv ((v : M) - 1))]
  inv_mem' := by
    intro u hu
    simp only [Set.mem_ofPred_eq] at *
    have hu1 : D.vv (u : M) = 1 := by
      have := D.vv_one_add hu; rwa [add_sub_cancel] at this
    have h : ((u⁻¹ : Mˣ) : M) - 1 = -((u : M) - 1) / u := by
      field_simp; rw [sub_mul, Units.inv_mul]; ring
    rw [h, D.vv_div u.ne_zero, hu1, div_one, D.vv_neg, abs_neg]
    exact hu

/-- `RV = VF^× / (1 + 𝔪)`. -/
abbrev RV := Mˣ ⧸ D.oneAddMaximal

/-- `lg` as a group homomorphism `VF^× → VF^×`. -/
def lgHom : Mˣ →* Mˣ where
  toFun u := Units.mk0 (D.lg u) (D.lg_ne_zero u.ne_zero)
  map_one' := by
    ext; simp [lg, D.vv_one, D.ac_one, D.π_one]
  map_mul' u v := by
    ext; simp [D.lg_mul]

/-- Notation 2.16: there is a unique group homomorphism `sn : RV → VF^×` with
`lg = sn ∘ rv`. -/
theorem existsUnique_sn :
    ∃! sn : D.RV →* Mˣ, ∀ u : Mˣ, (sn (QuotientGroup.mk u) : M) = D.lg u := by
  have hker : D.oneAddMaximal ≤ D.lgHom.ker := by
    intro u hu
    rw [MonoidHom.mem_ker]
    ext
    have h : |D.vv ((u : M) / 1 - 1)| < 1 := by rw [div_one]; exact hu
    simp only [lgHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, Units.val_one]
    rw [D.lg_eq_of_abs_vv_div_sub_one_lt one_ne_zero h]
    simp [lg, D.vv_one, D.ac_one, D.π_one]
  refine ⟨QuotientGroup.lift D.oneAddMaximal D.lgHom hker, fun u => rfl, ?_⟩
  intro sn hsn
  ext u
  simp only [MonoidHom.coe_comp, Function.comp_apply, QuotientGroup.coe_mk']
  rw [hsn u]
  rfl

end SignedValuedData

end PseudoExp.Section2
