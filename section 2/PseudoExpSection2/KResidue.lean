module

public import PseudoExpSection2.TKVFModels
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.ModelTheory.ElementarySubstructures

/-!
# Remark 2.3: `K`, the valuation ring and the residue field

Remark 2.3 of the paper says that the first two axioms imply that the residue map `res : K → 𝕜`
is an `L_T`-isomorphism. Indeed, since `T` admits quantifier elimination, `K` is an elementary
`T`-submodel of `VF`, and `𝒪` is its convex hull.

This file proves, for a model of `TKVF`:

* `TKVFModel.kSubstructure_isElementary`: `K` is an elementary `L_T`-substructure of `VF`;
* `SignedValuedData.exists_mem_K_abs_vv_sub_lt`: `𝒪 = K + 𝔪`;
* `SignedValuedData.valuationSubring_eq_convexHull`: `𝒪` is the convex hull of `K`;
* `SignedValuedData.bijective_residue_K` and `SignedValuedData.resK`: the residue map restricted
  to `K` is a ring isomorphism `K ≃+* 𝒪/𝔪`.

That `res` also respects the `L_T`-structure of the residue field (the `T`-model `𝕜`) is a bridge
to generalized Euler's residue structure, and it is not done here.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u v w

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] (D : SignedValuedData M)

theorem abs_lt_one_of_abs_vv_lt_one {m : M} (hm : |D.vv m| < 1) : |m| < 1 := by
  by_contra h
  have h1 : (1 : M) ≤ |m| := not_lt.mp h
  have := D.vv_mono h1
  rw [D.vv_one, D.vv_abs] at this
  linarith

/-- Remark 2.3: `𝒪 = K + 𝔪`. -/
theorem exists_mem_K_abs_vv_sub_lt {x : M} (hx : |D.vv x| ≤ 1) :
    ∃ k ∈ D.K, |D.vv (x - k)| < 1 := by
  rcases lt_or_eq_of_le hx with h | h
  · exact ⟨0, D.K.zero_mem, by rwa [sub_zero]⟩
  · have hx0 : x ≠ 0 := by
      rintro rfl
      rw [D.vv_zero, abs_zero] at h
      exact zero_ne_one h
    refine ⟨D.ac x, D.ac_mem x hx0, ?_⟩
    have := D.ac_res x h
    rwa [show x - D.ac x = -(D.ac x - x) by ring, D.vv_neg, abs_neg]

/-- Remark 2.3: `𝒪` is the convex hull of `K`. -/
theorem valuationSubring_eq_convexHull :
    (D.valuationSubring : Set M) = {x | ∃ k₁ ∈ D.K, ∃ k₂ ∈ D.K, k₁ ≤ x ∧ x ≤ k₂} := by
  ext x
  constructor
  · intro hx
    obtain ⟨k, hk, hm⟩ := D.exists_mem_K_abs_vv_sub_lt ((D.mem_valuationSubring_iff x).mp hx)
    have h := abs_lt.mp (D.abs_lt_one_of_abs_vv_lt_one hm)
    refine ⟨k - 1, D.K.sub_mem hk D.K.one_mem, k + 1, D.K.add_mem hk D.K.one_mem, ?_, ?_⟩
    · linarith [h.1]
    · linarith [h.2]
  · rintro ⟨k₁, hk₁, k₂, hk₂, h₁, h₂⟩
    exact D.ordConnected_valuationSubring.out (D.K_le_valuationSubring hk₁)
      (D.K_le_valuationSubring hk₂) ⟨h₁, h₂⟩

/-- The units of `𝒪` are the elements of value `±1`. -/
theorem isUnit_iff (x : D.valuationSubring) : IsUnit x ↔ |D.vv x| = 1 := by
  have hx : |D.vv (x : M)| ≤ 1 := x.2
  constructor
  · rintro ⟨u, rfl⟩
    have hy : |D.vv (((u⁻¹ : D.valuationSubringˣ) : D.valuationSubring) : M)| ≤ 1 :=
      ((u⁻¹ : D.valuationSubringˣ) : D.valuationSubring).2
    have h1 : ((u : D.valuationSubring) : M) *
        (((u⁻¹ : D.valuationSubringˣ) : D.valuationSubring) : M) = 1 :=
      congrArg Subtype.val u.mul_inv
    have h2 := congrArg (fun z => |D.vv z|) h1
    simp only [D.abs_vv_mul, D.vv_one, abs_one] at h2
    by_contra hne
    have hlt : |D.vv ((u : D.valuationSubring) : M)| < 1 := lt_of_le_of_ne hx hne
    have : |D.vv ((u : D.valuationSubring) : M)| *
        |D.vv (((u⁻¹ : D.valuationSubringˣ) : D.valuationSubring) : M)| < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) hy) hlt
    linarith
  · intro h
    have hx0 : (x : M) ≠ 0 := by
      intro h0
      rw [h0, D.vv_zero, abs_zero] at h
      exact zero_ne_one h
    have hinv : |D.vv (x : M)⁻¹| ≤ 1 := by
      rw [D.vv_inv hx0, abs_inv, h, inv_one]
    exact ⟨⟨x, ⟨(x : M)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hx0),
      Subtype.ext (inv_mul_cancel₀ hx0)⟩, rfl⟩

/-- The maximal ideal of `𝒪` is `𝔪 = {x | |vv x| < 1}`. -/
theorem mem_maximalIdeal_iff (x : D.valuationSubring) :
    x ∈ IsLocalRing.maximalIdeal D.valuationSubring ↔ |D.vv x| < 1 := by
  have hx : |D.vv (x : M)| ≤ 1 := x.2
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, D.isUnit_iff]
  exact ⟨fun h => lt_of_le_of_ne hx h, ne_of_lt⟩

/-- The inclusion `K → 𝒪`. -/
@[expose] def kToO : D.K →+* D.valuationSubring where
  toFun k := ⟨k, D.K_le_valuationSubring k.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Remark 2.3: the residue map restricted to `K` is a bijection onto the residue field. -/
theorem bijective_residue_K :
    Function.Bijective ((IsLocalRing.residue D.valuationSubring).comp D.kToO) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro k hk
    rw [RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff] at hk
    exact Subtype.ext (D.eq_zero_of_mem_of_abs_vv_lt k.2 hk)
  · intro r
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
    obtain ⟨k, hk, hm⟩ := D.exists_mem_K_abs_vv_sub_lt x.2
    refine ⟨⟨k, hk⟩, ?_⟩
    rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      mem_maximalIdeal_iff]
    show |D.vv (k - (x : M))| < 1
    rwa [show k - (x : M) = -((x : M) - k) by ring, D.vv_neg, abs_neg]

/-- Remark 2.3: the residue map is a ring isomorphism `K ≃+* 𝒪/𝔪`. -/
noncomputable def resK : D.K ≃+* IsLocalRing.ResidueField D.valuationSubring :=
  RingEquiv.ofBijective _ D.bijective_residue_K

end SignedValuedData

variable {L : Language.{u, v}} {T : L.Theory} {E : Type w} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}

namespace TKVFModel

variable {M : Type w} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M] (D : TKVFModel hT hexp M)

/-- `K` as an `L_T`-substructure of `VF`. -/
@[expose] def kSubstructure : L.Substructure M := substructureOfClosed (D.K : Set M) D.K_closed

theorem mem_kSubstructure_iff (x : M) : x ∈ D.kSubstructure ↔ x ∈ D.K := Iff.rfl

/-- Remark 2.3: `K` is an elementary `L_T`-substructure of `VF`, since `T` is universal and
eliminates quantifiers. -/
theorem kSubstructure_isElementary : D.kSubstructure.IsElementary := by
  have : M ⊨ T := D.models_T
  have : T.IsUniversal := hT.universal
  have : D.kSubstructure ⊨ T := Theory.IsUniversal.models_of_embedding D.kSubstructure.subtype
  have : Nonempty D.kSubstructure := ⟨⟨0, D.K.zero_mem⟩⟩
  have : Nonempty M := ⟨0⟩
  intro n φ x
  exact (elementaryEmbeddingOfQE hT.qe D.kSubstructure.subtype).map_formula φ x

end TKVFModel

end PseudoExp.Section2
