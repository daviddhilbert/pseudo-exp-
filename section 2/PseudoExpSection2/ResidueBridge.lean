module

public import PseudoExpSection2.KResidue
public import Section2.CanonicalRecovery

/-!
# Remark 2.3: `res : K → 𝕜` is an `L_T`-isomorphism

Remark 2.3 says that `res` restricted to `K` is an `L_T`-isomorphism onto the residue field. Here
the `L_T`-structure of the residue field is the one of a T-convex residue model in the sense of
generalized Euler (`TConvexResidueModel`, cited there from van den Dries–Lewenberg 1995, (2.12)
and (2.16)). Its field `sections` says that every maximal `L_T`-substructure contained in `𝒪` is
the image of an `L_T`-section of `res`.

`K` is such a maximal substructure (`maximal_kSubstructure`): an `L_T`-substructure `C` with
`K ⊆ C ⊆ 𝒪` that contained a point `c ∉ K` would contain `c - k ≠ 0` infinitesimal for some
`k ∈ K` (since `𝒪 = K + 𝔪`), and then its inverse, which is not in `𝒪`. So `res` restricted to
`K` is the inverse of an `L_T`-section, hence an `L_T`-isomorphism (`exists_resK_equiv`).
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u v w

variable {L : Language.{u, v}} {T : L.Theory} {E : Type w} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}

namespace TKVFModel

variable {M : Type w} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M] (D : TKVFModel hT hexp M)

/-- `K` is a maximal `L_T`-substructure contained in the valuation ring. -/
theorem maximal_kSubstructure :
    Maximal (fun C : L.Substructure M => (C : Set M) ⊆ D.valuationSubring) D.kSubstructure := by
  have hF := D.interprets_terms
  refine ⟨D.K_le_valuationSubring, fun C hC hKC c hc => ?_⟩
  by_contra hcK
  obtain ⟨k, hk, hck⟩ := D.exists_mem_K_abs_vv_sub_lt (hC hc)
  have hkC : k ∈ C := hKC hk
  have hm : c - k ∈ C := by
    have := hT.terms.sub.realize_mem (S := C) ![c, k] (fun i => by fin_cases i <;> assumption)
    rwa [hF.sub] at this
  have hm0 : c - k ≠ 0 := fun h => hcK (by rw [sub_eq_zero.mp h]; exact hk)
  have hminv : (c - k)⁻¹ ∈ C := by
    have := hT.terms.inv.realize_mem (S := C) ![c - k] (fun i => by fin_cases i; exact hm)
    rwa [hF.inv] at this
  have hO : |D.vv (c - k)⁻¹| ≤ 1 := hC hminv
  rw [D.vv_inv hm0, abs_inv] at hO
  have hpos : 0 < |D.vv (c - k)| := abs_pos.mpr (D.vv_ne_zero _ hm0)
  have : 1 ≤ |D.vv (c - k)| := by rwa [inv_le_one₀ hpos] at hO
  exact absurd hck (not_lt.mpr this)

/-- Remark 2.3: for the residue structure of a T-convex residue model (cited, van den
Dries–Lewenberg 1995, (2.12), (2.16)), `res` restricted to `K` is an `L_T`-isomorphism onto the
residue field. -/
theorem exists_resK_equiv
    (R : TConvexResidueModel T hT.terms D.valuationSubring
      D.toSignedValuedData.ordConnected_valuationSubring) :
    letI := R.structureOn
    ∃ e : D.kSubstructure ≃[L] Residue D.valuationSubring, ∀ x : D.kSubstructure,
      e x = IsLocalRing.residue D.valuationSubring ⟨x, D.K_le_valuationSubring x.2⟩ := by
  let _ := R.structureOn
  obtain ⟨s, hs⟩ := R.sections.sections D.kSubstructure D.maximal_kSubstructure
  have hliftK : ∀ r, s.lift r ∈ D.K := fun r => by
    have : s.lift r ∈ Set.range s.lift := ⟨r, rfl⟩
    rw [hs] at this
    exact this
  let res : D.kSubstructure → Residue D.valuationSubring := fun x =>
    IsLocalRing.residue D.valuationSubring ⟨x, D.K_le_valuationSubring x.2⟩
  have hlift_res : ∀ x : D.kSubstructure, s.lift (res x) = x := by
    intro x
    have hinj := D.bijective_residue_K.1
    have h := hinj (a₁ := ⟨s.lift (res x), hliftK _⟩) (a₂ := ⟨x, x.2⟩) (by
      show IsLocalRing.residue D.valuationSubring ⟨s.lift (res x), _⟩ =
        IsLocalRing.residue D.valuationSubring ⟨x, _⟩
      rw [s.reduce])
    exact congrArg Subtype.val h
  refine ⟨{ toFun := res
            invFun := fun r => ⟨s.lift r, hliftK r⟩
            left_inv := fun x => Subtype.ext (hlift_res x)
            right_inv := fun r => s.reduce r
            map_fun' := ?_
            map_rel' := ?_ }, fun x => rfl⟩
  · intro n f x
    have hx : (fun i => ((x i : D.kSubstructure) : M)) = s.lift ∘ (res ∘ x) :=
      funext fun i => (hlift_res (x i)).symm
    show IsLocalRing.residue D.valuationSubring ⟨funMap f (fun i => ((x i : D.kSubstructure) : M)), _⟩ =
      funMap f (res ∘ x)
    simp only [hx, ← s.lift.map_fun]
    exact s.reduce _
  · intro n r x
    have hx : (fun i => ((x i : D.kSubstructure) : M)) = s.lift ∘ (res ∘ x) :=
      funext fun i => (hlift_res (x i)).symm
    show RelMap r (res ∘ x) ↔ RelMap r (fun i => ((x i : D.kSubstructure) : M))
    rw [hx, s.lift.map_rel]

end TKVFModel

end PseudoExp.Section2
