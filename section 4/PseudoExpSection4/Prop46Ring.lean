module

public import PseudoExpSection4.Theorem426Ring
public import PseudoExpSection4.GroupRing

/-!
# Proposition 4.6 as a semiring homomorphism

* `Hyp4K.lbar_mul`, `Hyp4K.lbar_one`: `𝕃 : 𝒪[X] → gsk VF_*` is multiplicative and unital.
* `Hyp4.gvfSemiring`: `gsk VF_*`, with the disjoint union and the product, is a commutative
  semiring. It is transported along `𝕃`, which is onto (Proposition 4.6) and preserves the
  operations, so no use is made of Lemma 4.17 (unlike `Hyp4X.gvfCommSemiring`, which goes through
  `∫`). The two structures have the same operations.
* `Hyp4.lbarRingHom`, `Hyp4.lbarRingHom_surjective`: **Proposition 4.6**: `𝕃` induces a
  surjective semiring homomorphism `𝒪[X] → gsk VF_*`; `Hyp4.liftRingHom`,
  `Hyp4.liftRingHom_mk`, `Hyp4.liftRingHom_surjective`: the same on the semiring `gsk Λ[*]`
  itself (`GLam`), `[U] ↦ [𝕃U]`.
* `Hyp4X.ggkRingEquiv`: **Theorem 4.26, groupification**: `ggk VF_* ≃+* ℤ`, with the
  multiplication for which `of : gsk VF_* → ggk VF_*` is multiplicative (`Hyp4X.ggk_of_mul`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 PseudoExp.Section4
  Polynomial

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

variable {D : TKVFModel hT hexp M} {S : Set M}

/-- `𝕃` is multiplicative. -/
theorem Hyp4K.lbar_mul (H : D.Hyp4K S) (p q : DimEuler[X]) :
    H.lbar (p * q) = H.lbar p * H.lbar q := by
  have hU := H.gcls_gobjOf (p := p) (n := p.natDegree) le_rfl
  have hV := H.gcls_gobjOf (p := q) (n := q.natDegree) le_rfl
  rw [← hU, ← hV, ← H.mk_liftG_mul, H.lift_class, H.lift_class]

/-- `𝕃` is unital: `𝕃(1)` is the class of a point. -/
theorem Hyp4K.lbar_one (H : D.Hyp4K S) : H.lbar 1 = 1 := by
  have e : (1 : DimEuler[X]) = C 1 * X ^ 0 := by rw [pow_zero, mul_one, map_one]
  rw [e, H.lbar_monomial, ← H.kcls_point, H.lone_eq]
  rfl

theorem Hyp4K.lbar_natCast (H : D.Hyp4K S) (n : ℕ) : H.lbar n = (n : GVF H.closed) := by
  induction n with
  | zero => rw [Nat.cast_zero, map_zero]; rfl
  | succ n ih =>
    rw [Nat.cast_succ, map_add, ih, H.lbar_one]
    rfl

theorem Hyp4K.lbar_pow (H : D.Hyp4K S) (p : DimEuler[X]) (n : ℕ) :
    H.lbar (p ^ n) = H.lbar p ^ n := by
  induction n with
  | zero => rw [pow_zero, H.lbar_one]; rfl
  | succ n ih =>
    rw [pow_succ, H.lbar_mul, ih]
    rfl

/-- **`gsk VF_*` is a commutative semiring**, transported along `𝕃` (onto by Proposition 4.6). -/
@[instance_reducible]
noncomputable def Hyp4.gvfSemiring (H : D.Hyp4 S) : CommSemiring (GVF H.closed) :=
  Function.Surjective.commSemiring H.toHyp4K.lbar H.prop_4_6 (map_zero _) H.toHyp4K.lbar_one
    (map_add _) H.toHyp4K.lbar_mul (fun n x => map_nsmul _ n x) H.toHyp4K.lbar_pow
    H.toHyp4K.lbar_natCast

/-- **Proposition 4.6**: `𝕃` as a semiring homomorphism `gsk Λ[*] = 𝒪[X] → gsk VF_*`. -/
noncomputable def Hyp4.lbarRingHom (H : D.Hyp4 S) :
    letI := H.gvfSemiring
    DimEuler[X] →+* GVF H.closed :=
  letI := H.gvfSemiring
  { H.toHyp4K.lbar with
    map_one' := H.toHyp4K.lbar_one
    map_mul' := H.toHyp4K.lbar_mul }

theorem Hyp4.lbarRingHom_apply (H : D.Hyp4 S) (p : DimEuler[X]) :
    (letI := H.gvfSemiring; H.lbarRingHom p) = H.toHyp4K.lbar p := rfl

/-- **Proposition 4.6**: the semiring homomorphism `𝕃` is onto. -/
theorem Hyp4.lbarRingHom_surjective (H : D.Hyp4 S) :
    (letI := H.gvfSemiring; Function.Surjective H.lbarRingHom) :=
  H.prop_4_6

/-- **Proposition 4.6**: `𝕃` as a semiring homomorphism `gsk Λ[*] → gsk VF_*`,
`[U] ↦ [𝕃U]` (`Hyp4.liftRingHom_mk`). -/
noncomputable def Hyp4.liftRingHom (H : D.Hyp4 S) :
    letI := H.gvfSemiring
    GLam H.toHyp4K →+* GVF H.closed :=
  letI := H.gvfSemiring
  H.lbarRingHom.comp (GLam.equiv H.toHyp4K).toRingHom

theorem Hyp4.liftRingHom_mk (H : D.Hyp4 S) (U : D.LamObj S) :
    (letI := H.gvfSemiring; H.liftRingHom ⟦U⟧) = ⟦liftG H.closed U.2⟧ :=
  (H.toHyp4K.lift_class U.2).symm

/-- **Proposition 4.6**: the semiring homomorphism `𝕃 : gsk Λ[*] → gsk VF_*` is onto. -/
theorem Hyp4.liftRingHom_surjective (H : D.Hyp4 S) :
    (letI := H.gvfSemiring; Function.Surjective H.liftRingHom) := by
  let := H.gvfSemiring
  exact H.lbarRingHom_surjective.comp (GLam.equiv H.toHyp4K).surjective

/-- `∫` preserves the multiplication of `gsk VF_*` and the unit, so `e ∘ of` is multiplicative
for the groupification `e : ggk VF_* ≃+ ℤ`. -/
theorem Hyp4X.groupEquiv_of (H : D.Hyp4X S) (hbij : H.BijInv) (x : GVF H.closed) :
    H.groupEquiv hbij (Algebra.GrothendieckAddGroup.of x) =
      DimEuler2.euler (H.integral hbij x) := by
  simp [Hyp4X.groupEquiv, groupEquivOfFactor, Algebra.GrothendieckAddGroup.lift]

/-- **Theorem 4.26, groupification, as rings**: `ggk VF_* ≃+* ℤ`, with the multiplication for
which `of` is multiplicative (`Hyp4X.ggk_of_mul`, `Hyp4X.ggk_of_one`). -/
noncomputable def Hyp4X.ggkRingEquiv (H : D.Hyp4X S) (hbij : H.BijInv) :
    letI := commRingOfAddEquiv (H.groupEquiv hbij)
    Algebra.GrothendieckAddGroup (GVF H.closed) ≃+* ℤ :=
  ringEquivOfAddEquiv (H.groupEquiv hbij)

theorem Hyp4X.ggk_of_mul (H : D.Hyp4X S) (hbij : H.BijInv) (x y : GVF H.closed) :
    (letI := commRingOfAddEquiv (H.groupEquiv hbij)
     (Algebra.GrothendieckAddGroup.of (x * y) : Algebra.GrothendieckAddGroup (GVF H.closed)) =
      Algebra.GrothendieckAddGroup.of x * Algebra.GrothendieckAddGroup.of y) :=
  of_mul_of (H.groupEquiv hbij) (fun a b => by
    rw [H.groupEquiv_of, H.groupEquiv_of, H.groupEquiv_of, H.integral_mul, map_mul]) x y

theorem Hyp4X.ggk_of_one (H : D.Hyp4X S) (hbij : H.BijInv) :
    (letI := commRingOfAddEquiv (H.groupEquiv hbij)
     (Algebra.GrothendieckAddGroup.of 1 : Algebra.GrothendieckAddGroup (GVF H.closed)) = 1) :=
  of_one (H.groupEquiv hbij) (by rw [H.groupEquiv_of, H.integral_one, map_one])

end TKVFModel

end PseudoExp.Section2
