module

public import PseudoExpSection4.MainYin
public import PseudoExpSection4.Prop46Ring
public import PseudoExpSection4.Lemma419Gen

/-!
# The remaining results of Section 4 from the cited results of Yin I

The results below are stated with the input `Hyp4X.BijInv`; here it is discharged by
`Hyp4X.bijInv_of_yin`, from `VdDFamily` and the cited `YinLemma524` and `YinLemma526` (Yin I,
Lemmas 5.24 and 5.26), as in `MainYin`.

* `Hyp4X.integralRingIspYin`, `Hyp4X.integralRingIspYin_mk_eq_iff`: **Theorem 4.26** onto
  `gsk Λ[*] / isp`.
* `Hyp4X.integral_one_yin`: `∫ 1 = 1`; `Hyp4X.groupEquivYin_of`: the commuting square of
  Theorem 4.26 (the groupification sends `x` to the Euler characteristic of `∫ x`).
* `Hyp4X.gvfCommSemiringYin`: `gsk VF_*` as a commutative semiring, transported along `∫`. (The
  structure `Hyp4.gvfSemiring`, transported along `𝕃`, has the same operations and needs no input.)
* `Hyp4X.ggkRingEquivYin`, `Hyp4X.ggk_of_mul_yin`, `Hyp4X.ggk_of_one_yin`: **Theorem 4.26, upon
  groupification, as rings**: `ggk VF_* ≃+* ℤ`.
* `Hyp4X.lemma_4_19_vf1_yin`: **Lemma 4.19** for sets of dimension at most `1` in `VF^{n₀+1}`.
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

open SignedValuedData

variable {D : TKVFModel hT hexp M} {S : Set M}

/-- **Theorem 4.26**, from Yin I, Lemmas 5.24 and 5.26: `∫ : gsk VF_* ≃+* gsk Λ[*] / isp`, the
quotient of the semiring `gsk Λ[*]` by the semiring congruence `isp[*]`. -/
noncomputable def Hyp4X.integralRingIspYin (H : D.Hyp4X S) (hF : VdDFamily H.vdd)
    (hY4 : YinLemma524 D) (hY6 : YinLemma526 D H.vdd) :
    GVF H.closed ≃+* H.toHyp4K.ispLam.Quotient :=
  H.integralRingIsp (H.bijInv_of_yin hF hY4 hY6)

/-- **Theorem 4.26**, the characterization, from Yin I: `∫ [A] = [U] / isp` if and only if
`[A] = [𝕃U]`. -/
theorem Hyp4X.integralRingIspYin_mk_eq_iff (H : D.Hyp4X S) (hF : VdDFamily H.vdd)
    (hY4 : YinLemma524 D) (hY6 : YinLemma526 D H.vdd) (A : D.VFObj S) (U : D.LamObj S) :
    H.integralRingIspYin hF hY4 hY6 ⟦A⟧ =
        ((⟦U⟧ : GLam H.toHyp4K) : H.toHyp4K.ispLam.Quotient) ↔
      A.Iso (liftG H.closed U.2) :=
  H.integralRingIsp_mk_eq_iff (H.bijInv_of_yin hF hY4 hY6) A U

/-- `∫ 1 = 1`, from Yin I. -/
theorem Hyp4X.integral_one_yin (H : D.Hyp4X S) (hF : VdDFamily H.vdd) (hY4 : YinLemma524 D)
    (hY6 : YinLemma526 D H.vdd) : H.integralRingYin hF hY4 hY6 1 = 1 :=
  H.integral_one (H.bijInv_of_yin hF hY4 hY6)

/-- **The commuting square of Theorem 4.26**, from Yin I: the groupification
`ggk VF_* ≃+ ℤ` sends the image of `x ∈ gsk VF_*` to the Euler characteristic of `∫ x`. -/
theorem Hyp4X.groupEquivYin_of (H : D.Hyp4X S) (hF : VdDFamily H.vdd) (hY4 : YinLemma524 D)
    (hY6 : YinLemma526 D H.vdd) (x : GVF H.closed) :
    H.groupEquivYin hF hY4 hY6 (Algebra.GrothendieckAddGroup.of x) =
      DimEuler2.euler (H.integralRingYin hF hY4 hY6 x) :=
  H.groupEquiv_of (H.bijInv_of_yin hF hY4 hY6) x

/-- `gsk VF_*`, with the disjoint union and the product, is a commutative semiring (transported
along `∫`), from Yin I. -/
@[instance_reducible]
noncomputable def Hyp4X.gvfCommSemiringYin (H : D.Hyp4X S) (hF : VdDFamily H.vdd)
    (hY4 : YinLemma524 D) (hY6 : YinLemma526 D H.vdd) : CommSemiring (GVF H.closed) :=
  H.gvfCommSemiring (H.bijInv_of_yin hF hY4 hY6)

/-- **Theorem 4.26, upon groupification, as rings**, from Yin I: `ggk VF_* ≃+* ℤ`, with the
multiplication for which `of : gsk VF_* → ggk VF_*` is multiplicative
(`Hyp4X.ggk_of_mul_yin`, `Hyp4X.ggk_of_one_yin`). -/
noncomputable def Hyp4X.ggkRingEquivYin (H : D.Hyp4X S) (hF : VdDFamily H.vdd)
    (hY4 : YinLemma524 D) (hY6 : YinLemma526 D H.vdd) :
    letI := commRingOfAddEquiv (H.groupEquiv (H.bijInv_of_yin hF hY4 hY6))
    Algebra.GrothendieckAddGroup (GVF H.closed) ≃+* ℤ :=
  H.ggkRingEquiv (H.bijInv_of_yin hF hY4 hY6)

theorem Hyp4X.ggk_of_mul_yin (H : D.Hyp4X S) (hF : VdDFamily H.vdd) (hY4 : YinLemma524 D)
    (hY6 : YinLemma526 D H.vdd) (x y : GVF H.closed) :
    (letI := commRingOfAddEquiv (H.groupEquiv (H.bijInv_of_yin hF hY4 hY6))
     (Algebra.GrothendieckAddGroup.of (x * y) : Algebra.GrothendieckAddGroup (GVF H.closed)) =
      Algebra.GrothendieckAddGroup.of x * Algebra.GrothendieckAddGroup.of y) :=
  H.ggk_of_mul (H.bijInv_of_yin hF hY4 hY6) x y

theorem Hyp4X.ggk_of_one_yin (H : D.Hyp4X S) (hF : VdDFamily H.vdd) (hY4 : YinLemma524 D)
    (hY6 : YinLemma526 D H.vdd) :
    (letI := commRingOfAddEquiv (H.groupEquiv (H.bijInv_of_yin hF hY4 hY6))
     (Algebra.GrothendieckAddGroup.of 1 : Algebra.GrothendieckAddGroup (GVF H.closed)) = 1) :=
  H.ggk_of_one (H.bijInv_of_yin hF hY4 hY6)

/-- **Lemma 4.19** (sets of dimension at most `1` in `VF^{n₀+1}`), from Yin I: if `A`, `B` are
definably bijective, the final objects `Z`, `Z'` of any standard contractions of `A` and `B` are
objects of `Λ[≤ 1]` with the same class in `𝒪 ⌞ 𝒪`. -/
theorem Hyp4X.lemma_4_19_vf1_yin (H : D.Hyp4X S) (hF : VdDFamily H.vdd) (hY4 : YinLemma524 D)
    (hY6 : YinLemma526 D H.vdd) (hd : D.DimHyp) {n₀ : ℕ}
    {A B : Set (Fin (n₀ + 1 + 0) → M)} (hA : D.TKDef S A) (hB : D.TKDef S B)
    (hdA : D.dimDef A ≤ 1) (hdB : D.dimDef B ≤ 1)
    {f : (Fin (n₀ + 1 + 0) → M) → (Fin (n₀ + 1 + 0) → M)} (hf : D.TKFunV S f)
    (hfb : Set.BijOn f A B) {m₁ m₁' : ℕ} {Fl₁ : Finset (Fin m₁)} {Fl₁' : Finset (Fin m₁')}
    {Z : Set (Fin m₁ → M)} {Z' : Set (Fin m₁' → M)}
    (hc : ContrEnd D S (n₀ + 1) 0 ∅ A m₁ Fl₁ Z) (hc' : ContrEnd D S (n₀ + 1) 0 ∅ B m₁' Fl₁' Z') :
    (∀ z ∈ Z, deg Fl₁ z ≤ 1) ∧ (∀ z ∈ Z', deg Fl₁' z ≤ 1) ∧
      τG H.vdd Fl₁ Z = τG H.vdd Fl₁' Z' :=
  H.lemma_4_19_vf1 (H.bijInv_of_yin hF hY4 hY6) hd hA hB hdA hdB hf hfb hc hc'

end TKVFModel

end PseudoExp.Section2
