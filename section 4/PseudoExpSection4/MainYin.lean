module

public import PseudoExpSection4.Theorem426Ring
public import PseudoExpSection4.Lemma417Derive

/-!
# The main results of Section 4 from the cited results of Yin I

Lemma 4.24, the independence of the order of contraction, Proposition 4.25 and Theorem 4.26,
with the hypotheses `YinLemma524` and `YinLemma526` (Yin I, Lemmas 5.24 and 5.26) in place of
the inputs `Lemma423Input` (derived: `Hyp4X.lemma423Input_of_yin`) and `Hyp4X.BijInv` (derived:
`Hyp4X.bijInv_of_yin`).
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

open SignedValuedData Equiv

variable {D : TKVFModel hT hexp M} {S : Set M}

/-- **Lemma 4.24**, from Yin I, Lemma 5.26. -/
theorem Hyp4X.lemma_4_24_yin (H : D.Hyp4X S) (hF : VdDFamily H.vdd)
    (hY6 : YinLemma526 D H.vdd) {n₀ m : ℕ} {Fl : Finset (Fin m)}
    {A : Set (Fin (n₀ + 1 + 1 + m) → M)} (hA : D.TKDef S A) (hK : D.KTail A) {c c' : DimEuler2}
    (hc : ContrVal S H.vdd (n₀ + 1 + 1) m Fl A c)
    (hc' : ContrVal S H.vdd (n₀ + 1 + 1) m Fl (swapLast A) c') : c = c' :=
  H.lemma_4_24 hF (H.lemma423Input_of_yin hF hY6) hA hK hc hc'

/-- **Independence of the order of contraction**, from Yin I, Lemma 5.26. -/
theorem Hyp4X.contrVal_perm_yin (H : D.Hyp4X S) (hF : VdDFamily H.vdd)
    (hY6 : YinLemma526 D H.vdd) {n m : ℕ} {Fl : Finset (Fin m)} {A : Set (Fin (n + m) → M)}
    (hA : D.TKDef S A) (hK : D.KTail A) (σ σ' : Perm (Fin n)) {c c' : DimEuler2}
    (hc : ContrVal S H.vdd n m Fl (permV σ A) c) (hc' : ContrVal S H.vdd n m Fl (permV σ' A) c') :
    c = c' :=
  H.contrVal_perm hF (H.lemma423Input_of_yin hF hY6) hA hK σ σ' hc hc'

/-- **Proposition 4.25**, from Yin I, Lemmas 5.24 and 5.26: for `U, V ∈ Λ[≤ n]`,
`[𝕃U] = [𝕃V]` if and only if `([U], [V]) ∈ isp`. -/
theorem Hyp4X.prop_4_25_yin (H : D.Hyp4X S) (hF : VdDFamily H.vdd) (hY4 : YinLemma524 D)
    (hY6 : YinLemma526 D H.vdd) {n : ℕ} (U V : D.GObj S n) :
    (liftG H.closed U).Iso (liftG H.closed V) ↔ H.toHyp4K.Isp U V :=
  H.prop_4_25 (H.bijInv_of_yin hF hY4 hY6) U V

/-- **Theorem 4.26**, from Yin I, Lemmas 5.24 and 5.26: the canonical isomorphism of
Grothendieck semirings `∫ : gsk VF_* ≃+* 𝒪 ⌞ 𝒪`. -/
noncomputable def Hyp4X.integralRingYin (H : D.Hyp4X S) (hF : VdDFamily H.vdd)
    (hY4 : YinLemma524 D) (hY6 : YinLemma526 D H.vdd) : GVF H.closed ≃+* DimEuler2 :=
  H.integralRing (H.bijInv_of_yin hF hY4 hY6)

/-- **Theorem 4.26**, the characterization, from Yin I: `∫ [A] = [U] / isp` if and only if
`[A] = [𝕃U]`. -/
theorem Hyp4X.integralRingYin_mk_eq_iff (H : D.Hyp4X S) (hF : VdDFamily H.vdd)
    (hY4 : YinLemma524 D) (hY6 : YinLemma526 D H.vdd) (A : D.VFObj S) {n : ℕ}
    (U : D.GObj S n) :
    H.integralRingYin hF hY4 hY6 ⟦A⟧ = toDE2 (H.toHyp4K.gcls U) ↔ A.Iso (liftG H.closed U) :=
  H.integral_mk_eq_iff (H.bijInv_of_yin hF hY4 hY6) A U

/-- **Theorem 4.26 for `VF_n`**, from Yin I. -/
theorem Hyp4X.integral_inDim_yin (H : D.Hyp4X S) (hF : VdDFamily H.vdd) (hY4 : YinLemma524 D)
    (hY6 : YinLemma526 D H.vdd) (hd : D.DimHyp) (n : ℕ) :
    Set.BijOn (H.integralRingYin hF hY4 hY6) {x | ∃ A : D.VFObj S, A.InDim n ∧ ⟦A⟧ = x}
      {c | ∃ U : D.GObj S n, toDE2 (H.toHyp4K.gcls U) = c} :=
  H.integral_inDim (H.bijInv_of_yin hF hY4 hY6) hd n

/-- **Theorem 4.26**, upon groupification, from Yin I: `ggk VF_* ≃+ ℤ`. -/
noncomputable def Hyp4X.groupEquivYin (H : D.Hyp4X S) (hF : VdDFamily H.vdd)
    (hY4 : YinLemma524 D) (hY6 : YinLemma526 D H.vdd) :
    Algebra.GrothendieckAddGroup (GVF H.closed) ≃+ ℤ :=
  H.groupEquiv (H.bijInv_of_yin hF hY4 hY6)

end TKVFModel

end PseudoExp.Section2
