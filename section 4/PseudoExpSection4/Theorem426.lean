module

public import PseudoExpSection4.Prop425
public import PseudoExpSection4.Prop46Graded
public import PseudoExpSection4.Groupification

/-!
# Theorem 4.26: the universal additive invariant

* `Hyp4K.gobjOf`: an object of `Λ[≤ n]` with a prescribed class of degree at most `n`.
* `Hyp4X.lbar_eq_iff`: `𝕃 p = 𝕃 q` in `gsk VF_*` if and only if `p` and `q` have the same image
  in `𝒪 ⌞ 𝒪` (Proposition 4.25 and Remark 4.12).
* `Hyp4X.integral`: **Theorem 4.26**, the canonical isomorphism `∫ : gsk VF_* ≃+ 𝒪 ⌞ 𝒪`
  (`= gsk Λ[*] / isp` by Remark 4.12, `ispQuotEquiv`), with `∫ [A] = [U] / isp` if and only if
  `[A] = [𝕃U]` (`Hyp4X.integral_mk_eq_iff`).
* `Hyp4X.integral_inDim`: for each `n`, `∫` maps the classes of `VF_n` bijectively onto the
  classes of `Λ[≤ n]` modulo `isp` (with Proposition 4.6 for `VF_n`).
* `Hyp4X.groupEquiv`: upon groupification, `ggk VF_* ≃+ ℤ`.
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

/-- An object of `Λ[≤ n]` whose class has the coefficients of `p`. -/
noncomputable def Hyp4K.gobjOf (H : D.Hyp4K S) (p : DimEuler[X]) (n : ℕ) : D.GObj S n :=
  ⟨fun i => H.kobjOf (p.coeff i)⟩

theorem Hyp4K.gcls_gobjOf (H : D.Hyp4K S) {p : DimEuler[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    H.gcls (H.gobjOf p n) = p := by
  ext i
  rw [H.coeff_gcls]
  unfold Hyp4K.cvN
  split_ifs with h
  · exact H.kcls_kobjOf _
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- `𝕃 p = 𝕃 q` in `gsk VF_*` if and only if `p` and `q` have the same image in `𝒪 ⌞ 𝒪`. -/
theorem Hyp4X.lbar_eq_iff (H : D.Hyp4X S) (hF : VdDFamily H.vdd)
    (hin3 : Lemma423Input D S H.vdd) (hin7 : Lemma417Input D S) (p q : DimEuler[X]) :
    H.toHyp4K.lbar p = H.toHyp4K.lbar q ↔ toDE2 p = toDE2 q := by
  obtain ⟨n, hpn, hqn⟩ : ∃ n, p.natDegree ≤ n ∧ q.natDegree ≤ n :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨U, rfl⟩ : ∃ U : D.GObj S n, H.toHyp4K.gcls U = p := ⟨_, H.toHyp4K.gcls_gobjOf hpn⟩
  obtain ⟨V, rfl⟩ : ∃ V : D.GObj S n, H.toHyp4K.gcls V = q := ⟨_, H.toHyp4K.gcls_gobjOf hqn⟩
  rw [← H.toHyp4K.lift_class, ← H.toHyp4K.lift_class, ← H.toHyp4K.isp_iff,
    ← H.prop_4_25 hF hin3 hin7]
  exact Quotient.eq

/-- **Theorem 4.26**: the canonical isomorphism of Grothendieck semigroups
`∫ : gsk VF_* → gsk Λ[*] / isp ≅ 𝒪 ⌞ 𝒪`, `∫ 𝕃 p = p / isp`. -/
noncomputable def Hyp4X.integral (H : D.Hyp4X S) (hF : VdDFamily H.vdd)
    (hin3 : Lemma423Input D S H.vdd) (hin7 : Lemma417Input D S) : GVF H.closed ≃+ DimEuler2 where
  toFun x := toDE2 (H.toHyp4.prop_4_6 x).choose
  invFun c := H.toHyp4K.lbar (toDE2_surjective c).choose
  left_inv x := by
    have h1 := (H.toHyp4.prop_4_6 x).choose_spec
    have h2 := (toDE2_surjective (toDE2 (H.toHyp4.prop_4_6 x).choose)).choose_spec
    refine Eq.trans ?_ h1
    exact (H.lbar_eq_iff hF hin3 hin7 _ _).2 h2
  right_inv c := by
    have hq := (toDE2_surjective c).choose_spec
    have hp := (H.toHyp4.prop_4_6 (H.toHyp4K.lbar (toDE2_surjective c).choose)).choose_spec
    show toDE2 _ = c
    rw [(H.lbar_eq_iff hF hin3 hin7 _ _).1 hp, hq]
  map_add' x y := by
    have hx := (H.toHyp4.prop_4_6 x).choose_spec
    have hy := (H.toHyp4.prop_4_6 y).choose_spec
    have hxy := (H.toHyp4.prop_4_6 (x + y)).choose_spec
    show toDE2 _ = toDE2 _ + toDE2 _
    rw [← map_add]
    refine (H.lbar_eq_iff hF hin3 hin7 _ _).1 ?_
    rw [hxy, map_add, hx, hy]

theorem Hyp4X.integral_lbar (H : D.Hyp4X S) (hF : VdDFamily H.vdd)
    (hin3 : Lemma423Input D S H.vdd) (hin7 : Lemma417Input D S) (p : DimEuler[X]) :
    H.integral hF hin3 hin7 (H.toHyp4K.lbar p) = toDE2 p :=
  (H.lbar_eq_iff hF hin3 hin7 _ _).1 (H.toHyp4.prop_4_6 (H.toHyp4K.lbar p)).choose_spec

theorem Hyp4X.integral_mk_liftG (H : D.Hyp4X S) (hF : VdDFamily H.vdd)
    (hin3 : Lemma423Input D S H.vdd) (hin7 : Lemma417Input D S) {n : ℕ} (U : D.GObj S n) :
    H.integral hF hin3 hin7 ⟦liftG H.closed U⟧ = toDE2 (H.toHyp4K.gcls U) := by
  rw [H.toHyp4K.lift_class, H.integral_lbar]

/-- **Theorem 4.26**, the characterization: `∫ [A] = [U] / isp` if and only if `[A] = [𝕃U]`. -/
theorem Hyp4X.integral_mk_eq_iff (H : D.Hyp4X S) (hF : VdDFamily H.vdd)
    (hin3 : Lemma423Input D S H.vdd) (hin7 : Lemma417Input D S) (A : D.VFObj S) {n : ℕ}
    (U : D.GObj S n) :
    H.integral hF hin3 hin7 ⟦A⟧ = toDE2 (H.toHyp4K.gcls U) ↔ A.Iso (liftG H.closed U) := by
  rw [← H.integral_mk_liftG hF hin3 hin7 U, (H.integral hF hin3 hin7).injective.eq_iff]
  exact Quotient.eq

/-- **Theorem 4.26 for `VF_n`**: `∫` maps the classes of objects of `VF_n` bijectively onto the
classes of objects of `Λ[≤ n]` modulo `isp` (as elements of `𝒪 ⌞ 𝒪`). -/
theorem Hyp4X.integral_inDim (H : D.Hyp4X S) (hF : VdDFamily H.vdd)
    (hin3 : Lemma423Input D S H.vdd) (hin7 : Lemma417Input D S) (hd : D.DimHyp) (n : ℕ) :
    Set.BijOn (H.integral hF hin3 hin7) {x | ∃ A : D.VFObj S, A.InDim n ∧ ⟦A⟧ = x}
      {c | ∃ U : D.GObj S n, toDE2 (H.toHyp4K.gcls U) = c} := by
  refine ⟨?_, (H.integral hF hin3 hin7).injective.injOn, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨U, hU⟩ := H.toHyp4.prop_4_6_graded hd A hA
    exact ⟨U, ((H.integral_mk_eq_iff hF hin3 hin7 A U).2 hU).symm⟩
  · rintro _ ⟨U, rfl⟩
    exact ⟨⟦liftG H.closed U⟧, ⟨liftG H.closed U, liftG_inDim hd H.closed U, rfl⟩,
      H.integral_mk_liftG hF hin3 hin7 U⟩

/-- **Theorem 4.26**, upon groupification: `ggk VF_* ≃+ ℤ`, through `∫` and the Euler
characteristic. -/
noncomputable def Hyp4X.groupEquiv (H : D.Hyp4X S) (hF : VdDFamily H.vdd)
    (hin3 : Lemma423Input D S H.vdd) (hin7 : Lemma417Input D S) :
    Algebra.GrothendieckAddGroup (GVF H.closed) ≃+ ℤ :=
  groupEquivOfFactor
    (DimEuler2.euler.toAddMonoidHom.comp (H.integral hF hin3 hin7).toAddMonoidHom)
    (fun z => ⟨(H.integral hF hin3 hin7).symm (DimEuler2.ofDE (.pos 0 z)), by simp; rfl⟩)
    (fun f => ⟨zmultiplesHom _ (f ((H.integral hF hin3 hin7).symm 1)), by
      ext x
      have := DimEuler2.addHom_eq (f.comp (H.integral hF hin3 hin7).symm.toAddMonoidHom)
        (H.integral hF hin3 hin7 x)
      simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply,
        AddEquiv.symm_apply_apply] at this
      simp [this]⟩)

end TKVFModel

end PseudoExp.Section2
