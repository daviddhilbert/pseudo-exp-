module

public import PseudoExpSection4.Lift3

/-!
# `𝕃` on classes, and Lemma 4.20

* `Hyp4K.lone i c`: the class of `𝕃_i(X)` for any object `X` of class `c`.
* `Hyp4K.lbar : 𝒪[X] →+ GVF`: the class of `𝕃U` from the class of `U` (`Hyp4K.lift_class`).
* `Hyp4K.lbar_cbstep`: a blowup step does not change `𝕃` on classes, by
  `𝕃_{j+1}(C) ≅ 𝕃_{j+1}(C × Q) ⊔ 𝕃_j(C)`.
* `Hyp4K.lemma_4_20`: **Lemma 4.20**, blowups do not change `𝕃`.
-/

@[expose] public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 PseudoExp.Section4
  Polynomial SignedValuedData

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

variable {D : TKVFModel hT hexp M} {S : Set M}

/-- An object of a given class. -/
noncomputable def Hyp4K.kobjOf (H : D.Hyp4K S) (c : DimEuler) : D.KObj S :=
  (H.kcls_surjective c).choose

theorem Hyp4K.kcls_kobjOf (H : D.Hyp4K S) (c : DimEuler) : H.kcls (H.kobjOf c) = c :=
  (H.kcls_surjective c).choose_spec

/-- The class of `𝕃_i(X)` for `X` of class `c`. -/
noncomputable def Hyp4K.lone (H : D.Hyp4K S) (i : ℕ) (c : DimEuler) : GVF H.closed :=
  ⟦liftOne H.closed i (H.kobjOf c)⟧

theorem Hyp4K.lone_eq (H : D.Hyp4K S) (i : ℕ) (X : D.KObj S) :
    H.lone i (H.kcls X) = ⟦liftOne H.closed i X⟧ :=
  Quotient.sound (liftOne_congr H.closed i ((H.iso_iff _ _).mpr (H.kcls_kobjOf _)))

theorem Hyp4K.lone_add (H : D.Hyp4K S) (i : ℕ) (c c' : DimEuler) :
    H.lone i (c + c') = H.lone i c + H.lone i c' := by
  rw [← H.kcls_kobjOf c, ← H.kcls_kobjOf c', ← H.kcls_sum, H.lone_eq, H.lone_eq, H.lone_eq,
    GVF.mk_add]
  exact Quotient.sound (H.liftOne_sum i _ _)

theorem Hyp4K.lone_zero (H : D.Hyp4K S) (i : ℕ) : H.lone i 0 = 0 := by
  rw [← H.kcls_empty 0, H.lone_eq]
  refine Quotient.sound (VFObj.iso_empty_of_eq H.closed _ _ ?_ rfl)
  ext z; exact ⟨fun h => h.2.elim, fun h => h.elim⟩

theorem Hyp4K.lone_blowup (H : D.Hyp4K S) (j : ℕ) (c : DimEuler) :
    H.lone (j + 1) c = H.lone (j + 1) (c * qcls) + H.lone j c := by
  rw [← H.kcls_kobjOf c, ← H.kcls_Q, ← H.kcls_prod, H.lone_eq, H.lone_eq, H.lone_eq, GVF.mk_add]
  exact Quotient.sound (H.liftOne_blowup j _)

/-- `𝕃` on classes: `𝒪[X] → GVF`. -/
noncomputable def Hyp4K.lbar (H : D.Hyp4K S) : DimEuler[X] →+ GVF H.closed where
  toFun p := p.sum fun i c => H.lone i c
  map_zero' := sum_zero_index _
  map_add' p q := sum_add_index p q _ (fun i => H.lone_zero i) (fun i c c' => H.lone_add i c c')

theorem Hyp4K.lbar_monomial (H : D.Hyp4K S) (c : DimEuler) (i : ℕ) :
    H.lbar (C c * X ^ i) = H.lone i c := by
  show (C c * X ^ i).sum (fun i c => H.lone i c) = _
  rw [C_mul_X_pow_eq_monomial, sum_monomial_index _ _ (H.lone_zero i)]

/-- The class of `𝕃U` is `𝕃` of the class of `U`. -/
theorem Hyp4K.lift_class (H : D.Hyp4K S) {n : ℕ} (U : D.GObj S n) :
    (⟦liftG H.closed U⟧ : GVF H.closed) = H.lbar (H.gcls U) := by
  rw [liftG, GVF.mk_sigma, Hyp4K.gcls, map_sum]
  simp only [H.lbar_monomial]
  rw [← Fin.sum_univ_eq_sum_range (fun i => H.lone i (H.cvN U i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [H.cvN_of_lt, H.lone_eq]

/-- A blowup step does not change `𝕃` on classes. -/
theorem Hyp4K.lbar_cbstep (H : D.Hyp4K S) {p p' : DimEuler[X]} (h : CBStep p p') :
    H.lbar p' = H.lbar p := by
  obtain ⟨j, r, u, c, c', hj, -, -, rfl, rfl⟩ := h
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, H.lbar.map_add, H.lbar.map_add, H.lbar.map_add, H.lbar.map_add,
    H.lbar_monomial, H.lbar_monomial, H.lbar_monomial, H.lbar_monomial, H.lone_add, H.lone_add,
    H.lone_add, H.lone_blowup j' c]
  abel

theorem Hyp4K.lbar_cbstar (H : D.Hyp4K S) {p p' : DimEuler[X]} (h : CBStar p p') :
    H.lbar p' = H.lbar p := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact (H.lbar_cbstep hs).trans ih

/-- **Lemma 4.20.** A blowup `U♯` of `U ∈ Λ[≤ n]` has `𝕃U♯ ≅ 𝕃U`. -/
theorem Hyp4K.lemma_4_20 (H : D.Hyp4K S) {n : ℕ} {U W : D.GObj S n} (h : H.BlowupStar U W) :
    (liftG H.closed W).Iso (liftG H.closed U) := by
  have := (H.lift_class W).trans ((H.lbar_cbstar (H.cbstar_of_blowupStar h)).trans
    (H.lift_class U).symm)
  exact Quotient.exact this

/-- The "if" direction of Proposition 4.25: `(U, V) ∈ isp` gives `𝕃U ≅ 𝕃V`. -/
theorem Hyp4K.lift_iso_of_isp (H : D.Hyp4K S) {n : ℕ} {U V : D.GObj S n} (h : H.Isp U V) :
    (liftG H.closed U).Iso (liftG H.closed V) := by
  obtain ⟨U', V', hU, hV, hiso⟩ := h
  have hS0 := zero_mem_of_closed H.closed
  exact ((H.lemma_4_20 hU).symm hS0).trans ((liftG_congr H.closed hiso).trans (H.lemma_4_20 hV))

end TKVFModel

end PseudoExp.Section2
