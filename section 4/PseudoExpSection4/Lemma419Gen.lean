module

public import PseudoExpSection4.ContrIndex
public import PseudoExpSection4.Prop425

/-!
# Lemma 4.19 for all of `VF_1`

`Hyp4.lemma_4_19` is the form the proof of Lemma 4.21 uses: sets in `VF × KΔ^m`, proved from
Lemma 3.9 as in the paper. Here is the statement of the paper for sets of dimension at most `1`:
if `[A] = [B]` in `gsk VF_1`, the final objects of any standard contractions of `A` and `B` are
objects of `Λ[≤ 1]` with the same class in `𝒪 ⌞ 𝒪`, that is (Remark 4.12), `isp`-related. It is
stated for `A`, `B` in the same `VF^{n₀+1}`, with definably bijective `A`, `B`, and for standard
contractions in the default order (from the last coordinate to the first, `ContrEnd`); the paper
allows `A ⊆ VF^n`, `B ⊆ VF^{n'}` and any order.

This form is obtained from `Hyp4X.BijInv` (standard contractions of definably bijective sets have
the same class, from Lemma 4.17) and the index bound of Lemma 4.21 (`Hyp4X.contrEnd_deg_le`), not
from Lemma 3.9.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 PseudoExp.Section4

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

variable {D : TKVFModel hT hexp M} {S : Set M}

/-- With no `KΔ`-coordinates, `pr_VF A` is `A` itself, up to the arity `n + 0 = n`. -/
theorem dimDef_vfProj_zero (hd : D.DimHyp) {n : ℕ} {A : Set (Fin (n + 0) → M)}
    (hA : D.TKDef S A) : D.dimDef (vfProj A) ≤ D.dimDef A := by
  refine dimDef_le_of_injOn hd ((tkDef_vfProj hA).mono (Set.subset_univ _))
    (hA.mono (Set.subset_univ _)) (f := fun a => a ∘ Fin.cast (Nat.add_zero n))
    (tkFunV_comp_map (P := Set.univ) (Fin.cast (Nat.add_zero n))) ?_ ?_
  · rintro a ⟨c, hc⟩
    have : c = Fin.elim0 := funext fun i => i.elim0
    subst this
    have h := hc
    simp only [vfib, Set.mem_ofPred_eq, Fin.append_elim0] at h
    exact h
  · intro a _ b _ h
    funext i
    have := congrFun h (Fin.cast (Nat.add_zero n).symm i)
    simpa using this

/-- **Lemma 4.19** (sets of dimension at most `1` in `VF^{n₀+1}`): if `A`, `B` are definably
bijective, the final objects `Z`, `Z'` of any standard contractions of `A` and `B` are objects
of `Λ[≤ 1]` with the same class in `𝒪 ⌞ 𝒪`. Uses `Hyp4X.BijInv` (from Lemma 4.17) and the index
bound of Lemma 4.21. -/
theorem Hyp4X.lemma_4_19_vf1 (H : D.Hyp4X S) (hbij : H.BijInv) (hd : D.DimHyp) {n₀ : ℕ}
    {A B : Set (Fin (n₀ + 1 + 0) → M)} (hA : D.TKDef S A) (hB : D.TKDef S B)
    (hdA : D.dimDef A ≤ 1) (hdB : D.dimDef B ≤ 1)
    {f : (Fin (n₀ + 1 + 0) → M) → (Fin (n₀ + 1 + 0) → M)} (hf : D.TKFunV S f)
    (hfb : Set.BijOn f A B) {m₁ m₁' : ℕ} {Fl₁ : Finset (Fin m₁)} {Fl₁' : Finset (Fin m₁')}
    {Z : Set (Fin m₁ → M)} {Z' : Set (Fin m₁' → M)}
    (hc : ContrEnd D S (n₀ + 1) 0 ∅ A m₁ Fl₁ Z) (hc' : ContrEnd D S (n₀ + 1) 0 ∅ B m₁' Fl₁' Z') :
    (∀ z ∈ Z, deg Fl₁ z ≤ 1) ∧ (∀ z ∈ Z', deg Fl₁' z ≤ 1) ∧
      τG H.vdd Fl₁ Z = τG H.vdd Fl₁' Z' := by
  have hK : ∀ {X : Set (Fin (n₀ + 1 + 0) → M)}, D.KTail X := fun _ _ _ l => l.elim0
  have hdeg : ∀ {X : Set (Fin (n₀ + 1 + 0) → M)}, ∀ a, ∀ t ∈ vfib X a,
      deg (∅ : Finset (Fin 0)) t ≤ 0 := fun a t _ => by rw [deg_empty]
  have hdim : ∀ {X : Set (Fin (n₀ + 1 + 0) → M)}, D.TKDef S X → D.dimDef X ≤ 1 →
      projectionDimension (vfProj X) ≤ 1 := fun hX h =>
    projectionDimension_le_of_dimDef hd (tkDef_vfProj hX) ((dimDef_vfProj_zero hd hX).trans h)
  refine ⟨fun z hz => ?_, fun z hz => ?_, hbij hA hB hK hK hf hfb hc.contrVal hc'.contrVal⟩
  · simpa using H.contrEnd_deg_le hd (n₀ + 1) hA hK hdeg (hdim hA hdA) hc z hz
  · simpa using H.contrEnd_deg_le hd (n₀ + 1) hB hK hdeg (hdim hB hdB) hc' z hz

end TKVFModel

end PseudoExp.Section2
