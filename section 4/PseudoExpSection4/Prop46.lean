module

public import PseudoExpSection4.PullbackIso
public import PseudoExpSection3.Cor35Lit
public import PseudoExpSection3.Thm38One
public import PseudoExpSection3.KeyLemma3

/-!
# Proposition 4.6: `𝕃` is surjective on classes

* `Hyp4`: the standing hypotheses of this section from Proposition 4.6 on: those of `Hyp4K`, and
  those of Corollary 3.5 (the cited [Yin I, Corollary 5.6], `Γ(S)` nontrivial, `κ`-saturation with
  `#S < κ`).
* `Hyp4.exists_lift`: every object of `VF_*` is isomorphic to `𝕃U` for some `U ∈ Λ[≤ n]`.
* `Hyp4.prop_4_6`: `𝕃 : gsk Λ[*] → gsk VF_*` is onto (it is additive by construction,
  `Hyp4K.lbar`).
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

/-- The standing hypotheses from Proposition 4.6 on: `Hyp4K`, and those of Corollary 3.5. -/
structure Hyp4 (D : TKVFModel hT hexp M) (S : Set M) extends D.Hyp4K S where
  yin : D.YinCor56
  gamma : ∃ s ∈ S, s ≠ 0 ∧ |D.vv s| ≠ 1
  κ : Cardinal.{u}
  sat : letI := D.toLTKStructure; SaturatedExtension.IsSat (L := LTK L) M κ
  card : Cardinal.mk S < κ

/-- A valid chain, applied after padding, is `S`-definable. -/
theorem tkFunV_chain_pad {N ℓ : ℕ} {A : Set (Fin N → M)} {Tc : List (SComp M (N + ℓ))}
    (hv : D.Valid S (padTo ℓ A) Tc) :
    D.TKFunV S (fun x : Fin N → M => D.chainFun Tc (padPt ℓ x)) := by
  obtain ⟨s₀, hs₀, -, hcs⟩ := exists_finset_params hv (tkDef_univ (P := S) (α := Fin 0))
  have h1 : D.TKFunV S (D.chainFun Tc) := TKDef.mono (tkFunV_chainFun_of hcs) hs₀
  exact (tkFunV_padPt ℓ).comp h1

theorem chain_pad_injOn {N ℓ : ℕ} {A : Set (Fin N → M)} {Tc : List (SComp M (N + ℓ))}
    (hv : D.Valid S (padTo ℓ A) Tc) :
    Set.InjOn (fun x : Fin N → M => D.chainFun Tc (padPt ℓ x)) A := by
  intro x hx x' hx' e
  have := hv.geoValid.injOn ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩ e
  have := congrArg (unpad ℓ) this
  simpa using this

/-- **Proposition 4.6, on objects.** Every object of `VF_*` is isomorphic to `𝕃U` for some
`U ∈ Λ[≤ n]`. -/
theorem Hyp4.exists_lift (H : D.Hyp4 S) (A : D.VFObj S) :
    ∃ (n : ℕ) (U : D.GObj S n), A.Iso (liftG H.closed U) := by
  obtain ⟨ℓ, Tc, -, hv, hpb⟩ := cor_3_5 H.yin H.tconvex H.res H.val H.closed H.gamma H.sat
    H.card A.tkDef
  set φ := fun x : Fin A.m → M => D.chainFun Tc (padPt ℓ x)
  have hφ : D.TKFunV S φ := tkFunV_chain_pad hv
  have hX : D.TKDef S (φ '' A.carrier) := tkDef_image A.tkDef hφ
  have hXe : φ '' A.carrier = D.chainFun Tc '' padTo ℓ A.carrier := by
    rw [padTo, Set.image_image]
  have hpb' : D.IsRVPullback (φ '' A.carrier) := hXe ▸ hpb
  refine ⟨A.m + ℓ, pullbackG H.closed hX, ?_⟩
  exact (show A.Iso ⟨A.m + ℓ, φ '' A.carrier, hX⟩ from
    ⟨φ, hφ, (chain_pad_injOn hv).bijOn_image⟩).trans (pullback_iso H.closed hX hpb')

/-- **Proposition 4.6.** `𝕃` induces a surjective homomorphism `gsk Λ[*] → gsk VF_*` (additive by
construction; multiplicativity is in `Theorem426`). -/
theorem Hyp4.prop_4_6 (H : D.Hyp4 S) : Function.Surjective H.lbar := by
  intro a
  induction a using Quotient.inductionOn with
  | h A =>
    obtain ⟨n, U, hU⟩ := H.exists_lift A
    exact ⟨H.gcls U, (H.lift_class U).symm.trans (Quotient.sound hU).symm⟩

end TKVFModel

end PseudoExp.Section2
