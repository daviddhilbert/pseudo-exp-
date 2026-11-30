module

public import PseudoExpSection3.Special
public import Section3.Contraction

/-!
# `rv`-contractibility and generalized Euler's `Contractible`

Decision S2 of `REUSE.md` proposed reusing generalized Euler's `Contractible`, `DiscToDiscOn` and
`openDisc` (its section 3, already a dependency). Section 3 states `rv`-contractibility inline
(`lgv (T z) = lgv (T z') → lg (h z) = lg (h z')`) and in `RvContr`, and has its own `Dtdp` and
`oDisc` written with the signed valuation `vv` of a model of `TKVF`. generalized Euler's discs and
the disc-to-disc property are written with a valuation subring and its value group, so relating them
needs a translation between `vv` and that valuation, which is not built.

`rvContr_iff_contractible`: `RvContr` is generalized Euler's `Contractible`, read on the subtype of
the domain, with `lg ∘ T` on the source and `lg` on the target.
-/

public section

namespace PseudoExp.Section2

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] {D : SignedValuedData M}
  {N N' : ℕ}

theorem rvContr_iff_contractible (A : Set (Fin N → M)) (T : (Fin N → M) → (Fin N' → M))
    (h : (Fin N → M) → M) :
    RvContr (D := D) A T h ↔
      GeneralizedEuler.Section3.Contractible (fun x : A => D.lgv (T x)) D.lg (fun x : A => h x) :=
  ⟨fun H x y hxy => H x x.2 y y.2 hxy, fun H z hz z' hz' hzz => H ⟨z, hz⟩ ⟨z', hz'⟩ hzz⟩

end SignedValuedData

end PseudoExp.Section2
