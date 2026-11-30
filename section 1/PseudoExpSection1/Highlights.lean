module

public import PseudoExpSection1.HahnModel
public import PseudoExpSection2.Completeness
public import PseudoExpSection2.QECore
public import PseudoExpSection2.Substructures

/-!
# P16: the first highlighted result

Section 1 of the paper: the first-order structure on `ℝ((t^ℝ))` described in Section 1 has a
universal axiomatization, and it eliminates quantifiers.

`highlight_1`: with the structure of the Hahn model of `TKVF` (`exists_hahnTKVFModel_an`),

* `ℝ((t^ℝ)) ⊨ TKVF`;
* `TKVF` is universal: substructures of its models are models (Section 2's
  `TKVF.substructure_models`);
* `TKVF` eliminates quantifiers (Theorem 2.13, `eliminatesQuantifiers_TKVF`);
* `TKVF` axiomatizes the complete theory of `ℝ((t^ℝ))`: a sentence holds in `ℝ((t^ℝ))` exactly when
  `TKVF` entails it (Theorem 2.13, completeness, with the satisfiability of M4).

It assumes the cited inputs of M3 and Section 2's cited hypotheses of Theorem 2.13 for `T_an^D`.
-/

@[expose] public section

noncomputable section

set_option linter.style.haveILetI false

namespace PseudoExp.Section1

open FirstOrder FirstOrder.Language GeneralizedEuler.Section2 PseudoExp.Section2

/-- **P16. The first highlighted result.** The structure of Section 1 on `ℝ((t^ℝ))` is a model of
`TKVF`, a universal theory with quantifier elimination that axiomatizes its complete theory. -/
theorem highlight_1 (h : DMMFacts) (X : HahnExpansion) (hull : VdDL27)
    {Tconvex : (convexLanguage LanD).Theory} (hTc : TConvexQE (hypogenous_TanD h) Tconvex)
    (hres : ResidualStep (hypogenous_TanD h) (epigenous_TexpD h))
    (hval : ValuationalStep (hypogenous_TanD h) (epigenous_TexpD h)) :
    ∃ _ : (LTK LanD).Structure RealHahn,
      RealHahn ⊨ TKVF (hypogenous_TanD h) TexpD ∧
      (∀ (M : Type) [(LTK LanD).Structure M], M ⊨ TKVF (hypogenous_TanD h) TexpD →
        ∀ N : (LTK LanD).Substructure M, N ⊨ TKVF (hypogenous_TanD h) TexpD) ∧
      EliminatesQuantifiers (TKVF (hypogenous_TanD h) TexpD) ∧
      ∀ φ : (LTK LanD).Sentence,
        RealHahn ⊨ φ ↔ TKVF (hypogenous_TanD h) TexpD ⊨ᵇ φ := by
  obtain ⟨_, ⟨D⟩⟩ := exists_hahnTKVFModel_an h X hull
  letI := D.toLTKStructure
  haveI : RealHahn ⊨ TKVF (hypogenous_TanD h) TexpD := D.models_TKVF
  refine ⟨D.toLTKStructure, D.models_TKVF, fun M _ hM N => TKVF.substructure_models _ (epigenous_TexpD h) hM N,
    eliminatesQuantifiers_TKVF _ _ hTc hres hval, fun φ => ?_⟩
  exact (isComplete_TKVF_an h X hull hTc hres hval).realize_sentence_iff φ RealHahn

end PseudoExp.Section1
