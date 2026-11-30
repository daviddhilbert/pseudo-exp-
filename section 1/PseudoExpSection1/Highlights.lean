module

public import PseudoExpSection1.HahnModel
public import PseudoExpSection2.Completeness
public import PseudoExpSection2.QECore
public import PseudoExpSection2.Substructures

/-!
# P16: the first highlighted result

Section 1 of the paper: the first-order structure on `ℝ((t^ℝ))` described in Section 1 has a
universal axiomatization, and it eliminates quantifiers.

`highlight_1`: with the `L_TK`-structure of the Hahn model `hahnD` (M3, on the expansion `e`),

* `ℝ((t^ℝ)) ⊨ TKVF`;
* substructures of models of `TKVF` are models (Section 2's `TKVF.substructure_models`). This is
  the semantic form of a universal axiomatization; the passage to universal axioms (Łoś–Tarski) is
  not formalized, and `TKVF` as written is not a set of universal sentences, since its
  `T`-convexity scheme has the totality and continuity of a definable function as premises;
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

/-- **P16. The first highlighted result.** The structure of Section 1 on `ℝ((t^ℝ))`, the
`L_TK`-structure of the Hahn model `hahnD` (`vv`, `ac`, `π`, `K`, `exp`, `log` of M3 on the expansion
`e`), is a model of `TKVF`; models of `TKVF` are closed under substructures; `TKVF` eliminates
quantifiers; and `TKVF` axiomatizes the complete theory of this structure. -/
theorem highlight_1 (h : DMMFacts) [LanD.Structure RealHahn] (e : ℝ ↪ₑ[LanD] RealHahn)
    (he : ∀ r, e r = hC r) (hF : InterpretsOrderedFieldTerms (A := RealHahn) termsD)
    (hull : VdDL27)
    {Tconvex : (convexLanguage LanD).Theory} (hTc : TConvexQE (hypogenous_TanD h) Tconvex)
    (hres : ResidualStep (hypogenous_TanD h) (epigenous_TexpD h))
    (hval : ValuationalStep (hypogenous_TanD h) (epigenous_TexpD h)) :
    letI := (hahnD h e he hF hull).toLTKStructure
    RealHahn ⊨ TKVF (hypogenous_TanD h) TexpD ∧
      (∀ (M : Type) [(LTK LanD).Structure M], M ⊨ TKVF (hypogenous_TanD h) TexpD →
        ∀ N : (LTK LanD).Substructure M, N ⊨ TKVF (hypogenous_TanD h) TexpD) ∧
      EliminatesQuantifiers (TKVF (hypogenous_TanD h) TexpD) ∧
      ∀ φ : (LTK LanD).Sentence,
        RealHahn ⊨ φ ↔ TKVF (hypogenous_TanD h) TexpD ⊨ᵇ φ := by
  letI := (hahnD h e he hF hull).toLTKStructure
  haveI : RealHahn ⊨ TKVF (hypogenous_TanD h) TexpD := (hahnD h e he hF hull).models_TKVF
  refine ⟨(hahnD h e he hF hull).models_TKVF,
    fun M _ hM N => TKVF.substructure_models _ (epigenous_TexpD h) hM N,
    eliminatesQuantifiers_TKVF _ _ hTc hres hval, fun φ => ?_⟩
  exact (isComplete_TKVF_an h ⟨_, e, he, hF⟩ hull hTc hres hval).realize_sentence_iff φ RealHahn

end PseudoExp.Section1
