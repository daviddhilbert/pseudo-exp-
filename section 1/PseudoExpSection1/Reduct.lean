module

public import PseudoExpSection1.Cited

/-!
# P1: every model of `T_an^D` is, as an `L_an`-structure, a model of `T_an`

`T_an = Th(ℝ_an)` in `L_an`. A model of `T = T_an^D`, the universal part of `Th(ℝ_an^D)`, reducts
along `lanToLanD : L_an →ᴸ L_an^D` to a model of `T_an`, by DMM94's universal axiomatization
(`DMM94UniversalTan`).
-/

@[expose] public section

namespace PseudoExp.Section1

open FirstOrder FirstOrder.Language

/-- **P1.** Every model of `T_an^D`, with the `L_an`-structure obtained along `lanToLanD`, is a
model of `T_an = Th(ℝ_an)`. -/
theorem models_Tan_of_TanD (h : DMM94UniversalTan) (N : Type*) [LanD.Structure N] [Nonempty N]
    [N ⊨ TanD] : @Theory.Model Lan N (lanToLanD.reduct N) Tan := by
  let _ := lanToLanD.reduct N
  have : lanToLanD.IsExpansionOn N := LHom.isExpansionOn_reduct _ _
  refine ⟨fun φ hφ => ?_⟩
  have hR : ℝ ⊨ lanToLanD.onSentence φ := (lanToLanD.realize_onSentence (M := ℝ) φ).mpr hφ
  have hN : N ⊨ lanToLanD.onSentence φ :=
    (h _ ((Language.mem_completeTheory).mpr hR)).realize_sentence N
  exact (lanToLanD.realize_onSentence (M := N) φ).mp hN

end PseudoExp.Section1
