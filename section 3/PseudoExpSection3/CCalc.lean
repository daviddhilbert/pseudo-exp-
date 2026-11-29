module

public import PseudoExpSection3.TKCalc
public import PseudoExpSection2.ResidueDefinable
import all Section2.ConvexLanguage

/-!
# Definable functions in the `T_convex`-reduct

`CFun1 P f`: `f : (α → M) → M` has a graph definable in the `T_convex`-reduct `(VF, 𝒪)` over `P`,
that is, `L_TRV`-definable over `P`. The field operations, constants from `P`, `𝒪`, `𝔪`, the
`rv`-fibers `{x | lg x = w}` and the `RV`-polydiscs are definable over their data.
-/

public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 Calc

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

variable (D : TKVFModel hT hexp M)

/-- `f` has a graph definable in the `T_convex`-reduct over `P`. -/
@[expose] def CFun1 (P : Set M) {α : Type*} (f : (α → M) → M) : Prop :=
  letI := convexStructure D.valuationSubring L
  DefFun1 (convexLanguage L) P f

/-- `F` has a graph definable in the `T_convex`-reduct over `P`. -/
@[expose] def CFunV (P : Set M) {α β : Type*} (F : (α → M) → (β → M)) : Prop :=
  letI := convexStructure D.valuationSubring L
  DefFun (convexLanguage L) P F

variable {D} {P : Set M} {α β γ : Type*} [Finite α] [Finite β] [Finite γ]

theorem cFun1_var (a : α) : D.CFun1 P fun u => u a := by
  let _ := convexStructure D.valuationSubring L; exact defFun1_var a

theorem cFun1_const {p : M} (hp : p ∈ P) : D.CFun1 P fun _ : α → M => p := by
  let _ := convexStructure D.valuationSubring L; exact defFun1_const hp

theorem CFun1.congr {f g : (α → M) → M} (hf : D.CFun1 P f) (e : ∀ u, f u = g u) :
    D.CFun1 P g := by
  have : f = g := funext e
  rwa [← this]

theorem CFun1.comp_vec {n : ℕ} {f : (Fin n → M) → M} (hf : D.CFun1 P f)
    {g : Fin n → (α → M) → M} (hg : ∀ i, D.CFun1 P (g i)) :
    D.CFun1 P fun u => f fun i => g i u := by
  let _ := convexStructure D.valuationSubring L; exact DefFun1.comp_vec hf hg

/-- An `L_T`-term gives a definable function. -/
theorem cFun1_lterm (t : L.Term α) : D.CFun1 P fun u => t.realize u := by
  let _ := convexStructure D.valuationSubring L
  have : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn M := convexStructure_expansion _
  have h : D.CFun1 P fun u => ((LHom.sumInl : L →ᴸ convexLanguage L).onTerm t).realize u :=
    defFun1_term _
  exact h.congr fun u => LHom.realize_onTerm _ t u

/-- An `L_T`-function symbol applied to definable functions. -/
theorem CFun1.funMap {n : ℕ} (f : L.Functions n) {g : Fin n → (α → M) → M}
    (hg : ∀ i, D.CFun1 P (g i)) : D.CFun1 P fun u => Structure.funMap f fun i => g i u := by
  have h1 : D.CFun1 P fun w : Fin n → M => Structure.funMap f w :=
    (cFun1_lterm (Term.func f fun i => Term.var i)).congr fun w => by
      simp [Term.realize]
  exact h1.comp_vec hg

theorem CFun1.comp_lterm2 {f g : (α → M) → M} (hf : D.CFun1 P f) (hg : D.CFun1 P g)
    (t : L.Term (Fin 2)) {op : M → M → M} (hop : ∀ x y, t.realize ![x, y] = op x y) :
    D.CFun1 P fun u => op (f u) (g u) := by
  have h1 : D.CFun1 P fun w : Fin 2 → M => op (w 0) (w 1) :=
    (cFun1_lterm t).congr fun w => by
      rw [← hop]; congr 1; funext i; fin_cases i <;> rfl
  refine (h1.comp_vec (g := ![f, g]) fun i => ?_).congr fun _ => rfl
  fin_cases i
  · exact hf
  · exact hg

theorem CFun1.comp_lterm1 {f : (α → M) → M} (hf : D.CFun1 P f) (t : L.Term (Fin 1))
    {op : M → M} (hop : ∀ x, t.realize ![x] = op x) : D.CFun1 P fun u => op (f u) := by
  have h1 : D.CFun1 P fun w : Fin 1 → M => op (w 0) :=
    (cFun1_lterm t).congr fun w => by
      rw [← hop]; congr 1; funext i; fin_cases i; rfl
  exact (h1.comp_vec (g := fun _ => f) fun _ => hf).congr fun _ => rfl

theorem CFun1.mul {f g : (α → M) → M} (hf : D.CFun1 P f) (hg : D.CFun1 P g) :
    D.CFun1 P fun u => f u * g u :=
  hf.comp_lterm2 hg (tMul hT (Term.var 0) (Term.var 1)) fun x y => by
    rw [realize_tMul D.interprets_terms]; rfl

theorem CFun1.sub {f g : (α → M) → M} (hf : D.CFun1 P f) (hg : D.CFun1 P g) :
    D.CFun1 P fun u => f u - g u :=
  hf.comp_lterm2 hg (tSub hT (Term.var 0) (Term.var 1)) fun x y => by
    rw [realize_tSub D.interprets_terms]; rfl

theorem CFun1.inv {f : (α → M) → M} (hf : D.CFun1 P f) : D.CFun1 P fun u => (f u)⁻¹ :=
  hf.comp_lterm1 (tInv hT (Term.var 0)) fun x => by
    rw [realize_tInv D.interprets_terms]; rfl

theorem CFun1.div {f g : (α → M) → M} (hf : D.CFun1 P f) (hg : D.CFun1 P g) :
    D.CFun1 P fun u => f u / g u :=
  (hf.mul hg.inv).congr fun u => by rw [div_eq_mul_inv]

theorem CFun1.add {f g : (α → M) → M} (hf : D.CFun1 P f) (hg : D.CFun1 P g) :
    D.CFun1 P fun u => f u + g u := by
  have h0 : D.CFun1 P fun _ : α → M => (0 : M) :=
    (cFun1_lterm (tZero hT)).congr fun u => realize_tZero D.interprets_terms _
  exact ((hf.sub (h0.sub hg))).congr fun u => by ring

theorem cDefOn_eq {f g : (α → M) → M} (hf : D.CFun1 P f) (hg : D.CFun1 P g) :
    D.CDefOn P {u | f u = g u} := by
  let _ := convexStructure D.valuationSubring L; exact definable_eq_fun hf hg

/-- `{u | f u ∈ 𝒪}`. -/
theorem cDefOn_mem_O {f : (α → M) → M} (hf : D.CFun1 P f) :
    D.CDefOn P {u | |D.vv (f u)| ≤ 1} := by
  let _ := convexStructure D.valuationSubring L
  have h0 : (∅ : Set M).Definable (convexLanguage L) {w : Fin 1 → M | |D.vv (w 0)| ≤ 1} := by
    rw [Set.empty_definable_iff]
    refine ⟨Relations.formula₁ (Sum.inr RingPredicate.mem : (convexLanguage L).Relations 1)
      (Term.var 0), ?_⟩
    ext w
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    refine Iff.trans ?_ (convexStructure_mem D.valuationSubring _).symm
    simp only [Matrix.cons_val_zero]
    exact Iff.rfl
  exact definable_congr ((DefFun1.preimage hf (h0.mono (Set.empty_subset P)))) fun u => Iff.rfl

/-- `{u | f u ∈ 𝔪}`. -/
theorem cDefOn_mem_m {f : (α → M) → M} (hf : D.CFun1 P f) :
    D.CDefOn P {u | |D.vv (f u)| < 1} := by
  have h0 : D.CFun1 P fun _ : α → M => (0 : M) :=
    (cFun1_lterm (tZero hT)).congr fun u => realize_tZero D.interprets_terms _
  refine ((cDefOn_mem_O hf).inter ((cDefOn_eq hf h0).union
    (cDefOn_mem_O hf.inv).compl)).congr ?_
  ext u
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
  set y := f u
  constructor
  · rintro ⟨h1, h0 | h2⟩
    · rw [h0, D.vv_zero, abs_zero]; exact zero_lt_one
    · have hy0 : y ≠ 0 := by
        rintro h; rw [h, inv_zero, D.vv_zero, abs_zero] at h2; exact h2 zero_le_one
      rw [D.vv_inv hy0, abs_inv] at h2
      have hpos : 0 < |D.vv y| := abs_pos.mpr (D.vv_ne_zero _ hy0)
      rw [inv_le_one₀ hpos, not_le] at h2
      exact h2
  · intro h
    refine ⟨h.le, ?_⟩
    by_cases hy0 : y = 0
    · exact Or.inl hy0
    · right
      rw [D.vv_inv hy0, abs_inv]
      have hpos : 0 < |D.vv y| := abs_pos.mpr (D.vv_ne_zero _ hy0)
      rw [inv_le_one₀ hpos, not_le]
      exact h

/-- The `rv`-fiber over a point `w ∈ KΔ ∩ P` is definable over `P`. -/
theorem cDefOn_lg_eq {f : (α → M) → M} (hf : D.CFun1 P f) {w : M} (hw : w ∈ D.KΔ)
    (hwP : w ∈ P) : D.CDefOn P {u | D.lg (f u) = w} := by
  by_cases hw0 : w = 0
  · subst hw0
    have h0 : D.CFun1 P fun _ : α → M => (0 : M) := cFun1_const hwP
    refine (cDefOn_eq hf h0).congr ?_
    ext u
    simp only [Set.mem_ofPred_eq, D.toSignedValuedData.lg_eq_zero_iff]
  · have hc : D.CFun1 P fun _ : α → M => w := cFun1_const hwP
    refine (cDefOn_mem_m ((hf.sub hc).div hc)).congr ?_
    ext u
    simp only [Set.mem_ofPred_eq]
    have hvw : 0 < |D.vv w| := abs_pos.mpr (D.vv_ne_zero w hw0)
    rw [D.vv_div hw0, abs_div, div_lt_one hvw]
    have e := D.toSignedValuedData.lg_eq_lg_iff (y := f u) hw0
    rw [D.toSignedValuedData.lg_of_mem_KΔ hw] at e
    exact e.symm

/-- An `RV`-polydisc with data in `P` is definable over `P`. -/
theorem cDefOn_rvPolydisc {n : ℕ} {w : Fin n → M} (hw : ∀ i, w i ∈ D.KΔ) (hwP : ∀ i, w i ∈ P)
    (F : Set (Fin n)) : D.CDefOn P (D.rvPolydisc w F) := by
  classical
  have h1 : D.CDefOn P (⋂ i, {x : Fin n → M | D.lg (x i) = w i}) := by
    let _ := convexStructure D.valuationSubring L
    exact Set.definable_iInter_of_finite fun i => cDefOn_lg_eq (cFun1_var i) (hw i) (hwP i)
  have h2 : D.CDefOn P (⋂ i, {x : Fin n → M | i ∈ F → x i = w i}) := by
    let _ := convexStructure D.valuationSubring L
    refine Set.definable_iInter_of_finite fun i => ?_
    by_cases hi : i ∈ F
    · exact (cDefOn_eq (cFun1_var i) (cFun1_const (hwP i))).congr (by ext x; simp [hi])
    · exact (cdefOn_univ (D := D)).congr (by ext x; simp [hi])
  refine (h1.inter h2).congr ?_
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, SignedValuedData.mem_rvPolydisc]
  exact ⟨fun ⟨h1, h2⟩ => ⟨funext h1, h2⟩, fun ⟨h1, h2⟩ => ⟨fun i => congrFun h1 i, h2⟩⟩

end TKVFModel

end PseudoExp.Section2
