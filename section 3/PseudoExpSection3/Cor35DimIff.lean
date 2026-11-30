module

public import PseudoExpSection3.Cor35Dim
public import PseudoExpSection2.DimensionUpper

/-!
# The paragraph after Corollary 3.5, second clause

The paragraph has two clauses. The first: if `dim(A) = 0`, then the image `A♯` under the special
bijection of Corollary 3.5 lies in `KΔ`. The second recalls that a nonempty `A` is definably
bijective to a set in `K`, or equivalently in `KΔ`, exactly when `dim(A) = 0`; the first clause adds
that a special bijection can serve as the witness.

The first clause is `cor_3_5_dim_zero` (`Cor35Dim`). The second is Remark 2.21 (c) of Section 2
(`remark_2_21_c`), in the setting `DimHyp` of Section 2, for definable sets with parameters, as there:
a nonempty definable `A ⊆ VF^n` has `dim(A) = 0` if and only if it has a definable injection into
some `K^l`. `dimDef_eq_zero_iff_KΔ` adds the equivalent form with `KΔ^l`: a point `w` of `KΔ` is
determined by `ac(w)/vv(w) ∈ K` and `vv(w) ∈ K` (`kco_mul_dco`), so an injection into `KΔ^l` gives
one into `K^{2l}`.

Both statements assume `A` nonempty, as `remark_2_21_c` does: the empty set has dimension `⊥`
(`dimDef`), yet it is definably bijective to the empty subset of `K^0`.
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

open SignedValuedData

variable {D : TKVFModel hT hexp M} {P : Set M}

theorem TKFun1.kco {α : Type*} [Finite α] {f : (α → M) → M} (hf : D.TKFun1 P f) :
    D.TKFun1 P fun u => D.kco (f u) := by
  let _ := D.toLTKStructure
  exact hf.comp_term1 (mulT hT.terms (appT .ac (Term.var 0)) (invT hT.terms (appT .vv (Term.var 0))))
    fun x => by rw [D.realize_kcoT]; rfl

/-- **The paragraph after Corollary 3.5, second clause, with `K`** (Remark 2.21 (c) of Section 2):
a nonempty definable `A ⊆ VF^n` has `dim(A) = 0` if and only if it is definably bijective to a set
in `K`, that is, it has a definable injection into some `K^l`. In the setting `DimHyp`. -/
theorem dimDef_eq_zero_iff_K (H : D.DimHyp) {n : ℕ} {A : Set (Fin n → M)}
    (hA : D.TKDef Set.univ A) (hne : A.Nonempty) :
    D.dimDef A = 0 ↔ ∃ (l : ℕ) (f : (Fin n → M) → Fin l → M),
      D.TKFunV Set.univ f ∧ Set.InjOn f A ∧ ∀ x ∈ A, ∀ j, f x j ∈ D.K := by
  rw [remark_2_21_c H hA hne]
  constructor
  · rintro ⟨l, f, hfdef, hinj, hK⟩
    refine ⟨l, fun x j => f x (Sum.inr j), ?_, fun x hx y hy hxy => hinj hx hy ?_,
      fun x hx j => hK x hx j⟩
    · have hf : D.TKFunV Set.univ f := hfdef
      exact tkFunV_of_coords fun j => hf.coord (Sum.inr j)
    · funext j
      rcases j with j | j
      · exact j.elim0
      · exact congrFun hxy j
  · rintro ⟨l, f, hfdef, hinj, hK⟩
    refine ⟨l, (fun x => Sum.elim (Fin.elim0 : Fin 0 → M) (f x) : (Fin n → M) → Fin 0 ⊕ Fin l → M),
      ?_, fun x hx y hy hxy => hinj hx hy ?_, ?_⟩
    · have h : D.TKFunV Set.univ
          (fun x => Sum.elim (Fin.elim0 : Fin 0 → M) (f x) : (Fin n → M) → Fin 0 ⊕ Fin l → M) := by
        refine tkFunV_of_coords fun j => ?_
        rcases j with j | j
        · exact j.elim0
        · exact (hfdef.coord j).congr fun x => rfl
      exact h
    · funext j
      exact congrFun hxy (Sum.inr j)
    · intro x hx j
      exact hK x hx j

/-- **The paragraph after Corollary 3.5, second clause, with `KΔ`**: a nonempty definable
`A ⊆ VF^n` has `dim(A) = 0` if and only if it has a definable injection into some `KΔ^l`. In the
setting `DimHyp`. -/
theorem dimDef_eq_zero_iff_KΔ (H : D.DimHyp) {n : ℕ} {A : Set (Fin n → M)}
    (hA : D.TKDef Set.univ A) (hne : A.Nonempty) :
    D.dimDef A = 0 ↔ ∃ (l : ℕ) (g : (Fin n → M) → Fin l → M),
      D.TKFunV Set.univ g ∧ Set.InjOn g A ∧ ∀ x ∈ A, ∀ j, g x j ∈ D.KΔ := by
  rw [dimDef_eq_zero_iff_K H hA hne]
  constructor
  · rintro ⟨l, f, hf, hinj, hK⟩
    exact ⟨l, f, hf, hinj, fun x hx j => D.toSignedValuedData.K_subset_KΔ (hK x hx j)⟩
  · rintro ⟨l, g, hg, hinj, hKΔ⟩
    refine ⟨l + l, fun x => Fin.append (fun j => D.kco (g x j)) (fun j => D.vv (g x j)), ?_,
      fun x hx y hy hxy => hinj hx hy ?_, ?_⟩
    · refine tkFunV_of_coords fun j => ?_
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · exact (TKFun1.kco (hg.coord j)).congr fun x => by simp only [Fin.append_left]
      · exact (TKFun1.vv (hg.coord j)).congr fun x => by simp only [Fin.append_right]
    · funext j
      have h1 := congrFun hxy (Fin.castAdd l j)
      have h2 := congrFun hxy (Fin.natAdd l j)
      simp only [Fin.append_left, Fin.append_right] at h1 h2
      rw [← D.kco_mul_dco (hKΔ x hx j), ← D.kco_mul_dco (hKΔ y hy j), dco, dco, h1, h2]
    · intro x hx j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [Fin.append_left]
        exact D.kco_mem _
      · simp only [Fin.append_right]
        by_cases h0 : g x j = 0
        · rw [h0, D.vv_zero]
          exact D.K.zero_mem
        · exact D.vv_mem _ h0

end TKVFModel

end PseudoExp.Section2
