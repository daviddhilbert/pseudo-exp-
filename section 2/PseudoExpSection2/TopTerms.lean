module

public import PseudoExpSection2.TKVFModels

/-!
# Top terms (Remark 2.17)

Since `L_T` is a functional language (its only relation symbol is the order), every atomic
`L_TK`-formula is equivalent, in every model of `TKVF`, to one of the forms `F = 0`, `F ≤ 0` or
`K(F)`. Replacing `K(F)` by `ac(F) = F`, the predicate `K` can be dropped. The term `F` is the
*top term* of the atomic formula.

* `IsTopAtomic`: the atomic formulas `F = 0` and `F ≤ 0`.
* `remark_2_17`: every atomic formula is equivalent in `TKVF` to a top atomic formula.
* `remark_2_17_qf`: every quantifier-free formula is equivalent in `TKVF` to a quantifier-free
  formula whose atomic subformulas are top atomic (`IsTopQF`).

The identity `K(x) ↔ ac x = x` is `SignedValuedData.mem_K_iff_ac_eq`.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u v w

variable {L : Language.{u, v}} (F : OrderedFieldTerms L) {α : Type*}

/-- The atomic formulas `t = 0` and `t ≤ 0`. -/
inductive IsTopAtomic : ∀ {n}, (LTK L).BoundedFormula α n → Prop
  | eq {n} (t : (LTK L).Term (α ⊕ Fin n)) : IsTopAtomic (t.bdEqual (zeroT F))
  | le {n} (t : (LTK L).Term (α ⊕ Fin n)) :
      IsTopAtomic ((leSym F).boundedFormula₂ t (zeroT F))

/-- Quantifier-free formulas built from top atomic formulas. -/
inductive IsTopQF : ∀ {n}, (LTK L).BoundedFormula α n → Prop
  | falsum {n} : IsTopQF (BoundedFormula.falsum (n := n))
  | of_isTopAtomic {n} {φ : (LTK L).BoundedFormula α n} (h : IsTopAtomic F φ) : IsTopQF φ
  | imp {n} {φ ψ : (LTK L).BoundedFormula α n} (h₁ : IsTopQF φ) (h₂ : IsTopQF ψ) :
      IsTopQF (φ.imp ψ)

variable {F}

theorem IsTopQF.isQF {n} {φ : (LTK L).BoundedFormula α n} (h : IsTopQF F φ) : φ.IsQF := by
  induction h with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isTopAtomic h =>
    cases h with
    | eq t => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | le t => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

variable {T : L.Theory} {E : Type w} [Field E] (hT : Hypogenous T E) (Texp : (Lexp L).Theory)

/-- Remark 2.17: every atomic `L_TK`-formula is equivalent in `TKVF` to `t = 0` or `t ≤ 0` for a
term `t`, its top term. -/
theorem remark_2_17 {n} (φ : (LTK L).BoundedFormula α n) (hφ : φ.IsAtomic) :
    ∃ ψ : (LTK L).BoundedFormula α n, IsTopAtomic hT.terms ψ ∧
      ∀ (M : Type w) [(LTK L).Structure M], M ⊨ TKVF hT Texp →
        ∀ (v : α → M) (xs : Fin n → M), φ.Realize v xs ↔ ψ.Realize v xs := by
  have key : ∀ (M : Type w) [(LTK L).Structure M], M ⊨ TKVF hT Texp →
      letI : L.Structure M := (LHom.sumInl : L →ᴸ LTK L).reduct M
      HasOrderedFieldStructure hT.terms M := fun M _ hM =>
    hasOrderedFieldStructure_of_models_TKVF hT hM
  cases hφ with
  | equal t₁ t₂ =>
    refine ⟨(subT hT.terms t₁ t₂).bdEqual (zeroT hT.terms), .eq _, fun M _ hM v xs => ?_⟩
    let _ : L.Structure M := (LHom.sumInl : L →ᴸ LTK L).reduct M
    obtain ⟨_, _, _, hF⟩ := key M hM
    show t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) ↔
      (subT hT.terms t₁ t₂).realize (Sum.elim v xs) = (zeroT hT.terms).realize (Sum.elim v xs)
    rw [realize_subT hF, realize_zeroT hF, sub_eq_zero]
  | rel R ts =>
    rcases R with r | r
    · obtain ⟨rfl, hr⟩ := hT.functional _ r
      refine ⟨(leSym hT.terms).boundedFormula₂ (subT hT.terms (ts 0) (ts 1)) (zeroT hT.terms),
        .le _, fun M _ hM v xs => ?_⟩
      let _ : L.Structure M := (LHom.sumInl : L →ᴸ LTK L).reduct M
      obtain ⟨_, _, _, hF⟩ := key M hM
      have hr' : r = hT.terms.le := hr
      subst hr'
      have h1 := hF.le ![(ts 0).realize (Sum.elim v xs), (ts 1).realize (Sum.elim v xs)]
      have h2 := hF.le ![(ts 0).realize (Sum.elim v xs) - (ts 1).realize (Sum.elim v xs), 0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_nonpos] at h1 h2
      have e : (fun i => (ts i).realize (Sum.elim v xs)) =
          ![(ts 0).realize (Sum.elim v xs), (ts 1).realize (Sum.elim v xs)] := by
        funext i; fin_cases i <;> rfl
      show (Relations.boundedFormula ((LHom.sumInl : L →ᴸ LTK L).onRelation hT.terms.le) ts).Realize
          v xs ↔ (Relations.boundedFormula₂ ((LHom.sumInl : L →ᴸ LTK L).onRelation hT.terms.le)
            (subT hT.terms (ts 0) (ts 1)) (zeroT hT.terms)).Realize v xs
      rw [BoundedFormula.realize_rel, BoundedFormula.realize_rel₂,
        LHom.map_onRelation, LHom.map_onRelation, realize_subT hF, realize_zeroT hF, e]
      exact h1.trans h2.symm
    · cases r
      refine ⟨(subT hT.terms (appT .ac (ts 0)) (ts 0)).bdEqual (zeroT hT.terms), .eq _,
        fun M _ hM v xs => ?_⟩
      let _ : L.Structure M := (LHom.sumInl : L →ᴸ LTK L).reduct M
      obtain ⟨_, _, _, hF⟩ := key M hM
      let _ : TopologicalSpace M := Preorder.topology M
      have : OrderTopology M := ⟨rfl⟩
      have hP := (models_TKVF_iff_props hT Texp hF).mp hM
      let D : SignedValuedData M :=
        { K := kSubfield hF hP.closed, vv := tkFun L .vv, ac := tkFun L .ac, π := tkFun L .π
          vv_zero := hP.single .vvZero, vv_mem := fun x hx => (hP.single .vvMem x hx).1
          vv_ne_zero := fun x hx => (hP.single .vvMem x hx).2, vv_mul := hP.single .vvMul
          vv_mono := fun x y hxy => hP.single .vvMono x y hxy
          abs_vv_le_one_of_mem := hP.single .vvK, ac_zero := hP.single .acZero
          ac_mem := fun x hx => (hP.single .acMem x hx).1
          ac_ne_zero := fun x hx => (hP.single .acMem x hx).2, ac_mul := hP.single .acMul
          ac_res := hP.single .acRes, ac_of_mem := hP.single .acOfMem
          ac_congr := hP.single .acCongr, π_of_not_mem := hP.single .πOff
          π_zero := hP.single .πZero, π_mul := fun x hx y hy => hP.single .πMul x y hx hy
          vv_π := hP.single .vvπ, ac_π := hP.single .acπ }
      have hK := D.mem_K_iff_ac_eq ((ts 0).realize (Sum.elim v xs))
      have e : (fun i => (ts i).realize (Sum.elim v xs)) = ![(ts 0).realize (Sum.elim v xs)] := by
        funext i; fin_cases i; rfl
      show (Relations.boundedFormula (kSym L) ts).Realize v xs ↔
        (subT hT.terms (appT .ac (ts 0)) (ts 0)).realize (Sum.elim v xs) =
          (zeroT hT.terms).realize (Sum.elim v xs)
      rw [BoundedFormula.realize_rel, realize_subT hF, realize_zeroT hF, realize_appT, sub_eq_zero,
        e]
      exact hK

/-- Remark 2.17 for quantifier-free formulas: every quantifier-free `L_TK`-formula is equivalent in
`TKVF` to a quantifier-free formula all of whose atomic subformulas are `t = 0` or `t ≤ 0`. -/
theorem remark_2_17_qf {n} (φ : (LTK L).BoundedFormula α n) (hφ : φ.IsQF) :
    ∃ ψ : (LTK L).BoundedFormula α n, IsTopQF hT.terms ψ ∧
      ∀ (M : Type w) [(LTK L).Structure M], M ⊨ TKVF hT Texp →
        ∀ (v : α → M) (xs : Fin n → M), φ.Realize v xs ↔ ψ.Realize v xs := by
  induction hφ with
  | falsum => exact ⟨.falsum, .falsum, fun _ _ _ _ _ => Iff.rfl⟩
  | of_isAtomic h =>
    obtain ⟨ψ, hψ, he⟩ := remark_2_17 hT Texp _ h
    exact ⟨ψ, .of_isTopAtomic hψ, he⟩
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨ψ₁, h₁, e₁⟩ := ih₁
    obtain ⟨ψ₂, h₂, e₂⟩ := ih₂
    refine ⟨ψ₁.imp ψ₂, .imp h₁ h₂, fun M _ hM v xs => ?_⟩
    simp only [BoundedFormula.realize_imp]
    exact imp_congr (e₁ M hM v xs) (e₂ M hM v xs)

end PseudoExp.Section2
