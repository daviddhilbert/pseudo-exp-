module

public import PseudoExpSection4.KTransfer
public import PseudoExpSection4.DimEuler
public import PseudoExpSection3.Calculus

/-!
# `Def^C_K` and Theorem 4.2

* `KObj S`: the objects of `Def^C_K`, read inside `𝕌` (decision U1): `S`-definable subsets of
  powers of `K`. `KObj.Iso`: there is an `S`-definable bijection.
* `VdDEuler D`: the cited dimension and Euler characteristic of the o-minimal field `K`
  (decision U2), packaged as one invariant `cls` with values in `𝒪 = DimEuler`.
* `theorem_4_2`: two objects of `Def^C_K` are isomorphic iff they have the same o-minimal
  dimension and Euler characteristic.

The direction "⇐" produces a bijection definable in `K` with parameters from `K`; its parameters
are moved into `S` by the elementarity of `S` (`exists_bijOn_of_formula`).
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 PseudoExp.Section4

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

variable {D : TKVFModel hT hexp M} {P S : Set M}

/-! ### A small calculus for `TKDef` -/

section Calc

open FirstOrder.Language.Calc

variable {α β : Type*}

theorem tkDef_imp {X Y : Set (α → M)} (hX : D.TKDef P X) (hY : D.TKDef P Y) :
    D.TKDef P {v | v ∈ X → v ∈ Y} := by
  let _ := D.toLTKStructure; exact definable_imp hX hY

theorem tkDef_comp (e : α → β) {X : Set (α → M)} (h : D.TKDef P X) :
    D.TKDef P {v : β → M | v ∘ e ∈ X} := by
  let _ := D.toLTKStructure; exact definable_comp e h

/-- A set defined by an `L_TK`-formula without parameters, read along a map of variables. -/
theorem tkDef_realize (ψ : (LTK L).Formula α) (e : α → β) :
    D.TKDef P {v : β → M | (letI := D.toLTKStructure; ψ.Realize (v ∘ e))} := by
  let _ := D.toLTKStructure
  refine (Set.definable_iff_exists_formula_sum (L := LTK L)).mpr
    ⟨(ψ.relabel e).relabel Sum.inr, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Formula.realize_relabel]
  rfl

/-- Two blocks of coordinates agree. -/
theorem tkDef_eq_comp [Finite α] (e₁ e₂ : α → β) : D.TKDef P {v : β → M | v ∘ e₁ = v ∘ e₂} := by
  let _ := D.toLTKStructure
  have : {v : β → M | v ∘ e₁ = v ∘ e₂} = ⋂ a, {v | v (e₁ a) = v (e₂ a)} := by
    ext v; simp [funext_iff]
  rw [this]
  exact Set.definable_iInter_of_finite fun a => definable_eq_var (e₁ a) (e₂ a)

end Calc

theorem comp_sumElim_append {ι : Type*} {k m m' : ℕ} (w : ι → M) (a : Fin k → ι) (b : Fin m → ι)
    (c : Fin m' → ι) :
    w ∘ Sum.elim a (Fin.append b c) = Sum.elim (w ∘ a) (Fin.append (w ∘ b) (w ∘ c)) := by
  funext z
  rcases z with z | z
  · rfl
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) z <;> simp

/-! ### Moving parameters into `S` -/

/-- **Parameter descent for bijections.** Let `U ⊆ VF^m`, `V ⊆ VF^{m'}` be `S`-definable, and
let a formula `φ(c, x, y)` with a parameter tuple `p` define, on `U`, the graph of a bijection
`U → V`. Then there is an `S`-definable bijection `U → V`. Assumes the cited hypotheses of
Theorem 2.13, through the elementarity of `S`. -/
theorem exists_bijOn_of_formula {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp) (hS : TKClosed D S)
    (hS0 : (0 : M) ∈ S) {m m' k : ℕ} {U : Set (Fin m → M)} {V : Set (Fin m' → M)}
    (hU : D.TKDef S U) (hV : D.TKDef S V) (φ : (LTK L).Formula (Fin k ⊕ Fin (m + m')))
    (p : Fin k → M)
    (hgraph : ∃ g : (Fin m → M) → (Fin m' → M), Set.BijOn g U V ∧
      ∀ x ∈ U, ∀ y, (letI := D.toLTKStructure; φ.Realize (Sum.elim p (Fin.append x y))) ↔
        y = g x) :
    ∃ F : (Fin m → M) → (Fin m' → M), D.TKFunV S F ∧ Set.BijOn F U V := by
  classical
  letI := D.toLTKStructure
  -- the relation given by the parameter `c`
  let R : (Fin k → M) → (Fin m → M) → (Fin m' → M) → Prop := fun c x y =>
    φ.Realize (Sum.elim c (Fin.append x y))
  -- the parameters for which `R` is, on `U`, the graph of a bijection onto `V`
  let Good : (Fin k → M) → Prop := fun c =>
    (∀ x, x ∈ U → ∃ y, y ∈ V ∧ R c x y) ∧
    (∀ x, x ∈ U → ∀ y, R c x y → y ∈ V ∧ ∀ y', R c x y' → y' = y) ∧
    (∀ y, y ∈ V → ∃ x, x ∈ U ∧ R c x y) ∧
    (∀ x, x ∈ U → ∀ x', x' ∈ U → ∀ y, R c x y → R c x' y → x = x')
  have hR3 : ∀ {ι : Type} [Finite ι] (ec : Fin k → ι) (ex : Fin m → ι) (ey : Fin m' → ι),
      D.TKDef S {v : ι → M | R (v ∘ ec) (v ∘ ex) (v ∘ ey)} := by
    intro ι _ ec ex ey
    refine (tkDef_realize (P := S) φ (Sum.elim ec (Fin.append ex ey))).congr ?_
    ext v
    simp only [Set.mem_ofPred_eq, R, comp_sumElim_append]
  have hGood : D.TKDef S {c | Good c} := by
    refine TKDef.inter ?_ (TKDef.inter ?_ (TKDef.inter ?_ ?_))
    · -- ∀ x ∈ U, ∃ y ∈ V, R c x y
      refine tkDef_forall (R := fun c x => x ∈ U → ∃ y, y ∈ V ∧ R c x y) ?_
      refine (tkDef_imp (tkDef_comp Sum.inr hU)
        (tkDef_exists (R := fun (v : Fin k ⊕ Fin m → M) y => y ∈ V ∧
          R (v ∘ Sum.inl) (v ∘ Sum.inr) y)
          ((tkDef_comp Sum.inr hV).inter (hR3 (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr)
            Sum.inr)))).congr ?_
      ext v; rfl
    · -- ∀ x ∈ U, ∀ y, R c x y → y ∈ V ∧ ∀ y', R c x y' → y' = y
      refine tkDef_forall (R := fun c x => x ∈ U → ∀ y, R c x y → y ∈ V ∧
        ∀ y', R c x y' → y' = y) ?_
      refine (tkDef_imp (tkDef_comp Sum.inr hU)
        (tkDef_forall (R := fun (v : Fin k ⊕ Fin m → M) y => R (v ∘ Sum.inl) (v ∘ Sum.inr) y →
          y ∈ V ∧ ∀ y', R (v ∘ Sum.inl) (v ∘ Sum.inr) y' → y' = y)
          (tkDef_imp (hR3 (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr) Sum.inr)
            ((tkDef_comp Sum.inr hV).inter
              (tkDef_forall (R := fun (w : (Fin k ⊕ Fin m) ⊕ Fin m' → M) y' =>
                R (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inl ∘ Sum.inr) y' → y' = w ∘ Sum.inr)
                (tkDef_imp (hR3 (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl ∘ Sum.inr)
                  Sum.inr) (tkDef_eq_comp Sum.inr (Sum.inl ∘ Sum.inr)))))))).congr ?_
      ext v; rfl
    · -- ∀ y ∈ V, ∃ x ∈ U, R c x y
      refine tkDef_forall (R := fun c y => y ∈ V → ∃ x, x ∈ U ∧ R c x y) ?_
      refine (tkDef_imp (tkDef_comp Sum.inr hV)
        (tkDef_exists (R := fun (v : Fin k ⊕ Fin m' → M) x => x ∈ U ∧
          R (v ∘ Sum.inl) x (v ∘ Sum.inr))
          ((tkDef_comp Sum.inr hU).inter (hR3 (Sum.inl ∘ Sum.inl) Sum.inr
            (Sum.inl ∘ Sum.inr))))).congr ?_
      ext v; rfl
    · -- injectivity
      refine tkDef_forall (R := fun c x => x ∈ U → ∀ x', x' ∈ U → ∀ y, R c x y → R c x' y →
        x = x') ?_
      refine (tkDef_imp (tkDef_comp Sum.inr hU)
        (tkDef_forall (R := fun (v : Fin k ⊕ Fin m → M) x' => x' ∈ U → ∀ y,
          R (v ∘ Sum.inl) (v ∘ Sum.inr) y → R (v ∘ Sum.inl) x' y → v ∘ Sum.inr = x')
          (tkDef_imp (tkDef_comp Sum.inr hU)
            (tkDef_forall (R := fun (w : (Fin k ⊕ Fin m) ⊕ Fin m → M) y =>
              R (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inl ∘ Sum.inr) y →
              R (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inr) y → w ∘ Sum.inl ∘ Sum.inr = w ∘ Sum.inr)
              (tkDef_imp (hR3 (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl ∘ Sum.inr)
                Sum.inr)
                (tkDef_imp (hR3 (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr) Sum.inr)
                  (tkDef_eq_comp (Sum.inl ∘ Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr)))))))).congr ?_
      ext v; rfl
  -- `p` is good
  obtain ⟨g, hg, hgR⟩ := hgraph
  have hp : Good p := by
    refine ⟨fun x hx => ⟨g x, hg.mapsTo hx, (hgR x hx _).mpr rfl⟩, fun x hx y hy => ?_,
      fun y hy => ?_, fun x hx x' hx' y h1 h2 => ?_⟩
    · have e := (hgR x hx y).mp hy
      exact ⟨e ▸ hg.mapsTo hx, fun y' hy' => ((hgR x hx y').mp hy').trans e.symm⟩
    · obtain ⟨x, hx, rfl⟩ := hg.surjOn hy
      exact ⟨x, hx, (hgR x hx _).mpr rfl⟩
    · exact hg.injOn hx hx' (((hgR x hx y).mp h1).symm.trans ((hgR x' hx' y).mp h2))
  -- a good parameter in `S`
  obtain ⟨c, hc, hcS⟩ := exists_mem_of_tkDef hTc hres hval hS hS0 hGood ⟨p, hp⟩
  obtain ⟨h1, h2, h3, h4⟩ := hc
  -- the bijection: the unique `R`-partner on `U`, `0` elsewhere
  let F : (Fin m → M) → (Fin m' → M) := fun x =>
    if h : x ∈ U ∧ ∃ y, R c x y then h.2.choose else 0
  have hF : ∀ x ∈ U, R c x (F x) := by
    intro x hx
    have hex : x ∈ U ∧ ∃ y, R c x y := ⟨hx, (h1 x hx).imp fun _ h => h.2⟩
    simp only [F, dite_eq_left hex]
    exact hex.2.choose_spec
  refine ⟨F, ?_, ⟨fun x hx => (h2 x hx _ (hF x hx)).1, fun x hx x' hx' e => ?_,
    fun y hy => ?_⟩⟩
  · -- the graph of `F` is `S`-definable
    have hgr : {v : Fin m ⊕ Fin m' → M | v ∘ Sum.inr = F (v ∘ Sum.inl)} =
        {v | (v ∘ Sum.inl ∈ U → R c (v ∘ Sum.inl) (v ∘ Sum.inr)) ∧
          (v ∘ Sum.inl ∉ U → v ∘ Sum.inr = 0)} := by
      ext v
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro e
        refine ⟨fun hx => e ▸ hF _ hx, fun hx => ?_⟩
        rw [e]; simp [F, hx]
      · rintro ⟨ha, hb⟩
        by_cases hx : v ∘ Sum.inl ∈ U
        · exact (h2 _ hx _ (hF _ hx)).2 _ (ha hx)
        · rw [hb hx]; simp [F, hx]
    show D.TKDef S _
    rw [hgr]
    have hcS' : D.TKFunV S (fun _ : Fin m ⊕ Fin m' → M => c) := by
      let _ := D.toLTKStructure
      exact FirstOrder.Language.Calc.defFun_of_coords fun j =>
        FirstOrder.Language.Calc.defFun1_const (hcS j)
    -- substitute the parameter `c` from `S`
    have hRc : D.TKDef S {v : Fin m ⊕ Fin m' → M | R c (v ∘ Sum.inl) (v ∘ Sum.inr)} := by
      have h0 := hR3 (ι := Fin k ⊕ (Fin m ⊕ Fin m')) Sum.inl (Sum.inr ∘ Sum.inl)
        (Sum.inr ∘ Sum.inr)
      have h1' : D.TKDef S {v : Fin m ⊕ Fin m' → M | Sum.elim c v ∈
          {w : Fin k ⊕ (Fin m ⊕ Fin m') → M | R (w ∘ Sum.inl) (w ∘ Sum.inr ∘ Sum.inl)
            (w ∘ Sum.inr ∘ Sum.inr)}} := by
        let _ := D.toLTKStructure
        have hcomb : FirstOrder.Language.Calc.DefFun (LTK L) S
            (fun v : Fin m ⊕ Fin m' → M => Sum.elim c v) := by
          refine FirstOrder.Language.Calc.defFun_of_coords fun z => ?_
          rcases z with z | z
          · exact FirstOrder.Language.Calc.defFun1_const (hcS z)
          · exact FirstOrder.Language.Calc.defFun1_var z
        exact hcomb.preimage h0
      refine h1'.congr ?_
      ext v; rfl
    refine TKDef.inter (tkDef_imp (tkDef_comp Sum.inl hU) hRc) ?_
    have hZ : D.TKDef S {v : Fin m ⊕ Fin m' → M | ∀ j, v (Sum.inr j) = 0} := by
      let _ := D.toLTKStructure
      have : {v : Fin m ⊕ Fin m' → M | ∀ j, v (Sum.inr j) = 0} =
          ⋂ j, {v | v (Sum.inr j) = 0} := by ext v; simp
      rw [this]
      exact Set.definable_iInter_of_finite
        fun j => FirstOrder.Language.Calc.definable_eq_const (Sum.inr j) hS0
    refine (tkDef_imp (tkDef_comp Sum.inl hU).compl hZ).congr ?_
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    constructor
    · intro h hx; funext j; exact h hx j
    · intro h hx j; exact congrFun (h hx) j
  · exact h4 x hx x' hx' (F x) (hF x hx) (e ▸ hF x' hx')
  · obtain ⟨x, hx, hxy⟩ := h3 y hy
    exact ⟨x, hx, ((h2 x hx _ (hF x hx)).2 y hxy).symm⟩

end TKVFModel

end PseudoExp.Section2
