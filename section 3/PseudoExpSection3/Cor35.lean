module

public import PseudoExpSection3.Lemma34
import all Section2.ConvexLanguage

/-!
# Corollary 3.5, ambient form

**Corollary 3.5.** For any definable set `A ⊆ VF^n` there is a special bijection `T : A → A♯` such
that `A♯` is an `RV`-pullback.

The proof in the revised manuscript builds a special bijection `T` on `VF^n` such that every
polydisc of `T(VF^n)` is either contained in `T(A)` or disjoint from it, and then restricts `T` to
`A`. This file proves the first part, for any `S`-definable `RV`-pullback `B` in place of `VF^n`
(`cor_3_5_ambient`); it is the form used in the proofs of Lemma 3.7 and Theorem 3.8 (the base case
of Theorem 3.8 uses that `T(A ∖ ran λ)` is an `RV`-pullback). The restriction `T ↾ A` need not be a
special bijection on `A` in the sense of Definition 3.2 (a component of `T` may move a coordinate
that is frozen in the trace of `A`). Corollary 3.5 itself, `cor_3_5`, is proved with a repaired
argument in `Cor35Mod` and `Cor35Lit`.

The proof follows the manuscript. By quantifier elimination (Section 2), `A` is defined by a
quantifier-free formula with parameters from `S`; the predicate `K` is replaced by `t = ac(t)`. By
the induction on terms of Lemma 3.4, after successive special bijections every term of the formula
is locally `L_TRV`-definable, hence so is the indicator of `A`; one compactness round
(`key_lemma`) makes the indicator constant on the polydiscs of the image.
-/

public section

set_option linter.unusedSectionVars false

namespace FirstOrder.Language.Calc

variable {L' : Language} {M : Type*} [L'.Structure M] {P : Set M}

/-- A relation symbol defines a set without parameters. -/
theorem definable_relMap {l : ℕ} (R : L'.Relations l) :
    P.Definable L' {w : Fin l → M | Structure.RelMap R w} := by
  have h : (∅ : Set M).Definable L' {w : Fin l → M | Structure.RelMap R w} :=
    Set.empty_definable_iff.mpr ⟨R.formula fun i => Term.var i, by
      ext w
      simp [Formula.realize_rel]⟩
  exact h.mono (Set.empty_subset P)

end FirstOrder.Language.Calc

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 Calc

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M}

open Classical

/-! ### Preliminaries -/

theorem lg_one : D.lg (1 : M) = 1 :=
  D.toSignedValuedData.lg_of_mem_KΔ (D.toSignedValuedData.K_subset_KΔ D.K.one_mem)

/-- `x ∈ K` exactly when `x = ac(x)`: this removes the predicate `K` from formulas. -/
theorem mem_K_iff_eq_ac (x : M) : x ∈ D.K ↔ x = D.ac x := by
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · rw [hx0, D.ac_zero]
    · exact (D.ac_of_mem x hx hx0).symm
  · intro hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact D.K.zero_mem
    · rw [hx]; exact D.ac_mem x hx0

theorem cDefOn_relMapL {P : Set M} {l : ℕ} (R : L.Relations l) :
    D.CDefOn P {w : Fin l → M | Structure.RelMap R w} := by
  let _ := convexStructure D.valuationSubring L
  have : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn M := convexStructure_expansion _
  exact FirstOrder.Language.Calc.definable_congr (definable_relMap (L' := convexLanguage L)
    (P := P) ((LHom.sumInl : L →ᴸ convexLanguage L).onRelation R))
    fun w => by simp only [Set.mem_ofPred_eq, LHom.map_onRelation]

/-- Definability in `L_TK` over `P` is definability by a formula with finitely many parameters
from `P`. -/
theorem tkDef_exists_params {P : Set M} {α : Type*} {X : Set (α → M)} (h : D.TKDef P X) :
    ∃ (k : ℕ) (p : Fin k → M), (∀ i, p i ∈ P) ∧ ∃ φ : (LTK L).Formula (Fin k ⊕ α),
      X = {y | (letI := D.toLTKStructure; φ.Realize (Sum.elim p y))} := by
  let _ := D.toLTKStructure
  obtain ⟨A0, hA0, hd⟩ := (Set.definable_iff_finitely_definable).mp h
  rw [Set.definable_iff_exists_formula_sum] at hd
  obtain ⟨φ, rfl⟩ := hd
  let eq : (A0 : Set M) ≃ Fin A0.card :=
    (_root_.Equiv.subtypeEquivRight (fun x => Finset.mem_coe)).trans A0.equivFin
  refine ⟨A0.card, fun k => (eq.symm k : M), fun k => hA0 (eq.symm k).2,
    φ.relabel (Sum.map eq id), ?_⟩
  ext y
  simp only [Set.mem_ofPred_eq, Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext z
  rcases z with z | z <;> simp

/-- A set in which membership depends only on the `lg`-data, inside an `RV`-pullback, is an
`RV`-pullback. -/
theorem isRVPullback_of_saturated {n : ℕ} {Y Y' : Set (Fin n → M)} (hY : D.IsRVPullback Y)
    (hsub : Y' ⊆ Y) (hsat : ∀ y ∈ Y', ∀ y'' ∈ Y, D.lgv y'' = D.lgv y → y'' ∈ Y') :
    D.IsRVPullback Y' := by
  intro y hy
  obtain ⟨F, hF⟩ := hY y (hsub hy)
  refine ⟨F, ?_⟩
  rw [← hF]
  ext z
  exact ⟨fun h => ⟨hsub h.1, h.2⟩, fun h => ⟨hsat y hy z h.1 h.2, h.2⟩⟩

/-- `VF^n` is an `RV`-pullback. -/
theorem isRVPullback_univ {n : ℕ} : D.IsRVPullback (Set.univ : Set (Fin n → M)) := by
  intro x _
  refine ⟨{i | D.lgv x i = 0}, ?_⟩
  ext y
  simp only [SignedValuedData.lgFiber, SignedValuedData.rvPolydisc, Set.mem_univ, true_and,
    Set.mem_ofPred_eq]
  refine ⟨fun h => ⟨h, fun i hi => ?_⟩, fun h => h.1⟩
  have h0 : D.lg (y i) = 0 := by rw [← hi]; exact congrFun h i
  rw [D.toSignedValuedData.lg_eq_zero_iff.mp h0, hi]

variable {S : Set M}

/-! ### Indicators of locally `L_TRV`-definable conditions -/

/-- The indicator of an `L_TRV`-definable condition on finitely many locally `L_TRV`-definable
functions is locally `L_TRV`-definable. -/
theorem LocL.ite_pred {K k : ℕ} {X : Set (Fin K → M)} {gs : Fin k → (Fin K → M) → M}
    (hg : ∀ i, D.LocL S X (gs i)) {Q : Set (Fin k → M)} (hQ : D.CDefOn S Q) (h1 : (1 : M) ∈ S)
    (h0 : (0 : M) ∈ S) :
    D.LocL S X (fun y => if (fun i => gs i y) ∈ Q then 1 else 0) := by
  refine ⟨?_, fun y hy => ?_⟩
  · have hG : D.TKFunV S fun y => fun i => gs i y := tkFunV_of_coords fun i => (hg i).1
    let _ := D.toLTKStructure
    exact DefFun1.ite (hG.preimage hQ.tkDef) (tkFun1_const h1) (tkFun1_const h0)
  · choose μ hμ hag using fun i => (hg i).2 y hy
    refine ⟨fun z => if (fun i => μ i z) ∈ Q then 1 else 0, ?_, fun y' hy' hl => ?_⟩
    · have hG : D.CFunV (S ∪ D.KΔof S (D.lgv y)) fun z => fun i => μ i z := cFunV_of_coords hμ
      let _ := convexStructure D.valuationSubring L
      exact DefFun1.ite (hG.preimage' (hQ.mono Set.subset_union_left))
        (cFun1_const (Or.inl h1)) (cFun1_const (Or.inl h0))
    · simp only [hag _ y' hy' hl]

/-! ### Finitely many terms at once -/

/-- Finitely many `L_TK`-terms are made locally `L_TRV`-definable by one sequence of special
bijections. -/
theorem Hyp34.terms (H : D.Hyp34 S) {β : Type*} {k : ℕ} (ts : Fin k → (LTK L).Term β)
    {K : ℕ} {X : Set (Fin K → M)} (hX : D.TKDef S X) (hXpb : D.IsRVPullback X)
    (u : β → (Fin K → M) → M) (hu : ∀ b, D.LocL S X (u b)) :
    ∃ (K' : ℕ) (Y : Set (Fin K' → M)) (φ : (Fin K → M) → (Fin K' → M)), D.Reach S X Y φ ∧
      ∀ i, ∃ g, D.LocL S Y g ∧
        ∀ x ∈ X, g (φ x) = (letI := D.toLTKStructure; (ts i).realize fun b => u b x) := by
  let _ := D.toLTKStructure
  have key : ∀ m ≤ k, ∃ (K' : ℕ) (Y : Set (Fin K' → M)) (φ : (Fin K → M) → (Fin K' → M)),
      D.Reach S X Y φ ∧ ∀ i : Fin k, i.val < m → ∃ g, D.LocL S Y g ∧
        ∀ x ∈ X, g (φ x) = (ts i).realize fun b => u b x := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨K, X, id, Reach.refl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ m ihm =>
      intro hm
      obtain ⟨K₁, Y, φ, hR, hgs⟩ := ihm (Nat.le_of_succ_le hm)
      have hY := hR.tkDef hX
      have hYpb := hR.isRVPullback hXpb
      choose u' hu' hu'v using fun b => hR.locL hX hXpb (hu b)
      obtain ⟨K₂, Z, ψ, hR', g, hg, hgv⟩ := H.term (ts ⟨m, hm⟩) hY hYpb u' hu'
      refine ⟨K₂, Z, ψ ∘ φ, hR.trans hR', fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · obtain ⟨g₁, hg₁, hv₁⟩ := hgs i hi
        obtain ⟨g₂, hg₂, hv₂⟩ := hR'.locL hY hYpb hg₁
        refine ⟨g₂, hg₂, fun x hx => ?_⟩
        simp only [Function.comp]
        rw [hv₂ _ (hR.mem hx), hv₁ x hx]
      · have hi' : i = ⟨m, hm⟩ := Fin.ext hi
        subst hi'
        refine ⟨g, hg, fun x hx => ?_⟩
        simp only [Function.comp]
        rw [hgv _ (hR.mem hx)]
        congr 1
        funext b
        exact hu'v b x hx
  obtain ⟨K', Y, φ, hR, hgs⟩ := key k le_rfl
  exact ⟨K', Y, φ, hR, fun i => hgs i i.2⟩

/-! ### Quantifier-free formulas -/

/-- **Quantifier-free formulas.** For a quantifier-free `L_TK`-formula whose variables are read as
locally `L_TRV`-definable functions on an `S`-definable `RV`-pullback, there are successive special
bijections after which the indicator of the formula is locally `L_TRV`-definable. -/
theorem Hyp34.qf (H : D.Hyp34 S) {β : Type*} {n : ℕ} {ψ : (LTK L).BoundedFormula β n}
    (hψ : ψ.IsQF) :
    ∀ {K : ℕ} {X : Set (Fin K → M)}, D.TKDef S X → D.IsRVPullback X →
      ∀ (u : β → (Fin K → M) → M) (w : Fin n → (Fin K → M) → M), (∀ b, D.LocL S X (u b)) →
      (∀ j, D.LocL S X (w j)) →
      ∃ (K' : ℕ) (Y : Set (Fin K' → M)) (φ : (Fin K → M) → (Fin K' → M)), D.Reach S X Y φ ∧
        ∃ g, D.LocL S Y g ∧ ∀ x ∈ X, g (φ x) =
          if (letI := D.toLTKStructure; ψ.Realize (fun b => u b x) (fun j => w j x)) then 1
          else 0 := by
  have h1S : (1 : M) ∈ S := LClosed.one_mem D.interprets_terms H.closed.closed
  have h0S : (0 : M) ∈ S := LClosed.zero_mem D.interprets_terms H.closed.closed
  let _ := D.toLTKStructure
  -- the variables of the terms of `ψ`
  have hv : ∀ {K : ℕ} {X : Set (Fin K → M)} (u : β → (Fin K → M) → M)
      (w : Fin n → (Fin K → M) → M), (∀ b, D.LocL S X (u b)) → (∀ j, D.LocL S X (w j)) →
      ∀ c, D.LocL S X (Sum.elim u w c) := by
    intro K X u w hu hw c
    rcases c with b | j
    · exact hu b
    · exact hw j
  have hvx : ∀ {K : ℕ} (u : β → (Fin K → M) → M) (w : Fin n → (Fin K → M) → M)
      (x : Fin K → M), (fun c => Sum.elim u w c x) = Sum.elim (fun b => u b x) (fun j => w j x) := by
    intro K u w x
    funext c
    rcases c with b | j <;> rfl
  induction hψ with
  | falsum =>
    intro K X hX hXpb u w hu hw
    exact ⟨K, X, id, Reach.refl, fun _ => 0, locL_const h0S,
      fun x _ => (if_neg (fun h => h)).symm⟩
  | of_isAtomic h =>
    intro K X hX hXpb u w hu hw
    cases h with
    | equal t₁ t₂ =>
      obtain ⟨K', Y, φ, hR, hgs⟩ := H.terms ![t₁, t₂] hX hXpb _ (hv u w hu hw)
      choose g hg hgv using hgs
      refine ⟨K', Y, φ, hR, _, LocL.ite_pred hg
        (Q := {v : Fin 2 → M | v 0 = v 1}) (by
          let _ := convexStructure D.valuationSubring L
          exact definable_eq_var _ _) h1S h0S, fun x hx => ?_⟩
      have e0 := hgv 0 x hx
      have e1 := hgv 1 x hx
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hvx] at e0 e1
      simp only [Set.mem_ofPred_eq, e0, e1, BoundedFormula.realize_bdEqual]
    | rel R ts =>
      rcases R with R | r
      · obtain ⟨K', Y, φ, hR, hgs⟩ := H.terms ts hX hXpb _ (hv u w hu hw)
        choose g hg hgv using hgs
        refine ⟨K', Y, φ, hR, _, LocL.ite_pred hg (cDefOn_relMapL R) h1S h0S, fun x hx => ?_⟩
        have e : (fun i => g i (φ x)) =
            fun i => (ts i).realize (Sum.elim (fun b => u b x) (fun j => w j x)) := by
          funext i
          rw [hgv i x hx, hvx]
        simp only [Set.mem_ofPred_eq, e]
        rfl
      · cases r
        obtain ⟨K', Y, φ, hR, hgs⟩ :=
          H.terms ![ts 0, Term.func (tkSym (L := L) TKFunctions.ac) ![ts 0] ] hX hXpb _
            (hv u w hu hw)
        choose g hg hgv using hgs
        refine ⟨K', Y, φ, hR, _, LocL.ite_pred hg
          (Q := {v : Fin 2 → M | v 0 = v 1}) (by
            let _ := convexStructure D.valuationSubring L
            exact definable_eq_var _ _) h1S h0S, fun x hx => ?_⟩
        have e0 := hgv 0 x hx
        have e1 := hgv 1 x hx
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hvx] at e0 e1
        simp only [Set.mem_ofPred_eq, e0, e1]
        have hK : (letI := D.toLTKStructure; (Relations.boundedFormula
            (Sum.inr TKRelations.K : (LTK L).Relations 1) ts).Realize (fun b => u b x)
              (fun j => w j x)) ↔
            (ts 0).realize (Sum.elim (fun b => u b x) (fun j => w j x)) ∈ D.K := Iff.rfl
        exact if_congr (hK.trans (mem_K_iff_eq_ac _)).symm rfl rfl
  | @imp χ₁ χ₂ h₁ h₂ ih₁ ih₂ =>
    intro K X hX hXpb u w hu hw
    obtain ⟨K₁, Y₁, φ₁, hR₁, g₁, hg₁, hv₁⟩ := ih₁ hX hXpb u w hu hw
    have hY₁ := hR₁.tkDef hX
    have hY₁pb := hR₁.isRVPullback hXpb
    choose u' hu' hu'v using fun b => hR₁.locL hX hXpb (hu b)
    choose w' hw' hw'v using fun j => hR₁.locL hX hXpb (hw j)
    obtain ⟨K₂, Y₂, φ₂, hR₂, g₂, hg₂, hv₂⟩ := ih₂ hY₁ hY₁pb u' w' hu' hw'
    obtain ⟨g₁', hg₁', hv₁'⟩ := hR₂.locL hY₁ hY₁pb hg₁
    refine ⟨K₂, Y₂, φ₂ ∘ φ₁, hR₁.trans hR₂, _, LocL.ite_pred (gs := ![g₁', g₂])
      (fun i => by fin_cases i <;> assumption)
      (Q := {v : Fin 2 → M | v 0 = 1 → v 1 = 1}) (by
        let _ := convexStructure D.valuationSubring L
        exact definable_imp (definable_eq_const _ h1S) (definable_eq_const _ h1S)) h1S h0S,
      fun x hx => ?_⟩
    have e1 : g₁' (φ₂ (φ₁ x)) = if χ₁.Realize (fun b => u b x) (fun j => w j x) then 1 else 0 := by
      rw [hv₁' _ (hR₁.mem hx), hv₁ x hx]
    have hu'x : (fun b => u' b (φ₁ x)) = fun b => u b x := funext fun b => hu'v b x hx
    have hw'x : (fun j => w' j (φ₁ x)) = fun j => w j x := funext fun j => hw'v j x hx
    have e2 : g₂ (φ₂ (φ₁ x)) = if χ₂.Realize (fun b => u b x) (fun j => w j x) then 1 else 0 := by
      rw [hv₂ _ (hR₁.mem hx), hu'x, hw'x]
    simp only [Function.comp, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, e1,
      e2, BoundedFormula.realize_imp]
    by_cases a : χ₁.Realize (fun b => u b x) (fun j => w j x) <;>
      by_cases b : χ₂.Realize (fun b => u b x) (fun j => w j x) <;>
      simp [a, b]

/-! ### Separation -/

/-- **The construction in the proof of Corollary 3.5.** For an `S`-definable `RV`-pullback `B` and
an `S`-definable set `X`, there are successive special bijections on `B` after which membership in
`X` depends only on the polydisc of the image. -/
theorem Hyp34.sep (H : D.Hyp34 S) {K : ℕ} {B : Set (Fin K → M)} (hB : D.TKDef S B)
    (hBpb : D.IsRVPullback B) {X : Set (Fin K → M)} (hX : D.TKDef S X) :
    ∃ (K' : ℕ) (Y : Set (Fin K' → M)) (φ : (Fin K → M) → (Fin K' → M)), D.Reach S B Y φ ∧
      ∀ z ∈ B, ∀ z' ∈ B, D.lgv (φ z) = D.lgv (φ z') → (z ∈ X ↔ z' ∈ X) := by
  obtain ⟨Tc, hTc⟩ := H.tconvex
  obtain ⟨k, p, hp, φ₀, hφ₀⟩ := tkDef_exists_params hX
  let _ := D.toLTKStructure
  have hM : M ⊨ TKVF hT Texp := D.models_TKVF
  have hNE : Nonempty M := ⟨0⟩
  have hqe := eliminatesQuantifiers_TKVF hT hexp hTc H.res H.val
  unfold EliminatesQuantifiers at hqe
  obtain ⟨ψ, hψqf, hψ⟩ := hqe (k + K) (φ₀.relabel finSumFinEquiv)
  have hmemX : ∀ x, x ∈ X ↔ ψ.Realize (Fin.append p x) := by
    intro x
    rw [← realizes_iff_of_entails hψ, Formula.realize_relabel, hφ₀]
    have e : (Fin.append p x ∘ finSumFinEquiv) = Sum.elim p x := by
      funext c
      rcases c with i | j <;> simp
    rw [e]
    rfl
  -- the variables: the parameters and the coordinates
  let u : Fin (k + K) → (Fin K → M) → M := fun q x => Fin.append p x q
  have hu : ∀ q, D.LocL S B (u q) := by
    intro q
    induction q using Fin.addCases with
    | left i =>
      exact (locL_const (hp i)).congr (fun x _ => by simp [u])
        ((tkFun1_const (hp i)).congr fun x => by simp [u])
    | right j =>
      exact (locL_var j).congr (fun x _ => by simp [u]) ((tkFun1_var j).congr fun x => by simp [u])
  obtain ⟨K₁, Y, φ, hR, g, hg, hgv⟩ :=
    H.qf hψqf hB hBpb u (fun j => j.elim0) hu (fun j => j.elim0)
  obtain ⟨K₂, Z, ψ', hR', hc⟩ := H.contract (hR.tkDef hB) (hR.isRVPullback hBpb) hg
  refine ⟨K₂, Z, ψ' ∘ φ, hR.trans hR', fun z hz z' hz' hl => ?_⟩
  have hc' := hc _ (hR.mem hz) _ (hR.mem hz') hl
  have hval : ∀ x, (BoundedFormula.Realize ψ (fun q => u q x)
      (fun j : Fin 0 => (Fin.elim0 j : (Fin K → M) → M) x) ↔ x ∈ X) := by
    intro x
    rw [hmemX]
    have e : (fun j : Fin 0 => (Fin.elim0 j : (Fin K → M) → M) x) = default :=
      funext fun j => j.elim0
    rw [e]
    rfl
  rw [hgv z hz, hgv z' hz'] at hc'
  rw [← hval z, ← hval z']
  by_cases a : BoundedFormula.Realize ψ (fun q => u q z)
      (fun j : Fin 0 => (Fin.elim0 j : (Fin K → M) → M) z) <;>
    by_cases b : BoundedFormula.Realize ψ (fun q => u q z')
      (fun j : Fin 0 => (Fin.elim0 j : (Fin K → M) → M) z')
  · exact iff_of_true a b
  · rw [if_pos a, if_neg b, lg_one, D.lg_zero] at hc'
    exact absurd hc' one_ne_zero
  · rw [if_neg a, if_pos b, lg_one, D.lg_zero] at hc'
    exact absurd hc' zero_ne_one
  · exact iff_of_false a b

/-! ### Corollary 3.5 -/

/-- **Corollary 3.5, ambient form.** Let `B ⊆ VF^n` be an `S`-definable `RV`-pullback (for
instance `VF^n`, `cor_3_5_univ`) and `X` an `S`-definable set. There is a special bijection `T` on
`B`, in append form and valid over `S`, such that membership in `X` depends only on the polydisc of
`T(B)`. In particular `T(B ∩ X)` and `T(B ∖ X)` are `RV`-pullbacks.

Assumes the cited [Yin I, Corollary 5.6] (`YinCor56`) and the cited hypotheses of Section 2
(`TConvexQE`, `ResidualStep`, `ValuationalStep`); the base `S` is closed under `L_TK` with `Γ(S)`
nontrivial, and the model is `κ`-saturated with `#S < κ`. -/
theorem cor_3_5_ambient (hYin : D.YinCor56) {Tconvex : (convexLanguage L).Theory}
    (hTc : TConvexQE hT Tconvex) (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    (hS : TKClosed D S) (hSΓ : ∃ s ∈ S, s ≠ 0 ∧ |D.vv s| ≠ 1) {κ : Cardinal.{u}}
    (hsat : letI := D.toLTKStructure; SaturatedExtension.IsSat (L := LTK L) M κ)
    (hSκ : Cardinal.mk S < κ) {n : ℕ} {B : Set (Fin n → M)} (hB : D.TKDef S B)
    (hBpb : D.IsRVPullback B) {X : Set (Fin n → M)} (hX : D.TKDef S X) :
    ∃ (ℓ : ℕ) (Tc : List (SComp M (n + ℓ))), AppendForm Tc ∧ D.Valid S (padTo ℓ B) Tc ∧
      (∀ z ∈ B, ∀ z' ∈ B, D.lgv (D.chainFun Tc (padPt ℓ z)) = D.lgv (D.chainFun Tc (padPt ℓ z')) →
        (z ∈ X ↔ z' ∈ X)) ∧
      D.IsRVPullback (D.chainFun Tc '' padTo ℓ (B ∩ X)) ∧
      D.IsRVPullback (D.chainFun Tc '' padTo ℓ (B \ X)) := by
  have H : D.Hyp34 S := ⟨hYin, ⟨Tconvex, hTc⟩, hres, hval, hS, hSΓ, ⟨κ, hsat, hSκ⟩⟩
  obtain ⟨K', Y, φ, hR, hsep⟩ := H.sep hB hBpb hX
  obtain ⟨ℓ, Tc, σ, hAF, hTc', hTcv⟩ := hR.flatten
  have hsep' : ∀ z ∈ B, ∀ z' ∈ B, D.lgv (D.chainFun Tc (padPt ℓ z)) =
      D.lgv (D.chainFun Tc (padPt ℓ z')) → (z ∈ X ↔ z' ∈ X) := by
    intro z hz z' hz' hl
    rw [hTcv z hz, hTcv z' hz'] at hl
    refine hsep z hz z' hz' ?_
    funext q
    have := congrFun hl (σ.symm q)
    simpa [lgv] using this
  have hpb := hTc'.geoValid.isRVPullback_image (isRVPullback_padTo hBpb ℓ)
  refine ⟨ℓ, Tc, hAF, hTc', hsep', ?_, ?_⟩
  · refine isRVPullback_of_saturated hpb (Set.image_mono (Set.image_mono Set.inter_subset_left))
      ?_
    rintro _ ⟨_, ⟨z, ⟨hzB, hzX⟩, rfl⟩, rfl⟩ _ ⟨_, ⟨z', hz'B, rfl⟩, rfl⟩ hl
    exact ⟨_, ⟨z', ⟨hz'B, (hsep' z hzB z' hz'B hl.symm).mp hzX⟩, rfl⟩, rfl⟩
  · refine isRVPullback_of_saturated hpb (Set.image_mono (Set.image_mono Set.sdiff_subset)) ?_
    rintro _ ⟨_, ⟨z, ⟨hzB, hzX⟩, rfl⟩, rfl⟩ _ ⟨_, ⟨z', hz'B, rfl⟩, rfl⟩ hl
    exact ⟨_, ⟨z', ⟨hz'B, fun h => hzX ((hsep' z hzB z' hz'B hl.symm).mpr h)⟩, rfl⟩, rfl⟩

/-- **Corollary 3.5**, with `B = VF^n` as in the manuscript: for any `S`-definable `A ⊆ VF^n`
there is a special bijection `T` on `VF^n` such that `T(A)` is an `RV`-pullback and every
polydisc of `T(VF^n)` is contained in `T(A)` or disjoint from it. -/
theorem cor_3_5_univ (hYin : D.YinCor56) {Tconvex : (convexLanguage L).Theory}
    (hTc : TConvexQE hT Tconvex) (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    (hS : TKClosed D S) (hSΓ : ∃ s ∈ S, s ≠ 0 ∧ |D.vv s| ≠ 1) {κ : Cardinal.{u}}
    (hsat : letI := D.toLTKStructure; SaturatedExtension.IsSat (L := LTK L) M κ)
    (hSκ : Cardinal.mk S < κ) {n : ℕ} {A : Set (Fin n → M)} (hA : D.TKDef S A) :
    ∃ (ℓ : ℕ) (Tc : List (SComp M (n + ℓ))), AppendForm Tc ∧ D.Valid S (padTo ℓ Set.univ) Tc ∧
      (∀ z z', D.lgv (D.chainFun Tc (padPt ℓ z)) = D.lgv (D.chainFun Tc (padPt ℓ z')) →
        (z ∈ A ↔ z' ∈ A)) ∧
      D.IsRVPullback (D.chainFun Tc '' padTo ℓ A) := by
  obtain ⟨ℓ, Tc, hAF, hTc', hsep, hpb, -⟩ := cor_3_5_ambient hYin hTc hres hval hS hSΓ hsat hSκ
    tkDef_univ isRVPullback_univ hA
  refine ⟨ℓ, Tc, hAF, hTc', fun z z' => hsep z trivial z' trivial, ?_⟩
  simpa using hpb

end TKVFModel

end PseudoExp.Section2
