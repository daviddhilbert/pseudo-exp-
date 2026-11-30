module

public import PseudoExpSection1.Cited
import all Section2.ConvexLanguage
import all Section2.PowerBounded
import all PseudoExpSection2.TCVFGamma

/-!
# M1, M2: the intended `T` is hypogenous and `T_exp` is epigenous

* `hypogenous_TanD : Hypogenous TanD ℚ` (Section 2's `Hypogenous`, field of exponents `ℚ`), and
  `powersMatchOrder_TanD`: the order of `ℚ` agrees with the powers.
* `epigenous_TexpD : Epigenous TanD TexpD termsD` (stated with `(hypogenous_TanD h).terms`,
  which is `termsD`).

The fields `universal`, `orderedField`, `powers` (of `Hypogenous`) and `extends_T`, `universal`,
`laws` (of `Epigenous`) are proved without citation. `complete`, `qe`, `ominimal`,
`polynomiallyBounded` come from the cited `DMMFacts`; `exponents_full` is moved from `ℝ` to every
model through completeness (`exponents_full_TanD`).
-/

@[expose] public section

noncomputable section

set_option linter.style.haveILetI false

namespace PseudoExp.Section1

open FirstOrder FirstOrder.Language GeneralizedEuler.Section2 PseudoExp.Section2

instance model_TanD_real : ℝ ⊨ TanD := model_univTheory LanD ℝ

instance model_TexpD_real : ℝ ⊨ TexpD := model_univTheory (Lexp LanD) ℝ

instance : TanD.IsUniversal := inferInstanceAs (univTheory LanD ℝ).IsUniversal

instance : TexpD.IsUniversal := inferInstanceAs (univTheory (Lexp LanD) ℝ).IsUniversal

/-! ### Completeness and its consequences -/

section Complete

variable {L : Language.{0, 0}} [L.Structure ℝ] {T : L.Theory}

/-- If `T ⊆ Th(ℝ)` entails every sentence true in `ℝ`, its models are models of `Th(ℝ)`. -/
theorem models_completeTheory (h : ∀ φ ∈ L.completeTheory ℝ, T ⊨ᵇ φ) (M : Type*) [L.Structure M]
    [M ⊨ T] [Nonempty M] : M ⊨ L.completeTheory ℝ :=
  ⟨fun φ hφ => (h φ hφ).realize_sentence M⟩

/-- If `T ⊆ Th(ℝ)` entails every sentence true in `ℝ`, `T` is complete. -/
theorem isComplete_of_entails [ℝ ⊨ T] (h : ∀ φ ∈ L.completeTheory ℝ, T ⊨ᵇ φ) : T.IsComplete := by
  refine ⟨Theory.Model.isSatisfiable ℝ, fun φ => ?_⟩
  by_cases hφ : ℝ ⊨ φ
  · exact Or.inl (h φ hφ)
  · exact Or.inr (h φ.not (by simpa [Language.completeTheory, Sentence.Realize] using hφ))

/-- Quantifier elimination for `Th(ℝ)` passes to an axiomatization `T` of it. -/
theorem eliminatesQuantifiers_of_entails (h : ∀ φ ∈ L.completeTheory ℝ, T ⊨ᵇ φ)
    (hqe : EliminatesQuantifiers (L.completeTheory ℝ)) : EliminatesQuantifiers T := by
  unfold EliminatesQuantifiers at hqe ⊢
  intro n φ
  obtain ⟨ψ, hψ, hiff⟩ := hqe n φ
  refine ⟨ψ, hψ, fun M v xs => ?_⟩
  haveI : Nonempty M := M.nonempty'
  haveI : M ⊨ L.completeTheory ℝ := models_completeTheory h M
  exact hiff (Theory.ModelType.of _ M) v xs

end Complete

theorem nonempty_of_lanD (M : Type*) [LanD.Structure M] : Nonempty M :=
  ⟨Structure.funMap (L := LanD) AnFunc.zero (Fin.elim0 : Fin 0 → M)⟩

theorem nonempty_of_lexp (M : Type*) [(Lexp LanD).Structure M] : Nonempty M :=
  ⟨Structure.funMap sZero (Fin.elim0 : Fin 0 → M)⟩

/-! ### Universal closures and transfer through completeness -/

/-- The universal closure of a formula in `n` free variables. -/
def closeF {n : ℕ} (ψ : LanD.Formula (Fin n)) : LanD.Sentence :=
  Formula.iAlls (Fin n) (ψ.relabel Sum.inr)

theorem realize_closeF {M : Type*} [LanD.Structure M] {n : ℕ} (ψ : LanD.Formula (Fin n)) :
    M ⊨ closeF ψ ↔ ∀ xs : Fin n → M, ψ.Realize xs := by
  simp only [closeF, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel]
  rfl

/-- Through completeness of `T`, a sentence holds in a model of `T` exactly when it holds in `ℝ`. -/
theorem realize_iff_real (hc : TanD.IsComplete) (σ : LanD.Sentence) (M : Type*)
    [LanD.Structure M] [M ⊨ TanD] : M ⊨ σ ↔ ℝ ⊨ σ := by
  haveI := nonempty_of_lanD M
  exact (hc.realize_sentence_iff σ M).trans (hc.realize_sentence_iff σ ℝ).symm

/-! ### The field of exponents in every model -/

section Exponents

/-- The formula `x ≤ 0`, for a free variable `x`. -/
abbrev fleZero {k : ℕ} (i : Fin k) : LanD.Formula (Fin k) :=
  Relations.boundedFormula₂ (L := LanD) AnRel.le (Term.var (Sum.inl i)) tZero

theorem realize_fleZero {N : Type*} [Field N] [LinearOrder N] [LanD.Structure N]
    (hF : InterpretsOrderedFieldTerms (A := N) termsD) {k : ℕ} (i : Fin k) (w : Fin k → N) :
    (fleZero i).Realize w ↔ w i ≤ 0 := by
  simp only [Formula.Realize, BoundedFormula.realize_rel₂, realize_tZero, Term.realize_var,
    Sum.elim_inl]
  rw [funMap_zero_eq hF, funMap_le_iff hF]

theorem realize_fleZero_real {k : ℕ} (i : Fin k) (w : Fin k → ℝ) :
    (fleZero i).Realize w ↔ w i ≤ 0 :=
  realize_fleZero interprets_termsD_real i w

theorem realize_subst₂ {N : Type*} [LanD.Structure N] {β : Type*} (φ : LanD.Formula (Fin 2))
    (t₀ t₁ : LanD.Term β) (w : β → N) :
    Formula.Realize (φ.subst ![t₀, t₁]) w ↔ φ.Realize ![t₀.realize w, t₁.realize w] := by
  simp only [Formula.Realize, BoundedFormula.realize_subst]
  have : (fun a => (![t₀, t₁] a).realize w) = ![t₀.realize w, t₁.realize w] := by
    ext i; fin_cases i <;> rfl
  rw [this]

/-- `φ(x, y)` implies `x > 0` and `y > 0`. -/
def powerSentence₁ (φ : LanD.Formula (Fin 2)) : LanD.Sentence :=
  closeF (φ.imp ((fleZero (0 : Fin 2)).not ⊓ (fleZero (1 : Fin 2)).not))

/-- Every `x > 0` has some `y` with `φ(x, y)`. -/
def powerSentence₂ (φ : LanD.Formula (Fin 2)) : LanD.Sentence :=
  closeF (fleZero (0 : Fin 1) ⊔
    Formula.iExs (Fin 1) (φ.subst ![Term.var (Sum.inl 0), Term.var (Sum.inr 0)]))

/-- `φ(x, y)` and `φ(x, y')` imply `y = y'`. -/
def powerSentence₃ (φ : LanD.Formula (Fin 2)) : LanD.Sentence :=
  closeF ((φ.subst ![Term.var (0 : Fin 3), Term.var 1]).imp
    ((φ.subst ![Term.var (0 : Fin 3), Term.var 2]).imp
      (Term.equal (Term.var (1 : Fin 3)) (Term.var 2))))

/-- `φ(x, y)` and `φ(x', y')` imply `φ(x x', y y')`. -/
def powerSentence₄ (φ : LanD.Formula (Fin 2)) : LanD.Sentence :=
  closeF ((φ.subst ![Term.var (0 : Fin 4), Term.var 2]).imp
    ((φ.subst ![Term.var (1 : Fin 4), Term.var 3]).imp
      (φ.subst ![tMul (Term.var (0 : Fin 4)) (Term.var 1), tMul (Term.var (2 : Fin 4)) (Term.var 3)])))

section PowerSentences

variable {N : Type} [Field N] [LinearOrder N] [IsStrictOrderedRing N] [LanD.Structure N]
  (hF : InterpretsOrderedFieldTerms (A := N) termsD) (φ : LanD.Formula (Fin 2))
include hF

/-- In a model where `φ` defines the graph of a multiplicative map `g` of the positive elements,
the four sentences hold. -/
theorem realize_powerSentences (g : PositiveField N →* PositiveField N)
    (hφ : ∀ w : Fin 2 → N, φ.Realize w ↔ (w 0, w 1) ∈ powerGraph g) :
    N ⊨ powerSentence₁ φ ∧ N ⊨ powerSentence₂ φ ∧ N ⊨ powerSentence₃ φ ∧
      N ⊨ powerSentence₄ φ := by
  have hmem : ∀ a b : N, φ.Realize ![a, b] ↔ ∃ h : 0 < a, b = (g ⟨a, h⟩ : N) := by
    intro a b; rw [hφ]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rfl
  have hw2 : ∀ w : Fin 2 → N, ![w 0, w 1] = w := fun w => by ext j; fin_cases j <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [powerSentence₁, realize_closeF]
    intro w
    rw [Formula.realize_imp]
    intro hw
    rw [← hw2 w] at hw
    obtain ⟨h0, h1⟩ := (hmem _ _).mp hw
    rw [Formula.realize_inf, Formula.realize_not, Formula.realize_not, realize_fleZero hF,
      realize_fleZero hF, not_le, not_le]
    exact ⟨h0, h1 ▸ (g ⟨w 0, h0⟩).2⟩
  · rw [powerSentence₂, realize_closeF]
    intro w
    rw [Formula.realize_sup, realize_fleZero hF]
    by_cases h0 : w 0 ≤ 0
    · exact Or.inl h0
    · refine Or.inr ?_
      rw [Formula.realize_iExs]
      refine ⟨![(g ⟨w 0, not_le.mp h0⟩ : N)], ?_⟩
      rw [realize_subst₂, hmem]
      exact ⟨not_le.mp h0, rfl⟩
  · rw [powerSentence₃, realize_closeF]
    intro w
    rw [Formula.realize_imp, Formula.realize_imp, realize_subst₂, realize_subst₂,
      Formula.realize_equal]
    intro hA hB
    obtain ⟨_, hy⟩ := (hmem _ _).mp hA
    obtain ⟨_, hy'⟩ := (hmem _ _).mp hB
    simp only [Term.realize_var] at hy hy' ⊢
    exact hy.trans hy'.symm
  · rw [powerSentence₄, realize_closeF]
    intro w
    rw [Formula.realize_imp, Formula.realize_imp, realize_subst₂, realize_subst₂, realize_subst₂]
    intro hA hB
    obtain ⟨h0, hy0⟩ := (hmem _ _).mp hA
    obtain ⟨h1, hy1⟩ := (hmem _ _).mp hB
    refine (hmem _ _).mpr ?_
    simp only [Term.realize_var, realize_tMul, funMap_mul_eq hF] at h0 hy0 h1 hy1 ⊢
    refine ⟨mul_pos h0 h1, ?_⟩
    rw [hy0, hy1]
    exact (congrArg Subtype.val (map_mul g ⟨w 0, h0⟩ ⟨w 1, h1⟩)).symm

end PowerSentences

/-- The rational power `x ^ (q : ℝ)` of a positive real is its `q`-th power. -/
theorem isRatPow_rpow (q : ℚ) {x : ℝ} (hx : 0 < x) : IsRatPow q x (x ^ (q : ℝ)) := by
  refine ⟨Real.rpow_pos_of_pos hx _, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_intCast]
  congr 1
  exact_mod_cast Rat.mul_den_eq_num q

/-- **The field of exponents of every model of `T` is `ℚ`**: a multiplicative map of the positive
elements definable without parameters is a rational power, named by `graphQ`. From the cited
`RationalExponentsRan` at `ℝ`, through completeness. -/
theorem exponents_full_TanD {N : Type} [Field N] [LinearOrder N] [IsStrictOrderedRing N]
    [LanD.Structure N] [N ⊨ TanD] (hF : InterpretsOrderedFieldTerms (A := N) termsD)
    (hc : TanD.IsComplete) (hrat : RationalExponentsRan)
    (g : PositiveField N →* PositiveField N) (hdef : (∅ : Set N).Definable₂ LanD (powerGraph g)) :
    ∃ e : ℚ, ∀ x : PositiveField N, (graphQ e).Realize ![(x : N), (g x : N)] := by
  obtain ⟨φ, hφset⟩ := Set.empty_definable_iff.mp hdef
  have hφ : ∀ w : Fin 2 → N, φ.Realize w ↔ (w 0, w 1) ∈ powerGraph g := by
    intro w
    have := congrArg (fun s => w ∈ s) hφset
    simpa using this.symm
  -- the four sentences hold in `ℝ`
  obtain ⟨s1, s2, s3, s4⟩ := realize_powerSentences hF φ g hφ
  have r1 := (realize_iff_real hc _ N).mp s1
  have r2 := (realize_iff_real hc _ N).mp s2
  have r3 := (realize_iff_real hc _ N).mp s3
  have r4 := (realize_iff_real hc _ N).mp s4
  rw [powerSentence₁, realize_closeF] at r1
  rw [powerSentence₂, realize_closeF] at r2
  rw [powerSentence₃, realize_closeF] at r3
  rw [powerSentence₄, realize_closeF] at r4
  set P : ℝ → ℝ → Prop := fun a b => φ.Realize ![a, b] with hP
  have h1 : ∀ a b, P a b → 0 < a ∧ 0 < b := by
    intro a b hab
    have := r1 ![a, b]
    rw [Formula.realize_imp, Formula.realize_inf, Formula.realize_not, Formula.realize_not,
      realize_fleZero_real, realize_fleZero_real] at this
    obtain ⟨ha, hb⟩ := this hab
    exact ⟨not_le.mp ha, not_le.mp hb⟩
  have h2 : ∀ a, 0 < a → ∃ b, P a b := by
    intro a ha
    have := r2 ![a]
    rw [Formula.realize_sup, realize_fleZero_real, Formula.realize_iExs] at this
    rcases this with h | ⟨b, hb⟩
    · exact absurd ha (not_lt.mpr h)
    · rw [realize_subst₂] at hb
      exact ⟨b 0, by simpa [hP] using hb⟩
  have h3 : ∀ a b b', P a b → P a b' → b = b' := by
    intro a b b' hb hb'
    have := r3 ![a, b, b']
    rw [Formula.realize_imp, Formula.realize_imp, realize_subst₂, realize_subst₂,
      Formula.realize_equal] at this
    simpa using this (by simpa [hP] using hb) (by simpa [hP] using hb')
  have h4 : ∀ a a' b b', P a b → P a' b' → P (a * a') (b * b') := by
    intro a a' b b' hb hb'
    have := r4 ![a, a', b, b']
    rw [Formula.realize_imp, Formula.realize_imp, realize_subst₂, realize_subst₂,
      realize_subst₂] at this
    simp only [Term.realize_var, realize_tMul, funMap_mul] at this
    simpa [hP] using this (by simpa [hP] using hb) (by simpa [hP] using hb')
  -- the map defined by `φ` in `ℝ`
  let gv : PositiveField ℝ → ℝ := fun x => Classical.choose (h2 x x.2)
  have hgv : ∀ x : PositiveField ℝ, P x (gv x) := fun x => Classical.choose_spec (h2 x x.2)
  have hgvpos : ∀ x : PositiveField ℝ, 0 < gv x := fun x => (h1 _ _ (hgv x)).2
  have hgv_mul : ∀ x y : PositiveField ℝ, gv (x * y) = gv x * gv y := fun x y =>
    h3 _ _ _ (hgv (x * y)) (h4 _ _ _ _ (hgv x) (hgv y))
  let gR : PositiveField ℝ →* PositiveField ℝ :=
    { toFun := fun x => ⟨gv x, hgvpos x⟩
      map_one' := by
        apply Subtype.ext
        have h := hgv_mul 1 1
        rw [mul_one] at h
        have hpos := hgvpos 1
        change gv 1 = 1
        have h' : gv 1 * (gv 1 - 1) = 0 := by rw [mul_sub, mul_one, ← h, sub_self]
        rcases mul_eq_zero.mp h' with h0 | h0
        · exact absurd h0 hpos.ne'
        · exact sub_eq_zero.mp h0
      map_mul' := fun x y => Subtype.ext (hgv_mul x y) }
  have hgraph : ∀ a b : ℝ, P a b ↔ ∃ h : 0 < a, b = (gR ⟨a, h⟩ : ℝ) := by
    intro a b
    constructor
    · intro hab
      obtain ⟨ha, -⟩ := h1 a b hab
      exact ⟨ha, h3 _ _ _ hab (hgv ⟨a, ha⟩)⟩
    · rintro ⟨ha, rfl⟩
      exact hgv ⟨a, ha⟩
  have hw2R : ∀ w : Fin 2 → ℝ, ![w 0, w 1] = w := fun w => by ext j; fin_cases j <;> rfl
  have hdefR : (∅ : Set ℝ).Definable₂ LanD (powerGraph gR) := by
    refine Set.empty_definable_iff.mpr ⟨φ, ?_⟩
    ext w
    change (∃ h : 0 < w 0, w 1 = (gR ⟨w 0, h⟩ : ℝ)) ↔ φ.Realize w
    rw [← hgraph, hP]
    simp only
    rw [hw2R]
  obtain ⟨q, hq⟩ := hrat gR hdefR
  refine ⟨q, fun x => ?_⟩
  -- the sentence `∀ x y, φ(x, y) → graphQ q (x, y)` holds in `ℝ`, hence in `N`
  have hτR : ℝ ⊨ closeF (φ.imp (graphQ q)) := by
    rw [realize_closeF]
    intro w
    rw [Formula.realize_imp]
    intro hw
    rw [← hw2R w] at hw ⊢
    obtain ⟨ha, hb⟩ := (hgraph _ _).mp hw
    rw [realize_graphQ interprets_termsD_real]
    refine Or.inl ⟨ha, ?_, ?_⟩
    · rw [hb]; exact (gR ⟨w 0, ha⟩).2
    · rw [graphQ_eq_iff q ha, hb, hq]
      exact (isRatPow_rpow q ha).2
  have hτN := ((realize_iff_real hc _ N).mpr hτR)
  rw [realize_closeF] at hτN
  have := hτN ![(x : N), (g x : N)]
  rw [Formula.realize_imp] at this
  exact this ((hφ _).mpr ⟨x.2, rfl⟩)

end Exponents

/-! ### M1: `Hypogenous` -/

/-- **M1. The intended `T` is hypogenous** in the sense of Section 2, with field of exponents `ℚ`,
from the cited `DMMFacts`. -/
def hypogenous_TanD (h : DMMFacts) : Hypogenous TanD ℚ where
  terms := termsD
  functional n r := by
    cases r
    exact ⟨rfl, rfl⟩
  orderedField M _ _ := hasOrderedFieldStructure_TanD M
  complete := isComplete_of_entails h.universal_Tan
  universal := inferInstance
  qe := eliminatesQuantifiers_of_entails h.universal_Tan h.qe_Tan
  ominimal A _ _ _ _ _ hF := by
    haveI := nonempty_of_lanD A
    haveI : A ⊨ LanD.completeTheory ℝ := models_completeTheory h.universal_Tan A
    exact h.ominimal_Tan A hF
  polynomiallyBounded M _ _ _ _ _ hF := by
    haveI := nonempty_of_lanD M
    haveI : M ⊨ LanD.completeTheory ℝ := models_completeTheory h.universal_Tan M
    exact h.polyBounded_Tan M hF
  graph := graphQ
  powers M _ _ _ _ _ hF := ⟨namedFieldPowers_TanD hF⟩
  exponents_full M _ _ _ _ _ hF g hg :=
    exponents_full_TanD hF (isComplete_of_entails h.universal_Tan) h.rationalExponents g hg

/-- For the intended `T`, the order of `ℚ` agrees with the powers (Section 2's
`PowersMatchOrder`). No cited result is used beyond those in `DMMFacts`. -/
theorem powersMatchOrder_TanD (h : DMMFacts) : PowersMatchOrder (hypogenous_TanD h) := by
  intro K _ _ _ _ hF hK g e
  haveI := hK
  have hp := isRatPow_of_namedFieldPowers hF g
  rw [powersMatch_of_isRatPow (fun q x => (g.pow q x : K)) hp e]
  constructor
  · intro h' x hx
    have := h' ⟨x, one_pos.trans hx⟩ hx
    show 1 < totalFieldPower (g.pow e) x
    rw [show x = ((⟨x, one_pos.trans hx⟩ : PositiveField K) : K) from rfl, totalFieldPower_positive]
    exact this
  · intro h' x hx
    have := h' x hx
    rwa [show pw g e x = totalFieldPower (g.pow e) x from rfl, totalFieldPower_positive] at this

/-! ### M2: `Epigenous` -/

/-- **M2. The intended `T_exp` is epigenous** in the sense of Section 2, from the cited
`DMMFacts`. -/
theorem epigenous_TexpD (h : DMMFacts) :
    Epigenous.{0, 0, 0} TanD TexpD (hypogenous_TanD h).terms where
  extends_T := onTheory_TanD_subset
  complete := isComplete_of_entails h.universal_Texp
  universal := inferInstance
  qe := eliminatesQuantifiers_of_entails h.universal_Texp h.qe_Texp
  ominimal A _ _ _ _ _ hF := by
    haveI := nonempty_of_lexp A
    haveI : A ⊨ (Lexp LanD).completeTheory ℝ := models_completeTheory h.universal_Texp A
    exact h.ominimal_Texp A hF
  laws M _ _ _ _ _ hF := expLogLaws_TexpD hF

end PseudoExp.Section1
