module

public import PseudoExpSection1.ModelField
public import PseudoExpSection1.RatPow
public import PseudoExpSection2.TCVFGamma

/-!
# The rational powers in the models of `T`

`graphQ q` is the quantifier-free `L_an^D`-formula of `x ↦ x ^ q` (on `x > 0`, and `0` for
`x ≤ 0`). In every model of `T` with an ordered field structure interpreting `termsD`:

* the symbols `+`, `-`, `0`, `1`, `·`, `⁻¹`, `≤` are the field operations and the order
  (`funMap_add_eq`, …);
* the root symbols give positive roots of positive elements (`exists_pos_root`);
* the rational powers form `NamedFieldPowers` for `graphQ` (`namedFieldPowers_TanD`);
* the order of `ℚ` agrees with the powers (`powersMatchOrder_TanD`, in `Hypogenous`).

No cited result is used.
-/

@[expose] public section

noncomputable section

namespace PseudoExp.Section1

open FirstOrder FirstOrder.Language GeneralizedEuler.Section2 ModelOps

/-! ### The formulas `graphQ q` -/

section Graph

/-- The free variable `x` of a formula in two variables. -/
abbrev gx : LanD.Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
/-- The free variable `y` of a formula in two variables. -/
abbrev gy : LanD.Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)

/-- The formula of `y = x ^ q`: either `x > 0`, `y > 0` and `y ^ den · x ^ a = x ^ b`, where
`num = b - a` with `a, b ≥ 0`; or `x ≤ 0` and `y = 0`. -/
def graphQ (q : ℚ) : LanD.Formula (Fin 2) :=
  ((∼(Relations.boundedFormula₂ (L := LanD) AnRel.le gx tZero)) ⊓
    ((∼(Relations.boundedFormula₂ (L := LanD) AnRel.le gy tZero)) ⊓
      ((tMul (tPow gy q.den) (tPow gx (-q.num).toNat)) =' (tPow gx q.num.toNat)))) ⊔
  ((Relations.boundedFormula₂ (L := LanD) AnRel.le gx tZero) ⊓ (gy =' tZero))

end Graph

/-! ### Models with a given ordered field structure -/

section Model

variable {N : Type*} [Field N] [LinearOrder N] [IsStrictOrderedRing N] [LanD.Structure N]
  [N ⊨ TanD] (hF : InterpretsOrderedFieldTerms (A := N) termsD)
include hF

omit [IsStrictOrderedRing N] [N ⊨ TanD] in
theorem funMap_zero_eq : Structure.funMap (L := LanD) AnFunc.zero (Fin.elim0 : Fin 0 → N) = 0 := by
  have h := hF.zero
  simpa [termsD] using h

omit [IsStrictOrderedRing N] [N ⊨ TanD] in
theorem funMap_one_eq : Structure.funMap (L := LanD) AnFunc.one (Fin.elim0 : Fin 0 → N) = 1 := by
  have h := hF.one
  simpa [termsD] using h

omit [IsStrictOrderedRing N] [N ⊨ TanD] in
theorem funMap_mul_eq (a b : N) : Structure.funMap (L := LanD) AnFunc.mul ![a, b] = a * b := by
  have h := hF.mul ![a, b]
  simpa [termsD] using h

omit [IsStrictOrderedRing N] [N ⊨ TanD] in
theorem funMap_inv_eq (a : N) : Structure.funMap (L := LanD) AnFunc.inv ![a] = a⁻¹ := by
  have h := hF.inv ![a]
  simpa [termsD] using h

omit [IsStrictOrderedRing N] [N ⊨ TanD] in
theorem funMap_le_iff (a b : N) : Structure.RelMap (L := LanD) AnRel.le ![a, b] ↔ a ≤ b := by
  have h := hF.le ![a, b]
  simpa [termsD] using h

omit [IsStrictOrderedRing N] in
theorem funMap_neg_eq (a : N) : Structure.funMap (L := LanD) AnFunc.neg ![a] = -a := by
  have h := hF.sub ![0, a]
  simp only [termsD, realize_tAdd, realize_tNeg, Term.realize_var, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  have h0 : Structure.funMap (L := LanD) AnFunc.add
      ![Structure.funMap (L := LanD) AnFunc.zero (Fin.elim0 : Fin 0 → N),
        Structure.funMap (L := LanD) AnFunc.neg ![a] ] =
      Structure.funMap (L := LanD) AnFunc.neg ![a] := tr_zero_add _
  rw [funMap_zero_eq hF] at h0
  rw [← h0, h, zero_sub]

omit [IsStrictOrderedRing N] in
theorem funMap_add_eq (a b : N) : Structure.funMap (L := LanD) AnFunc.add ![a, b] = a + b := by
  have h := hF.sub ![a, Structure.funMap (L := LanD) AnFunc.neg ![b] ]
  simp only [termsD, realize_tAdd, realize_tNeg, Term.realize_var, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  have hnn : Structure.funMap (L := LanD) AnFunc.neg
      ![Structure.funMap (L := LanD) AnFunc.neg ![b] ] = b := tr_neg_neg b
  rw [hnn, funMap_neg_eq hF, sub_neg_eq_add] at h
  exact h

omit [IsStrictOrderedRing N] [N ⊨ TanD] in
theorem realize_tPow_model {α : Type*} (v : α → N) (t : LanD.Term α) (n : ℕ) :
    (tPow t n).realize v = t.realize v ^ n := by
  induction n with
  | zero => simpa [tPow] using funMap_one_eq hF
  | succ n ih =>
    simp only [tPow, realize_tMul, ih]
    rw [funMap_mul_eq hF, pow_succ]

omit [IsStrictOrderedRing N] in
/-- The root symbols give positive roots of positive elements. -/
theorem root_spec (k : ℕ) (a : N) (ha : 0 < a) :
    0 < Structure.funMap (L := LanD) (AnFunc.root k) ![a] ∧
      Structure.funMap (L := LanD) (AnFunc.root k) ![a] ^ (k + 2) = a := by
  have h := transfer_TanD (N := N)
    (((∼(fle (xv 0) tZero)) ⟹ ((∼(fle (tRoot k (xv 0)) tZero)) ⊓
      ((tPow (tRoot k (xv 0)) (k + 2)) =' (xv 0 : LanD.Term (Empty ⊕ Fin 1))))) :
      LanD.BoundedFormula Empty 1)
    (((BoundedFormula.IsAtomic.rel _ _).isQF.not).imp
      (((BoundedFormula.IsAtomic.rel _ _).isQF.not).inf (BoundedFormula.IsAtomic.equal _ _).isQF)) (fun _ ys => by
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_inf,
        BoundedFormula.realize_rel₂, BoundedFormula.realize_bdEqual, realize_tPow_real]
      simp only [realize_tRoot, realize_tZero, Term.realize_var, Sum.elim_inr, relMap_le,
        funMap_root, funMap_zero, Matrix.cons_val_zero, Matrix.cons_val_one, not_le]
      intro h
      exact ⟨realRoot_pos h, realRoot_pow (by omega) h.le⟩) ![a]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_inf,
    BoundedFormula.realize_rel₂, BoundedFormula.realize_bdEqual, realize_tPow_model hF] at h
  simp only [realize_tRoot, realize_tZero, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero] at h
  rw [funMap_zero_eq hF, funMap_le_iff hF, funMap_le_iff hF] at h
  obtain ⟨h1, h2⟩ := h (not_le.mpr ha)
  exact ⟨not_le.mp h1, h2⟩

omit [IsStrictOrderedRing N] in
/-- Every positive element has positive `n`-th roots, `n ≥ 1`. -/
theorem exists_pos_root (n : ℕ) (a : N) (hn : 0 < n) (ha : 0 < a) :
    ∃ y, 0 < y ∧ y ^ n = a := by
  rcases n with _ | _ | k
  · omega
  · exact ⟨a, ha, pow_one a⟩
  · exact ⟨_, (root_spec hF k a ha).1, (root_spec hF k a ha).2⟩

omit [IsStrictOrderedRing N] [N ⊨ TanD] in
/-- The formula `graphQ q` defines `y = x ^ q` (and `y = 0` for `x ≤ 0`). -/
theorem realize_graphQ (q : ℚ) (x y : N) :
    (graphQ q).Realize ![x, y] ↔
      (0 < x ∧ 0 < y ∧ y ^ q.den * x ^ (-q.num).toNat = x ^ q.num.toNat) ∨ (x ≤ 0 ∧ y = 0) := by
  simp only [graphQ, Formula.Realize, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_rel₂, BoundedFormula.realize_bdEqual,
    realize_tPow_model hF, realize_tMul, realize_tZero, Term.realize_var, Sum.elim_inl,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [funMap_zero_eq hF, funMap_le_iff hF, funMap_le_iff hF, funMap_mul_eq hF]
  simp only [not_le]

omit hF [LanD.Structure N] [N ⊨ TanD] in
/-- For `x > 0`, the equation of `graphQ q` is `y ^ den = x ^ num`. -/
theorem graphQ_eq_iff (q : ℚ) {x : N} (hx : 0 < x) (y : N) :
    y ^ q.den * x ^ (-q.num).toNat = x ^ q.num.toNat ↔ y ^ q.den = x ^ q.num := by
  have hpos : (0 : N) < x ^ (-q.num).toNat := pow_pos hx _
  have hq : x ^ q.num = x ^ q.num.toNat / x ^ (-q.num).toNat := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hx.ne', Int.toNat_sub_toNat_neg]
  rw [hq, eq_div_iff hpos.ne']

/-- **The rational powers of a model of `T`**, named by `graphQ`. -/
def namedFieldPowers_TanD : NamedFieldPowers N graphQ where
  pow := ratPow (exists_pos_root hF)
  defines e v := by
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv, realize_graphQ hF]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hx : 0 < v 0
    · rw [show v 0 = ((⟨v 0, hx⟩ : PositiveField N) : N) from rfl, totalFieldPower_positive]
      have hspec := isRatPow_ratPowVal (exists_pos_root hF) e ⟨v 0, hx⟩
      constructor
      · rintro (⟨-, hy, heq⟩ | ⟨hle, -⟩)
        · rw [graphQ_eq_iff e hx] at heq
          exact ratPowVal_eq (exists_pos_root hF) ⟨hy, heq⟩
        · exact absurd hx (not_lt.mpr hle)
      · intro h
        refine Or.inl ⟨hx, ?_, ?_⟩
        · rw [← h]; exact hspec.1
        · rw [graphQ_eq_iff e hx, ← h]; exact hspec.2
    · rw [totalFieldPower_of_not_pos _ hx]
      constructor
      · rintro (⟨h, -⟩ | ⟨-, hy⟩)
        · exact absurd h hx
        · exact hy.symm
      · intro h
        exact Or.inr ⟨not_lt.mp hx, h.symm⟩
  zero x := ratPow_zero _ x
  one x := ratPow_one _ x
  add e d x := ratPow_add _ e d x
  mul e d x := ratPow_mul _ e d x

omit [N ⊨ TanD] in
/-- Any `NamedFieldPowers` for `graphQ` gives the `q`-th power. -/
theorem isRatPow_of_namedFieldPowers (g : NamedFieldPowers N graphQ) (q : ℚ) (x : PositiveField N) :
    IsRatPow q (x : N) (g.pow q x : N) := by
  have h := (g.defines q ![(x : N), (g.pow q x : N)]).mpr (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact totalFieldPower_positive _ x)
  rw [realize_graphQ hF] at h
  rcases h with ⟨-, hy, heq⟩ | ⟨hle, -⟩
  · exact ⟨hy, (graphQ_eq_iff q x.2 _).mp heq⟩
  · exact absurd x.2 (not_lt.mpr hle)

end Model

/-! ### The order of `ℚ` agrees with the powers -/

theorem powersMatch_of_isRatPow {N : Type*} [Field N] [LinearOrder N] [IsStrictOrderedRing N]
    (p : ℚ → PositiveField N → N) (hp : ∀ (q : ℚ) (x : PositiveField N), IsRatPow q (x : N) (p q x))
    (e : ℚ) :
    0 < e ↔ ∀ x : PositiveField N, 1 < (x : N) → 1 < p e x := by
  constructor
  · intro he x hx
    obtain ⟨hy, heq⟩ := hp e x
    have hnum : 0 < e.num := Rat.num_pos.mpr he
    have h1 : 1 < (x : N) ^ e.num := one_lt_zpow₀ hx hnum
    rw [← heq] at h1
    by_contra hle
    rw [not_lt] at hle
    exact absurd h1 (not_lt.mpr (pow_le_one₀ hy.le hle))
  · intro h
    by_contra he
    rw [not_lt] at he
    have h2 : (1 : N) < 2 := one_lt_two
    obtain ⟨hy, heq⟩ := hp e ⟨2, two_pos⟩
    have hgt := h ⟨2, two_pos⟩ h2
    have hnum : e.num ≤ 0 := Rat.num_nonpos.mpr he
    have hle : ((2 : N)) ^ e.num ≤ 1 := zpow_le_one_of_nonpos₀ h2.le hnum
    rw [← heq] at hle
    exact absurd (one_lt_pow₀ hgt e.den_ne_zero) (not_lt.mpr hle)

end PseudoExp.Section1
