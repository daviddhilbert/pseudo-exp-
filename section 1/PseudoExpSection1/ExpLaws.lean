module

public import PseudoExpSection1.ModelPowers
import all PseudoExpSection2.Setting

/-!
# The models of `T_exp`

`T_exp = TexpD` is the set of universal `L_an^D ∪ {exp, log}`-sentences true in `(ℝ_an^D, exp, log)`.

* `onTheory_TanD_subset`: `T ⊆ T_exp` along `L_an^D →ᴸ L_exp` (Section 2's `Epigenous.extends_T`).
  A language map sends universal sentences to universal sentences, and `(ℝ, exp, log)` is an
  expansion of `ℝ_an^D`.
* `expLogLaws_TexpD`: every model of `T_exp` whose `L_an^D`-reduct interprets `termsD` satisfies
  Section 2's `ExpLogLaws` (`exp` is an increasing homomorphism `(M, +) → (M⁺, ·)` onto `M⁺`, with
  inverse `log` on `M⁺`, and `log x = 0` for `x ≤ 0`). The laws are universal sentences true in
  `ℝ`; surjectivity of `exp` follows from `exp (log y) = y` for `y > 0`.

No cited result is used.
-/

@[expose] public section

noncomputable section

set_option linter.style.haveILetI false

namespace PseudoExp.Section1

open FirstOrder FirstOrder.Language GeneralizedEuler.Section2 PseudoExp.Section2

/-! ### Language maps preserve universal formulas -/

section LHom

variable {L L' : Language} (ϕ : L →ᴸ L') {α : Type*}

theorem isAtomic_onBoundedFormula {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsAtomic) :
    (ϕ.onBoundedFormula φ).IsAtomic := by
  cases h with
  | equal t₁ t₂ => exact BoundedFormula.IsAtomic.equal _ _
  | rel R ts => exact BoundedFormula.IsAtomic.rel _ _

theorem isQF_onBoundedFormula {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsQF) :
    (ϕ.onBoundedFormula φ).IsQF := by
  induction h with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic h => exact (isAtomic_onBoundedFormula ϕ h).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

theorem isUniversal_onBoundedFormula {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsUniversal) :
    (ϕ.onBoundedFormula φ).IsUniversal := by
  induction h with
  | of_isQF h => exact (isQF_onBoundedFormula ϕ h).isUniversal
  | all _ ih => exact ih.all

end LHom

/-- `T ⊆ T_exp`, along the inclusion `L_an^D →ᴸ L_exp`. -/
theorem onTheory_TanD_subset :
    (LHom.sumInl : LanD →ᴸ Lexp LanD).onTheory TanD ⊆ TexpD := by
  rintro _ ⟨φ, hφ, rfl⟩
  refine ⟨?_, isUniversal_onBoundedFormula _ hφ.2⟩
  exact (LHom.realize_onSentence ℝ _ φ).mpr hφ.1

/-! ### Terms of `L_exp` -/

/-- The symbol `+` of `L_exp`. -/
def sAdd : (Lexp LanD).Functions 2 := Sum.inl AnFunc.add
/-- The symbol `·` of `L_exp`. -/
def sMul : (Lexp LanD).Functions 2 := Sum.inl AnFunc.mul
/-- The symbol `0` of `L_exp`. -/
def sZero : (Lexp LanD).Functions 0 := Sum.inl AnFunc.zero
/-- The symbol `exp` of `L_exp`. -/
def sExp : (Lexp LanD).Functions 1 := Sum.inr ExpLogFunctions.exp
/-- The symbol `log` of `L_exp`. -/
def sLog : (Lexp LanD).Functions 1 := Sum.inr ExpLogFunctions.log
/-- The symbol `≤` of `L_exp`. -/
def sLe : (Lexp LanD).Relations 2 := Sum.inl AnRel.le

section Terms

variable {α : Type*}

/-- The term `t + s` of `L_exp`. -/
def eAdd (t s : (Lexp LanD).Term α) : (Lexp LanD).Term α := Functions.apply₂ sAdd t s
/-- The term `t · s` of `L_exp`. -/
def eMul (t s : (Lexp LanD).Term α) : (Lexp LanD).Term α := Functions.apply₂ sMul t s
/-- The term `0` of `L_exp`. -/
def eZero : (Lexp LanD).Term α := Term.func sZero Fin.elim0
/-- The term `exp t`. -/
def eExp (t : (Lexp LanD).Term α) : (Lexp LanD).Term α := Functions.apply₁ sExp t
/-- The term `log t`. -/
def eLog (t : (Lexp LanD).Term α) : (Lexp LanD).Term α := Functions.apply₁ sLog t
/-- The atomic formula `t ≤ s` of `L_exp`. -/
def eLe {n : ℕ} (t s : (Lexp LanD).Term (Empty ⊕ Fin n)) : (Lexp LanD).BoundedFormula Empty n :=
  Relations.boundedFormula₂ sLe t s
/-- The `i`-th bound variable of `L_exp`. -/
abbrev ev {n : ℕ} (i : Fin n) : (Lexp LanD).Term (Empty ⊕ Fin n) := Term.var (Sum.inr i)

theorem eLe_isQF {n : ℕ} (t s : (Lexp LanD).Term (Empty ⊕ Fin n)) : (eLe t s).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF

variable {M : Type*} [(Lexp LanD).Structure M] (v : α → M)

@[simp] theorem realize_eAdd (t s : (Lexp LanD).Term α) :
    (eAdd t s).realize v = Structure.funMap sAdd ![t.realize v, s.realize v] := by simp [eAdd]
@[simp] theorem realize_eMul (t s : (Lexp LanD).Term α) :
    (eMul t s).realize v = Structure.funMap sMul ![t.realize v, s.realize v] := by simp [eMul]
@[simp] theorem realize_eZero : (eZero : (Lexp LanD).Term α).realize v =
    Structure.funMap sZero (Fin.elim0 : Fin 0 → M) := by
  simp only [eZero, Term.realize_func]
  congr 1
  funext i
  exact i.elim0
@[simp] theorem realize_eExp (t : (Lexp LanD).Term α) :
    (eExp t).realize v = Structure.funMap sExp ![t.realize v] := by simp [eExp]
@[simp] theorem realize_eLog (t : (Lexp LanD).Term α) :
    (eLog t).realize v = Structure.funMap sLog ![t.realize v] := by simp [eLog]
@[simp] theorem realize_eLe {n : ℕ} (t s : (Lexp LanD).Term (Empty ⊕ Fin n)) (w : Empty → M)
    (xs : Fin n → M) :
    (eLe t s).Realize w xs ↔ Structure.RelMap sLe ![t.realize (Sum.elim w xs), s.realize (Sum.elim w xs)] := by
  simp [eLe]

end Terms

@[simp] theorem funMap_sAdd_real (x : Fin 2 → ℝ) : Structure.funMap sAdd x = x 0 + x 1 := rfl
@[simp] theorem funMap_sMul_real (x : Fin 2 → ℝ) : Structure.funMap sMul x = x 0 * x 1 := rfl
@[simp] theorem funMap_sZero_real (x : Fin 0 → ℝ) : Structure.funMap sZero x = 0 := rfl
@[simp] theorem funMap_sExp_real (x : Fin 1 → ℝ) : Structure.funMap sExp x = Real.exp (x 0) := rfl
@[simp] theorem funMap_sLog_real (x : Fin 1 → ℝ) : Structure.funMap sLog x = realLog (x 0) := rfl
@[simp] theorem relMap_sLe_real (x : Fin 2 → ℝ) : Structure.RelMap sLe x ↔ x 0 ≤ x 1 := Iff.rfl

theorem realLog_pos {x : ℝ} (hx : 0 < x) : realLog x = Real.log x := ite_eq_left hx
theorem realLog_of_nonpos {x : ℝ} (hx : x ≤ 0) : realLog x = 0 := ite_eq_right (not_lt.mpr hx)

/-! ### Transfer to the models of `T_exp` -/

section Model

variable {M : Type*} [(Lexp LanD).Structure M]

/-- Transfer from `ℝ` to a model of `T_exp` of a quantifier-free formula holding for all tuples. -/
theorem transfer_TexpD [h : M ⊨ TexpD] {n : ℕ} (φ : (Lexp LanD).BoundedFormula Empty n)
    (hφ : φ.IsQF) (hR : ∀ (v : Empty → ℝ) (xs : Fin n → ℝ), φ.Realize v xs) (xs : Fin n → M) :
    φ.Realize (Empty.elim : Empty → M) xs :=
  realize_of_univTheory (M := ℝ) (hN := h) φ hφ hR _ xs

/-- The `L_an^D`-reduct of a model of `T_exp` is a model of `T`. -/
theorem reduct_model_TanD [h : M ⊨ TexpD] :
    @Theory.Model LanD M ((LHom.sumInl : LanD →ᴸ Lexp LanD).reduct M) TanD := by
  letI : LanD.Structure M := (LHom.sumInl : LanD →ᴸ Lexp LanD).reduct M
  haveI : (LHom.sumInl : LanD →ᴸ Lexp LanD).IsExpansionOn M := LHom.isExpansionOn_reduct _ M
  exact (LHom.onTheory_model _ TanD).mp (h.mono onTheory_TanD_subset)

variable [Field M] [LinearOrder M] [IsStrictOrderedRing M] [M ⊨ TexpD]
  (hF : letI : LanD.Structure M := (LHom.sumInl : LanD →ᴸ Lexp LanD).reduct M
    InterpretsOrderedFieldTerms (A := M) termsD)
include hF

omit [IsStrictOrderedRing M] [M ⊨ TexpD] in
theorem inl_zero_eq : Structure.funMap sZero (Fin.elim0 : Fin 0 → M) = 0 := by
  letI : LanD.Structure M := (LHom.sumInl : LanD →ᴸ Lexp LanD).reduct M
  exact funMap_zero_eq hF

omit [IsStrictOrderedRing M] in
theorem inl_add_eq (a b : M) : Structure.funMap sAdd ![a, b] = a + b := by
  letI : LanD.Structure M := (LHom.sumInl : LanD →ᴸ Lexp LanD).reduct M
  haveI : M ⊨ TanD := reduct_model_TanD
  exact funMap_add_eq hF a b

omit [IsStrictOrderedRing M] [M ⊨ TexpD] in
theorem inl_mul_eq (a b : M) : Structure.funMap sMul ![a, b] = a * b := by
  letI : LanD.Structure M := (LHom.sumInl : LanD →ᴸ Lexp LanD).reduct M
  exact funMap_mul_eq hF a b

omit [IsStrictOrderedRing M] [M ⊨ TexpD] in
theorem inl_le_iff (a b : M) : Structure.RelMap sLe ![a, b] ↔ a ≤ b := by
  letI : LanD.Structure M := (LHom.sumInl : LanD →ᴸ Lexp LanD).reduct M
  exact funMap_le_iff hF a b

omit hF [Field M] [LinearOrder M] [IsStrictOrderedRing M] [M ⊨ TexpD] in
theorem expMap_eq (a : M) : expMap (L := LanD) a = Structure.funMap sExp ![a] := by
  unfold expMap; rfl

omit hF [Field M] [LinearOrder M] [IsStrictOrderedRing M] [M ⊨ TexpD] in
theorem logMap_eq (a : M) : logMap (L := LanD) a = Structure.funMap sLog ![a] := by
  unfold logMap; rfl

omit [IsStrictOrderedRing M] in
/-- **The laws of `exp` and `log`** hold in every model of `T_exp`. -/
theorem expLogLaws_TexpD : ExpLogLaws (L := LanD) M where
  exp_pos x := by
    have h := transfer_TexpD (M := M) (∼(eLe (eExp (ev 0)) eZero) : (Lexp LanD).BoundedFormula Empty 1)
      (eLe_isQF _ _).not (fun _ ys => by simp [Real.exp_pos]) ![x]
    simp only [BoundedFormula.realize_not, realize_eLe, realize_eExp, realize_eZero,
      Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero] at h
    rw [inl_zero_eq hF, inl_le_iff hF, not_le] at h
    rw [expMap_eq]
    exact h
  exp_add x y := by
    have h := transfer_TexpD (M := M)
      ((eExp (eAdd (ev 0) (ev 1))) =' (eMul (eExp (ev 0)) (eExp (ev 1))) :
        (Lexp LanD).BoundedFormula Empty 2)
      (BoundedFormula.IsAtomic.equal _ _).isQF (fun _ ys => by simp [Real.exp_add]) ![x, y]
    simp only [BoundedFormula.realize_bdEqual, realize_eExp, realize_eAdd, realize_eMul,
      Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [inl_add_eq hF, inl_mul_eq hF] at h
    rw [expMap_eq, expMap_eq, expMap_eq]
    exact h
  exp_strictMono x y hxy := by
    have h := transfer_TexpD (M := M)
      (((∼(eLe (ev 1) (ev 0))) ⟹ (∼(eLe (eExp (ev 1)) (eExp (ev 0))))) :
        (Lexp LanD).BoundedFormula Empty 2)
      ((eLe_isQF _ _).not.imp (eLe_isQF _ _).not) (fun _ ys => by simp) ![x, y]
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_eLe, realize_eExp,
      Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [inl_le_iff hF, inl_le_iff hF, not_le, not_le] at h
    rw [expMap_eq, expMap_eq]
    exact h hxy
  exp_surj y hy := by
    have h := transfer_TexpD (M := M)
      (((∼(eLe (ev 0) eZero)) ⟹ ((eExp (eLog (ev 0))) =' ev 0)) :
        (Lexp LanD).BoundedFormula Empty 1)
      ((eLe_isQF _ _).not.imp (BoundedFormula.IsAtomic.equal _ _).isQF)
      (fun _ ys => by
        simp only [BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_eLe,
          BoundedFormula.realize_bdEqual, realize_eZero, realize_eExp, realize_eLog,
          Term.realize_var, Sum.elim_inr, funMap_sExp_real, funMap_sLog_real, funMap_sZero_real,
          relMap_sLe_real, Matrix.cons_val_zero, Matrix.cons_val_one, not_le]
        intro h
        rw [realLog_pos h, Real.exp_log h]) ![y]
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_eLe,
      BoundedFormula.realize_bdEqual, realize_eZero, realize_eExp, realize_eLog,
      Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero] at h
    rw [inl_zero_eq hF, inl_le_iff hF, not_le] at h
    refine ⟨logMap (L := LanD) y, ?_⟩
    rw [expMap_eq, logMap_eq]
    exact h hy
  log_exp x := by
    have h := transfer_TexpD (M := M)
      (((eLog (eExp (ev 0))) =' ev 0) : (Lexp LanD).BoundedFormula Empty 1)
      (BoundedFormula.IsAtomic.equal _ _).isQF
      (fun _ ys => by simp [realLog_pos (Real.exp_pos _)]) ![x]
    simp only [BoundedFormula.realize_bdEqual, realize_eLog, realize_eExp, Term.realize_var,
      Sum.elim_inr, Matrix.cons_val_zero] at h
    rw [logMap_eq, expMap_eq]
    exact h
  log_of_nonpos x hx := by
    have h := transfer_TexpD (M := M)
      (((eLe (ev 0) eZero) ⟹ ((eLog (ev 0)) =' eZero)) : (Lexp LanD).BoundedFormula Empty 1)
      ((eLe_isQF _ _).imp (BoundedFormula.IsAtomic.equal _ _).isQF)
      (fun _ ys => by
        simp only [BoundedFormula.realize_imp, realize_eLe, BoundedFormula.realize_bdEqual,
          realize_eZero, realize_eLog, Term.realize_var, Sum.elim_inr, funMap_sLog_real,
          funMap_sZero_real, relMap_sLe_real, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact realLog_of_nonpos) ![x]
    simp only [BoundedFormula.realize_imp, realize_eLe, BoundedFormula.realize_bdEqual,
      realize_eZero, realize_eLog, Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero] at h
    rw [inl_zero_eq hF, inl_le_iff hF] at h
    rw [logMap_eq]
    exact h hx

end Model

end PseudoExp.Section1
