module

public import PseudoExpSection2.FlatStructure
public import PseudoExpSection2.Lemma218

/-!
# The theory `TCVF^♭` (Definition 2.2) as sentences of `L_TΓ^♭`

This file translates formulas of `L_T` and `L_exp` into `L_TΓ^♭`, on the sort `VF` (`ofLexpV`),
on the sort `VF` relativized to `K` (`ofLexpK`) and on the sort `Γ` (`ofLexpG`). They are used to
write the schemes of Definition 2.2.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u

variable {L : Language.{u, u}}

/-- `exp`, `log` interpreted by given maps. -/
@[instance_reducible, expose]
def expLogStr {X : Type*} (ex lo : X → X) : expLogLanguage.Structure X where
  funMap {n} f x := match n, f, x with
    | _, ExpLogFunctions.exp, x => ex (x 0)
    | _, ExpLogFunctions.log, x => lo (x 0)
  RelMap {_} r := Empty.elim r

/-- The `L_exp`-structure with the given `L_T`-structure and `exp`, `log`. -/
@[instance_reducible, expose]
def lexpStr {X : Type*} [L.Structure X] (ex lo : X → X) : (Lexp L).Structure X :=
  @Language.sumStructure L expLogLanguage X _ (expLogStr ex lo)

/-- The variables of a bounded formula as the variables `Fin (k + n)`. -/
@[expose] def bvarF (k n : ℕ) : Fin k ⊕ Fin n → Fin (k + n) :=
  Sum.elim (Fin.castAdd n) (Fin.natAdd k)

theorem append_comp_bvarF {α : Type*} {k n : ℕ} (xs : Fin k → α) (ys : Fin n → α) :
    Fin.append xs ys ∘ bvarF k n = Sum.elim xs ys := by
  funext z
  rcases z with i | j <;> simp [bvarF]

/-! ### Terms -/

/-- An `L_exp`-term as a term of sort `VF`. -/
@[expose] def lexpTermV {N : ℕ} {α : Type*} (g : α → Fin N) : (Lexp L).Term α → FTerm L N 0 .vf
  | .var a => .varV (g a)
  | .func (Sum.inl f) ts => .funV f (fun i => lexpTermV g (ts i))
  | .func (Sum.inr ExpLogFunctions.exp) ts => .expV (lexpTermV g (ts 0))
  | .func (Sum.inr ExpLogFunctions.log) ts => .logV (lexpTermV g (ts 0))

/-- An `L_exp`-term as a term of sort `Γ`. -/
@[expose] def lexpTermG {N : ℕ} {α : Type*} (g : α → Fin N) : (Lexp L).Term α → FTerm L 0 N .g
  | .var a => .varG (g a)
  | .func (Sum.inl f) ts => .funG f (fun i => lexpTermG g (ts i))
  | .func (Sum.inr ExpLogFunctions.exp) ts => .expG (lexpTermG g (ts 0))
  | .func (Sum.inr ExpLogFunctions.log) ts => .logG (lexpTermG g (ts 0))

section TermEval

variable {V G : Type u} [L.Structure V] [L.Structure G] (S : FlatData V G)

theorem eval_lexpTermV {N : ℕ} {α : Type*} (g : α → Fin N) (w : Fin N → V)
    (t : (Lexp L).Term α) :
    (lexpTermV g t).eval S w Fin.elim0 =
      @Term.realize (Lexp L) V (lexpStr S.expV S.logV) _ (w ∘ g) t := by
  letI := lexpStr (L := L) S.expV S.logV
  induction t with
  | var a => rfl
  | func f ts ih =>
    rcases f with f | f
    · show funMap (L := L) f (fun i => (lexpTermV g (ts i)).eval S w Fin.elim0) = _
      simp only [ih]
      rfl
    · cases f
      · show S.expV ((lexpTermV g (ts 0)).eval S w Fin.elim0) = _
        rw [ih]
        rfl
      · show S.logV ((lexpTermV g (ts 0)).eval S w Fin.elim0) = _
        rw [ih]
        rfl

theorem eval_lexpTermG {N : ℕ} {α : Type*} (g : α → Fin N) (w : Fin N → G)
    (t : (Lexp L).Term α) :
    (lexpTermG g t).eval S Fin.elim0 w =
      @Term.realize (Lexp L) G (lexpStr S.expG S.logG) _ (w ∘ g) t := by
  letI := lexpStr (L := L) S.expG S.logG
  induction t with
  | var a => rfl
  | func f ts ih =>
    rcases f with f | f
    · show funMap (L := L) f (fun i => (lexpTermG g (ts i)).eval S Fin.elim0 w) = _
      simp only [ih]
      rfl
    · cases f
      · show S.expG ((lexpTermG g (ts 0)).eval S Fin.elim0 w) = _
        rw [ih]
        rfl
      · show S.logG ((lexpTermG g (ts 0)).eval S Fin.elim0 w) = _
        rw [ih]
        rfl

theorem eval_lexpTermV_K {N : ℕ} {α : Type*} (g : α → Fin N)
    (hcl : ∀ {n} (f : L.Functions n) (x : Fin n → V), (∀ i, x i ∈ S.K) → funMap f x ∈ S.K)
    (hex : ∀ x ∈ S.K, S.expV x ∈ S.K) (hlo : ∀ x ∈ S.K, S.logV x ∈ S.K)
    (w : Fin N → S.K) (t : (Lexp L).Term α) :
    (lexpTermV g t).eval S (fun i => (w i : V)) Fin.elim0 =
      ((@Term.realize (Lexp L) S.K (expStructureOn S.K hcl S.expV S.logV hex hlo) _ (w ∘ g) t :
        S.K) : V) := by
  letI := expStructureOn S.K hcl S.expV S.logV hex hlo
  induction t with
  | var a => rfl
  | func f ts ih =>
    rcases f with f | f
    · show funMap (L := L) f (fun i => (lexpTermV g (ts i)).eval S _ Fin.elim0) = _
      simp only [ih]
      rfl
    · cases f
      · show S.expV ((lexpTermV g (ts 0)).eval S _ Fin.elim0) = _
        rw [ih]
        rfl
      · show S.logV ((lexpTermV g (ts 0)).eval S _ Fin.elim0) = _
        rw [ih]
        rfl

end TermEval

/-! ### Formulas -/

/-- An `L_exp`-formula on the sort `VF`; the bound variables become the last variables. -/
@[expose] def ofLexpV {k : ℕ} : {n : ℕ} → (Lexp L).BoundedFormula (Fin k) n → FForm L (k + n) 0
  | _, .falsum => .falsum
  | n, .equal t₁ t₂ => .equal (lexpTermV (bvarF k n) t₁) (lexpTermV (bvarF k n) t₂)
  | n, .rel (Sum.inl R) ts => .relV R (fun i => lexpTermV (bvarF k n) (ts i))
  | _, .rel (Sum.inr r) _ => Empty.elim r
  | _, .imp φ ψ => .imp (ofLexpV φ) (ofLexpV ψ)
  | n, .all φ => .allV (ofLexpV (k := k) (n := n + 1) φ)

/-- An `L_exp`-formula on the sort `VF`, relativized to `K`. -/
@[expose] def ofLexpK {k : ℕ} : {n : ℕ} → (Lexp L).BoundedFormula (Fin k) n → FForm L (k + n) 0
  | _, .falsum => .falsum
  | n, .equal t₁ t₂ => .equal (lexpTermV (bvarF k n) t₁) (lexpTermV (bvarF k n) t₂)
  | n, .rel (Sum.inl R) ts => .relV R (fun i => lexpTermV (bvarF k n) (ts i))
  | _, .rel (Sum.inr r) _ => Empty.elim r
  | _, .imp φ ψ => .imp (ofLexpK φ) (ofLexpK ψ)
  | n, .all φ => .allV (.imp (.K (.varV (Fin.last (k + n)))) (ofLexpK (k := k) (n := n + 1) φ))

/-- An `L_exp`-formula on the sort `Γ`. -/
@[expose] def ofLexpG {k : ℕ} : {n : ℕ} → (Lexp L).BoundedFormula (Fin k) n → FForm L 0 (k + n)
  | _, .falsum => .falsum
  | n, .equal t₁ t₂ => .equal (lexpTermG (bvarF k n) t₁) (lexpTermG (bvarF k n) t₂)
  | n, .rel (Sum.inl R) ts => .relG R (fun i => lexpTermG (bvarF k n) (ts i))
  | _, .rel (Sum.inr r) _ => Empty.elim r
  | _, .imp φ ψ => .imp (ofLexpG φ) (ofLexpG ψ)
  | n, .all φ => .allG (ofLexpG (k := k) (n := n + 1) φ)

section FormulaSat

variable {V G : Type u} [L.Structure V] [L.Structure G] (S : FlatData V G)

theorem sat_ofLexpV {k : ℕ} : ∀ {n : ℕ} (φ : (Lexp L).BoundedFormula (Fin k) n)
    (xs : Fin k → V) (ys : Fin n → V),
    (ofLexpV φ).Sat S (Fin.append xs ys) Fin.elim0 ↔
      @BoundedFormula.Realize (Lexp L) V (lexpStr S.expV S.logV) _ _ φ xs ys
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, xs, ys => by
    show (lexpTermV _ t₁).eval S _ _ = (lexpTermV _ t₂).eval S _ _ ↔ _
    rw [eval_lexpTermV, eval_lexpTermV, append_comp_bvarF]
    rfl
  | _, .rel (Sum.inl R) ts, xs, ys => by
    show RelMap (L := L) R (fun i => (lexpTermV _ (ts i)).eval S _ _) ↔ _
    simp only [eval_lexpTermV, append_comp_bvarF]
    rfl
  | _, .rel (Sum.inr r) _, _, _ => Empty.elim r
  | _, .imp φ ψ, xs, ys => by
    show (_ → _) ↔ (_ → _)
    rw [sat_ofLexpV φ, sat_ofLexpV ψ]
  | _, .all φ, xs, ys => by
    show (∀ x : V, _) ↔ (∀ x : V, _)
    refine forall_congr' fun x => ?_
    rw [← Fin.append_snoc]
    exact sat_ofLexpV φ xs (Fin.snoc ys x)

theorem sat_ofLexpG {k : ℕ} : ∀ {n : ℕ} (φ : (Lexp L).BoundedFormula (Fin k) n)
    (xs : Fin k → G) (ys : Fin n → G),
    (ofLexpG φ).Sat S Fin.elim0 (Fin.append xs ys) ↔
      @BoundedFormula.Realize (Lexp L) G (lexpStr S.expG S.logG) _ _ φ xs ys
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, xs, ys => by
    show (lexpTermG _ t₁).eval S _ _ = (lexpTermG _ t₂).eval S _ _ ↔ _
    rw [eval_lexpTermG, eval_lexpTermG, append_comp_bvarF]
    rfl
  | _, .rel (Sum.inl R) ts, xs, ys => by
    show RelMap (L := L) R (fun i => (lexpTermG _ (ts i)).eval S _ _) ↔ _
    simp only [eval_lexpTermG, append_comp_bvarF]
    rfl
  | _, .rel (Sum.inr r) _, _, _ => Empty.elim r
  | _, .imp φ ψ, xs, ys => by
    show (_ → _) ↔ (_ → _)
    rw [sat_ofLexpG φ, sat_ofLexpG ψ]
  | _, .all φ, xs, ys => by
    show (∀ x : G, _) ↔ (∀ x : G, _)
    refine forall_congr' fun x => ?_
    rw [← Fin.append_snoc]
    exact sat_ofLexpG φ xs (Fin.snoc ys x)

theorem sat_ofLexpK
    (hcl : ∀ {n} (f : L.Functions n) (x : Fin n → V), (∀ i, x i ∈ S.K) → funMap f x ∈ S.K)
    (hex : ∀ x ∈ S.K, S.expV x ∈ S.K) (hlo : ∀ x ∈ S.K, S.logV x ∈ S.K) {k : ℕ} :
    ∀ {n : ℕ} (φ : (Lexp L).BoundedFormula (Fin k) n) (xs : Fin k → S.K) (ys : Fin n → S.K),
    (ofLexpK φ).Sat S (Fin.append (fun i => (xs i : V)) (fun i => (ys i : V))) Fin.elim0 ↔
      @BoundedFormula.Realize (Lexp L) S.K (expStructureOn S.K hcl S.expV S.logV hex hlo) _ _
        φ xs ys
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, xs, ys => by
    show (lexpTermV _ t₁).eval S _ _ = (lexpTermV _ t₂).eval S _ _ ↔ _
    have e : Fin.append (fun i => (xs i : V)) (fun i => (ys i : V)) =
        fun i => ((Fin.append xs ys i : S.K) : V) := by
      funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
    rw [e, eval_lexpTermV_K S _ hcl hex hlo, eval_lexpTermV_K S _ hcl hex hlo, append_comp_bvarF]
    exact Subtype.ext_iff.symm
  | _, .rel (Sum.inl R) ts, xs, ys => by
    show RelMap (L := L) R (fun i => (lexpTermV _ (ts i)).eval S _ _) ↔ _
    have e : Fin.append (fun i => (xs i : V)) (fun i => (ys i : V)) =
        fun i => ((Fin.append xs ys i : S.K) : V) := by
      funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
    simp only [e, eval_lexpTermV_K S _ hcl hex hlo, append_comp_bvarF]
    rfl
  | _, .rel (Sum.inr r) _, _, _ => Empty.elim r
  | _, .imp φ ψ, xs, ys => by
    show (_ → _) ↔ (_ → _)
    rw [sat_ofLexpK hcl hex hlo φ, sat_ofLexpK hcl hex hlo ψ]
  | n, .all φ, xs, ys => by
    have hK : ∀ x : V, (FForm.K (.varV (Fin.last (k + n))) : FForm L (k + n + 1) 0).Sat S
        (Fin.snoc (Fin.append (fun i => (xs i : V)) (fun i => (ys i : V))) x) Fin.elim0 ↔
          x ∈ S.K := by
      intro x
      show (Fin.snoc _ x : Fin (k + n + 1) → V) (Fin.last (k + n)) ∈ S.K ↔ _
      rw [Fin.snoc_last]
    show (∀ x : V, (FForm.K _).Sat S _ _ → (ofLexpK φ).Sat S _ _) ↔ (∀ x : S.K, _)
    constructor
    · intro h x
      have := h x ((hK x).mpr x.2)
      rw [← Fin.append_snoc] at this
      have e : (Fin.snoc (fun i => (ys i : V)) (x : V) : Fin (n + 1) → V) =
          fun i => ((Fin.snoc ys x : Fin (n + 1) → S.K) i : V) :=
        (Fin.comp_snoc Subtype.val ys x).symm
      rw [e] at this
      exact (sat_ofLexpK hcl hex hlo φ xs (Fin.snoc ys x)).mp this
    · intro h x hx
      have hx' := (hK x).mp hx
      rw [← Fin.append_snoc]
      have e : (Fin.snoc (fun i => (ys i : V)) x : Fin (n + 1) → V) =
          fun i => ((Fin.snoc ys (⟨x, hx'⟩ : S.K) : Fin (n + 1) → S.K) i : V) :=
        (Fin.comp_snoc Subtype.val ys (⟨x, hx'⟩ : S.K)).symm
      rw [e]
      exact (sat_ofLexpK hcl hex hlo φ xs (Fin.snoc ys (⟨x, hx'⟩ : S.K))).mpr (h ⟨x, hx'⟩)

end FormulaSat

/-! ### Field terms and comparisons on both sorts -/

/-- An `L_T`-term with terms of sort `Γ` substituted for its variables. -/
@[expose] def FTerm.ofTermG {nv ng : ℕ} {β : Type*} : L.Term β → (β → FTerm L nv ng .g) →
    FTerm L nv ng .g
  | .var b, ts => ts b
  | .func f us, ts => .funG f (fun i => ofTermG (us i) ts)

section Builders

variable (F : OrderedFieldTerms L) {nv ng : ℕ}

/-- `0` of sort `Γ`. -/
@[expose] def zeroG : FTerm L nv ng .g := FTerm.ofTermG F.zero Empty.elim
/-- `1` of sort `Γ`. -/
@[expose] def oneG : FTerm L nv ng .g := FTerm.ofTermG F.one Empty.elim
/-- `a · b` in `Γ`. -/
@[expose] def mulG (a b : FTerm L nv ng .g) : FTerm L nv ng .g := FTerm.ofTermG F.mul ![a, b]
/-- `a - b` in `Γ`. -/
@[expose] def subG (a b : FTerm L nv ng .g) : FTerm L nv ng .g := FTerm.ofTermG F.sub ![a, b]
/-- `a ≤ b` in `VF`. -/
@[expose] def leV (a b : FTerm L nv ng .vf) : FForm L nv ng := .relV F.le ![a, b]
/-- `a ≤ b` in `Γ`. -/
@[expose] def leG (a b : FTerm L nv ng .g) : FForm L nv ng := .relG F.le ![a, b]
/-- `|γ| ≤ 1` in `Γ`. -/
@[expose] def absLeOneGF (γ : FTerm L nv ng .g) : FForm L nv ng :=
  FForm.conj (leG F (subG F (zeroG F) (oneG F)) γ) (leG F γ (oneG F))
/-- `|γ| < 1` in `Γ`. -/
@[expose] def absLtOneGF (γ : FTerm L nv ng .g) : FForm L nv ng :=
  FForm.conj (ltG F (subG F (zeroG F) (oneG F)) γ) (ltG F γ (oneG F))
/-- `|γ| = 1` in `Γ`. -/
@[expose] def absEqOneGF (γ : FTerm L nv ng .g) : FForm L nv ng :=
  FForm.disj (.equal γ (oneG F)) (.equal γ (subG F (zeroG F) (oneG F)))

end Builders

section BuilderEval

variable {F : OrderedFieldTerms L} {V G : Type u} [Field V] [LinearOrder V]
  [IsStrictOrderedRing V] [Field G] [LinearOrder G] [IsStrictOrderedRing G]
  [L.Structure V] [L.Structure G] (S : FlatData V G)
  (hFV : InterpretsOrderedFieldTerms (A := V) F) (hFG : InterpretsOrderedFieldTerms (A := G) F)
  {nv ng : ℕ} (xv : Fin nv → V) (xg : Fin ng → G)

theorem eval_ofTermV {β : Type*} (t : L.Term β) (ts : β → FTerm L nv ng .vf) :
    (FTerm.ofTermV t ts).eval S xv xg = t.realize (fun b => (ts b).eval S xv xg) := by
  induction t with
  | var b => rfl
  | func f us ih =>
    show funMap f (fun i => (FTerm.ofTermV (us i) ts).eval S xv xg) = _
    simp only [ih]
    rfl

theorem eval_ofTermG {β : Type*} (t : L.Term β) (ts : β → FTerm L nv ng .g) :
    (FTerm.ofTermG t ts).eval S xv xg = t.realize (fun b => (ts b).eval S xv xg) := by
  induction t with
  | var b => rfl
  | func f us ih =>
    show funMap f (fun i => (FTerm.ofTermG (us i) ts).eval S xv xg) = _
    simp only [ih]
    rfl

include hFV in
theorem eval_zeroV : (zeroV F : FTerm L nv ng .vf).eval S xv xg = 0 := by
  rw [zeroV, eval_ofTermV, show (fun b : Empty => (Empty.elim b : FTerm L nv ng .vf).eval S xv xg)
    = Empty.elim from funext fun b => b.elim]
  exact hFV.zero

include hFV in
theorem eval_oneV : (oneV F : FTerm L nv ng .vf).eval S xv xg = 1 := by
  rw [oneV, eval_ofTermV, show (fun b : Empty => (Empty.elim b : FTerm L nv ng .vf).eval S xv xg)
    = Empty.elim from funext fun b => b.elim]
  exact hFV.one

include hFV in
theorem eval_mulV (a b : FTerm L nv ng .vf) :
    (mulV F a b).eval S xv xg = a.eval S xv xg * b.eval S xv xg := by
  rw [mulV, eval_ofTermV, hFV.mul]; rfl

include hFV in
theorem eval_subV (a b : FTerm L nv ng .vf) :
    (subV F a b).eval S xv xg = a.eval S xv xg - b.eval S xv xg := by
  rw [subV, eval_ofTermV, hFV.sub]; rfl

include hFG in
theorem eval_zeroG : (zeroG F : FTerm L nv ng .g).eval S xv xg = 0 := by
  rw [zeroG, eval_ofTermG, show (fun b : Empty => (Empty.elim b : FTerm L nv ng .g).eval S xv xg)
    = Empty.elim from funext fun b => b.elim]
  exact hFG.zero

include hFG in
theorem eval_oneG : (oneG F : FTerm L nv ng .g).eval S xv xg = 1 := by
  rw [oneG, eval_ofTermG, show (fun b : Empty => (Empty.elim b : FTerm L nv ng .g).eval S xv xg)
    = Empty.elim from funext fun b => b.elim]
  exact hFG.one

include hFG in
theorem eval_mulG (a b : FTerm L nv ng .g) :
    (mulG F a b).eval S xv xg = a.eval S xv xg * b.eval S xv xg := by
  rw [mulG, eval_ofTermG, hFG.mul]; rfl

include hFG in
theorem eval_subG (a b : FTerm L nv ng .g) :
    (subG F a b).eval S xv xg = a.eval S xv xg - b.eval S xv xg := by
  rw [subG, eval_ofTermG, hFG.sub]; rfl

include hFV in
theorem sat_leV (a b : FTerm L nv ng .vf) :
    (leV F a b).Sat S xv xg ↔ a.eval S xv xg ≤ b.eval S xv xg :=
  hFV.le (fun i => (![a, b] i).eval S xv xg)

include hFG in
theorem sat_leG (a b : FTerm L nv ng .g) :
    (leG F a b).Sat S xv xg ↔ a.eval S xv xg ≤ b.eval S xv xg :=
  hFG.le (fun i => (![a, b] i).eval S xv xg)

include hFG in
theorem sat_ltG (a b : FTerm L nv ng .g) :
    (ltG F a b).Sat S xv xg ↔ a.eval S xv xg < b.eval S xv xg := by
  rw [ltG, FForm.sat_conj, FForm.sat_neg, lt_iff_le_and_ne]
  exact and_congr (hFG.le (fun i => (![a, b] i).eval S xv xg)) Iff.rfl

include hFG in
theorem sat_absLeOneGF (γ : FTerm L nv ng .g) :
    (absLeOneGF F γ).Sat S xv xg ↔ |γ.eval S xv xg| ≤ 1 := by
  rw [absLeOneGF, FForm.sat_conj, sat_leG S hFG, sat_leG S hFG, eval_subG S hFG,
    eval_zeroG S hFG, eval_oneG S hFG, zero_sub, abs_le]

include hFG in
theorem sat_absLtOneGF (γ : FTerm L nv ng .g) :
    (absLtOneGF F γ).Sat S xv xg ↔ |γ.eval S xv xg| < 1 := by
  rw [absLtOneGF, FForm.sat_conj, sat_ltG S hFG, sat_ltG S hFG, eval_subG S hFG,
    eval_zeroG S hFG, eval_oneG S hFG, zero_sub, abs_lt]

include hFG in
theorem sat_absEqOneGF (γ : FTerm L nv ng .g) :
    (absEqOneGF F γ).Sat S xv xg ↔ |γ.eval S xv xg| = 1 := by
  rw [absEqOneGF, FForm.sat_disj]
  show γ.eval S xv xg = (oneG F).eval S xv xg ∨
    γ.eval S xv xg = (subG F (zeroG F) (oneG F)).eval S xv xg ↔ _
  rw [eval_subG S hFG, eval_zeroG S hFG, eval_oneG S hFG, zero_sub, abs_eq zero_le_one]

end BuilderEval

/-- The universal closure of a formula, as a sentence. -/
@[expose] def sentenceF {k l : ℕ} (φ : FForm L k l) : FForm L 0 0 := FForm.closeAV (FForm.closeAG φ)

theorem FlatData.models_sentenceF {V G : Type u} [L.Structure V] [L.Structure G]
    (S : FlatData V G) {k l : ℕ} (φ : FForm L k l) :
    S.Models (sentenceF φ) ↔ ∀ (xv : Fin k → V) (xg : Fin l → G), φ.Sat S xv xg :=
  S.models_closeA φ

/-! ### The single axioms -/

/-- The single axioms of `TCVF^♭`: the signed valuation (`TCVF`), (Ax♭ 1)–(Ax♭ 3), (Ax♭ 5) and
(Ax♭ 6). The schemes are listed separately. -/
inductive FlatAxiom
  | vvZero | vvNe | vvMul | vvMono | vvK
  | acZero | acMem | acMul | acRes | acOfMem | acCongr
  | πZero | πMul | vvπ
  | expOff | logOff | expMem | logMem
  | acπInj | acπSurj | acπExp | acπLog

section Single

variable (F : OrderedFieldTerms L)

/-- The sentence of a single axiom. -/
@[expose] def flatSingleAx : FlatAxiom → FForm L 0 0
  | .vvZero => (sentenceF (k := 0) (l := 0)
      (.equal (.vv (zeroV F)) (zeroG F)))
  | .vvNe => (sentenceF (k := 1) (l := 0)
      (.imp (FForm.neg (.equal (.varV 0) (zeroV F))) (FForm.neg (.equal (.vv (.varV 0)) (zeroG F)))))
  | .vvMul => (sentenceF (k := 2) (l := 0)
      (.equal (.vv (mulV F (.varV 0) (.varV 1))) (mulG F (.vv (.varV 0)) (.vv (.varV 1)))))
  | .vvMono => (sentenceF (k := 2) (l := 0)
      (.imp (leV F (.varV 0) (.varV 1)) (leG F (.vv (.varV 0)) (.vv (.varV 1)))))
  | .vvK => (sentenceF (k := 1) (l := 0)
      (.imp (.K (.varV 0)) (absLeOneGF F (.vv (.varV 0)))))
  | .acZero => (sentenceF (k := 0) (l := 0)
      (.equal (.ac (zeroV F)) (zeroV F)))
  | .acMem => (sentenceF (k := 1) (l := 0)
      (.imp (FForm.neg (.equal (.varV 0) (zeroV F)))
        (FForm.conj (.K (.ac (.varV 0))) (FForm.neg (.equal (.ac (.varV 0)) (zeroV F))))))
  | .acMul => (sentenceF (k := 2) (l := 0)
      (.equal (.ac (mulV F (.varV 0) (.varV 1))) (mulV F (.ac (.varV 0)) (.ac (.varV 1)))))
  | .acRes => (sentenceF (k := 1) (l := 0)
      (.imp (absEqOneGF F (.vv (.varV 0))) (absLtOneGF F (.vv (subV F (.ac (.varV 0)) (.varV 0))))))
  | .acOfMem => (sentenceF (k := 1) (l := 0)
      (.imp (FForm.conj (.K (.varV 0)) (FForm.neg (.equal (.varV 0) (zeroV F))))
        (.equal (.ac (.varV 0)) (.varV 0))))
  | .acCongr => (sentenceF (k := 2) (l := 0)
      (.imp (FForm.conj (FForm.conj (absEqOneGF F (.vv (.varV 0))) (absEqOneGF F (.vv (.varV 1))))
          (absLtOneGF F (.vv (subV F (.varV 0) (.varV 1)))))
        (.equal (.ac (.varV 0)) (.ac (.varV 1)))))
  | .πZero => (sentenceF (k := 0) (l := 0)
      (.equal (.pi (zeroG F)) (zeroV F)))
  | .πMul => (sentenceF (k := 0) (l := 2)
      (.imp (FForm.conj (FForm.neg (.equal (.varG 0) (zeroG F)))
          (FForm.neg (.equal (.varG 1) (zeroG F))))
        (.equal (.pi (mulG F (.varG 0) (.varG 1))) (mulV F (.pi (.varG 0)) (.pi (.varG 1))))))
  | .vvπ => (sentenceF (k := 0) (l := 1)
      (.equal (.vv (.pi (.varG 0))) (.varG 0)))
  | .expOff => (sentenceF (k := 1) (l := 0)
      (.imp (FForm.neg (.K (.varV 0))) (.equal (.expV (.varV 0)) (zeroV F))))
  | .logOff => (sentenceF (k := 1) (l := 0)
      (.imp (FForm.neg (.K (.varV 0))) (.equal (.logV (.varV 0)) (zeroV F))))
  | .expMem => (sentenceF (k := 1) (l := 0)
      (.imp (.K (.varV 0)) (.K (.expV (.varV 0)))))
  | .logMem => (sentenceF (k := 1) (l := 0)
      (.imp (.K (.varV 0)) (.K (.logV (.varV 0)))))
  | .acπInj => (sentenceF (k := 0) (l := 2)
      (.imp (.equal (.ac (.pi (.varG 0))) (.ac (.pi (.varG 1)))) (.equal (.varG 0) (.varG 1))))
  | .acπSurj => (sentenceF (k := 1) (l := 0)
      (.imp (.K (.varV 0)) (FForm.neg (.allG (FForm.neg
        (.equal (.ac (.pi (.varG 0))) (.varV 0)))))))
  | .acπExp => (sentenceF (k := 0) (l := 1)
      (.equal (.ac (.pi (.expG (.varG 0)))) (.expV (.ac (.pi (.varG 0))))))
  | .acπLog => (sentenceF (k := 0) (l := 1)
      (.equal (.ac (.pi (.logG (.varG 0)))) (.logV (.ac (.pi (.varG 0))))))

/-- The meaning of a single axiom. -/
@[expose] def flatSingleProp {V G : Type u} [Field V] [LinearOrder V] [Field G] [LinearOrder G]
    (S : FlatData V G) : FlatAxiom → Prop
  | .vvZero => S.vv 0 = 0
  | .vvNe => ∀ x, x ≠ 0 → S.vv x ≠ 0
  | .vvMul => ∀ x y, S.vv (x * y) = S.vv x * S.vv y
  | .vvMono => ∀ x y, x ≤ y → S.vv x ≤ S.vv y
  | .vvK => ∀ x, x ∈ S.K → |S.vv x| ≤ 1
  | .acZero => S.ac 0 = 0
  | .acMem => ∀ x, x ≠ 0 → S.ac x ∈ S.K ∧ S.ac x ≠ 0
  | .acMul => ∀ x y, S.ac (x * y) = S.ac x * S.ac y
  | .acRes => ∀ x, |S.vv x| = 1 → |S.vv (S.ac x - x)| < 1
  | .acOfMem => ∀ x, x ∈ S.K → x ≠ 0 → S.ac x = x
  | .acCongr => ∀ x y, |S.vv x| = 1 → |S.vv y| = 1 → |S.vv (x - y)| < 1 → S.ac x = S.ac y
  | .πZero => S.π 0 = 0
  | .πMul => ∀ γ δ, γ ≠ 0 → δ ≠ 0 → S.π (γ * δ) = S.π γ * S.π δ
  | .vvπ => ∀ γ, S.vv (S.π γ) = γ
  | .expOff => ∀ x, x ∉ S.K → S.expV x = 0
  | .logOff => ∀ x, x ∉ S.K → S.logV x = 0
  | .expMem => ∀ x, x ∈ S.K → S.expV x ∈ S.K
  | .logMem => ∀ x, x ∈ S.K → S.logV x ∈ S.K
  | .acπInj => ∀ γ δ, S.ac (S.π γ) = S.ac (S.π δ) → γ = δ
  | .acπSurj => ∀ x, x ∈ S.K → ∃ γ, S.ac (S.π γ) = x
  | .acπExp => ∀ γ, S.ac (S.π (S.expG γ)) = S.expV (S.ac (S.π γ))
  | .acπLog => ∀ γ, S.ac (S.π (S.logG γ)) = S.logV (S.ac (S.π γ))

variable {F} {V G : Type u} [Field V] [LinearOrder V] [IsStrictOrderedRing V] [Field G]
  [LinearOrder G] [IsStrictOrderedRing G] [L.Structure V] [L.Structure G] (S : FlatData V G)
  (hFV : InterpretsOrderedFieldTerms (A := V) F) (hFG : InterpretsOrderedFieldTerms (A := G) F)

include hFV hFG in
theorem models_flatSingleAx_iff (a : FlatAxiom) :
    S.Models (flatSingleAx F a) ↔ flatSingleProp S a := by
  cases a <;>
  simp only [flatSingleAx, flatSingleProp, FlatData.models_sentenceF, FForm.Sat, FForm.sat_neg,
    FForm.sat_conj, FTerm.eval, eval_zeroV S hFV, eval_oneV S hFV, eval_mulV S hFV,
    eval_subV S hFV, eval_zeroG S hFG, eval_oneG S hFG, eval_mulG S hFG, sat_leV S hFV,
    sat_leG S hFG, sat_absLeOneGF S hFG, sat_absLtOneGF S hFG, sat_absEqOneGF S hFG,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero, Fin.cons_one, and_imp,
    not_forall, not_not, Fin.snoc_last, Fin.snoc_zero] <;>
  first
    | exact Iff.rfl
    | tauto
    | (constructor <;> intro h <;> simpa using h)

end Single

/-! ### Renaming and sentences -/

section SatRename

variable {V G : Type u} [L.Structure V] [L.Structure G] (S : FlatData V G)

theorem FTerm.eval_rename {nv ng nv' ng' : ℕ} (fv : Fin nv → Fin nv') (fg : Fin ng → Fin ng')
    (xv : Fin nv' → V) (xg : Fin ng' → G) {s : FSort} (t : FTerm L nv ng s) :
    (t.rename fv fg).eval S xv xg = t.eval S (xv ∘ fv) (xg ∘ fg) := by
  induction t with
  | varV i => rfl
  | varG j => rfl
  | funV f ts ih =>
    show funMap f (fun i => ((ts i).rename fv fg).eval S xv xg) = funMap f _
    simp only [ih]
  | funG f ts ih =>
    show funMap f (fun i => ((ts i).rename fv fg).eval S xv xg) = funMap f _
    simp only [ih]
  | vv t ih => show S.vv _ = S.vv _; rw [ih]
  | ac t ih => show S.ac _ = S.ac _; rw [ih]
  | pi t ih => show S.π _ = S.π _; rw [ih]
  | expV t ih => show S.expV _ = S.expV _; rw [ih]
  | logV t ih => show S.logV _ = S.logV _; rw [ih]
  | expG t ih => show S.expG _ = S.expG _; rw [ih]
  | logG t ih => show S.logG _ = S.logG _; rw [ih]

theorem FForm.sat_rename : ∀ {nv ng nv' ng' : ℕ} (fv : Fin nv → Fin nv') (fg : Fin ng → Fin ng')
    (φ : FForm L nv ng) (xv : Fin nv' → V) (xg : Fin ng' → G),
    (φ.rename fv fg).Sat S xv xg ↔ φ.Sat S (xv ∘ fv) (xg ∘ fg)
  | _, _, _, _, _, _, .falsum, _, _ => Iff.rfl
  | _, _, _, _, fv, fg, .equal t t', xv, xg => by
    show _ = _ ↔ _ = _
    rw [FTerm.eval_rename, FTerm.eval_rename]
  | _, _, _, _, fv, fg, .relV R ts, xv, xg => by
    show RelMap R (fun i => ((ts i).rename fv fg).eval S xv xg) ↔ _
    simp only [FTerm.eval_rename]
    rfl
  | _, _, _, _, fv, fg, .relG R ts, xv, xg => by
    show RelMap R (fun i => ((ts i).rename fv fg).eval S xv xg) ↔ _
    simp only [FTerm.eval_rename]
    rfl
  | _, _, _, _, fv, fg, .K t, xv, xg => by
    show _ ∈ S.K ↔ _ ∈ S.K
    rw [FTerm.eval_rename]
  | _, _, _, _, fv, fg, .imp φ ψ, xv, xg => by
    show (_ → _) ↔ (_ → _)
    rw [sat_rename fv fg φ, sat_rename fv fg ψ]
  | _, _, _, _, fv, fg, .allV φ, xv, xg => by
    show (∀ x, _) ↔ (∀ x, _)
    refine forall_congr' fun x => ?_
    rw [sat_rename (liftFin fv) fg φ, snoc_comp_liftFin]
  | _, _, _, _, fv, fg, .allG φ, xv, xg => by
    show (∀ x, _) ↔ (∀ x, _)
    refine forall_congr' fun x => ?_
    rw [sat_rename fv (liftFin fg) φ, snoc_comp_liftFin]

theorem sat_ofLexpV0 {k : ℕ} (φ : (Lexp L).Formula (Fin k)) (xs : Fin k → V) :
    (ofLexpV (n := 0) φ).Sat S xs Fin.elim0 ↔
      @Formula.Realize (Lexp L) V (lexpStr S.expV S.logV) _ φ xs := by
  have h := sat_ofLexpV S φ xs Fin.elim0
  rw [Fin.append_elim0] at h
  exact h

theorem sat_ofLexpG0 {k : ℕ} (φ : (Lexp L).Formula (Fin k)) (xs : Fin k → G) :
    (ofLexpG (n := 0) φ).Sat S Fin.elim0 xs ↔
      @Formula.Realize (Lexp L) G (lexpStr S.expG S.logG) _ φ xs := by
  have h := sat_ofLexpG S φ xs Fin.elim0
  rw [Fin.append_elim0] at h
  exact h

/-- A sentence of `L_exp` on the sort `VF`. -/
@[expose] def sentV (ψ : (Lexp L).Sentence) : FForm L 0 0 :=
  ofLexpV (k := 0) (n := 0) (ψ.relabel (Empty.elim : Empty → Fin 0))

/-- A sentence of `L_exp` on the sort `Γ`. -/
@[expose] def sentG (ψ : (Lexp L).Sentence) : FForm L 0 0 :=
  ofLexpG (k := 0) (n := 0) (ψ.relabel (Empty.elim : Empty → Fin 0))

/-- A sentence of `L_exp`, relativized to `K`. -/
@[expose] def sentK (ψ : (Lexp L).Sentence) : FForm L 0 0 :=
  ofLexpK (k := 0) (n := 0) (ψ.relabel (Empty.elim : Empty → Fin 0))

theorem models_sentV (ψ : (Lexp L).Sentence) :
    S.Models (sentV ψ) ↔ @Sentence.Realize (Lexp L) V (lexpStr S.expV S.logV) ψ := by
  letI := lexpStr (L := L) S.expV S.logV
  rw [FlatData.Models, sentV, sat_ofLexpV0, Formula.realize_relabel]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

theorem models_sentG (ψ : (Lexp L).Sentence) :
    S.Models (sentG ψ) ↔ @Sentence.Realize (Lexp L) G (lexpStr S.expG S.logG) ψ := by
  letI := lexpStr (L := L) S.expG S.logG
  rw [FlatData.Models, sentG, sat_ofLexpG0, Formula.realize_relabel]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

theorem models_sentK
    (hcl : ∀ {n} (f : L.Functions n) (x : Fin n → V), (∀ i, x i ∈ S.K) → funMap f x ∈ S.K)
    (hex : ∀ x ∈ S.K, S.expV x ∈ S.K) (hlo : ∀ x ∈ S.K, S.logV x ∈ S.K)
    (ψ : (Lexp L).Sentence) :
    S.Models (sentK ψ) ↔
      @Sentence.Realize (Lexp L) S.K (expStructureOn S.K hcl S.expV S.logV hex hlo) ψ := by
  letI := expStructureOn S.K hcl S.expV S.logV hex hlo
  have h := sat_ofLexpK S hcl hex hlo (ψ.relabel (Empty.elim : Empty → Fin 0)) Fin.elim0 Fin.elim0
  rw [FlatData.Models, sentK]
  rw [show (Fin.append (fun i => ((Fin.elim0 i : S.K) : V))
    (fun i => ((Fin.elim0 i : S.K) : V)) : Fin (0 + 0) → V) = Fin.elim0 from
      funext fun i => Fin.elim0 i] at h
  refine h.trans ?_
  show Formula.Realize _ _ ↔ _
  rw [Formula.realize_relabel]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

end SatRename

/-! ### The schemes and the theory -/

section Theory

variable {T : L.Theory} {E : Type u} [Field E] (hT : Hypogenous T E) (Texp : (Lexp L).Theory)

/-- The sentences of `T`, on the sort `VF`. -/
@[expose] noncomputable def flatTAx (φ : L.Sentence) : FForm L 0 0 :=
  sentV ((LHom.sumInl : L →ᴸ Lexp L).onSentence φ)

/-- (Ax♭ 1) `K` is closed under the function symbol `f` of `L_T`. -/
@[expose] def flatClosedAx : (Σ n, L.Functions n) → FForm L 0 0
  | ⟨n, f⟩ => sentenceF (k := n) (l := 0)
      (.imp (FForm.allOf (List.ofFn fun i => .K (.varV i))) (.K (.funV f fun i => .varV i)))

/-- The T-convexity scheme of `TCVF`: every parameter-free `L_T`-definable continuous function
maps the valuation ring into itself. -/
@[expose] noncomputable def flatTconvexAx (φ : L.Formula (Option (Fin 1))) : FForm L 0 0 :=
  .imp (FForm.conj (flatTAx (totL φ)) (flatTAx (contL hT.terms φ)))
    (sentenceF (k := 2) (l := 0) (.imp
      (FForm.conj (absLeOneGF hT.terms (.vv (.varV 0)))
        (ofLexpV (k := 2) (n := 0) ((LHom.sumInl : L →ᴸ Lexp L).onFormula (graphL φ 0 1))))
      (absLeOneGF hT.terms (.vv (.varV 1)))))

/-- (Ax♭ 3) The power scheme for the exponent `e`: `π(γ ^ e) = π(γ) ^ e` for `γ ∈ Γ⁺`. -/
@[expose] def flatPowerAx (e : E) : FForm L 0 0 :=
  sentenceF (k := 2) (l := 2) (.imp
    (FForm.conj (FForm.conj (FForm.conj (ltG hT.terms (zeroG hT.terms) (.varG 0))
        (.equal (.varV 0) (.pi (.varG 0))))
      ((ofLexpG (k := 2) (n := 0) ((LHom.sumInl : L →ᴸ Lexp L).onFormula (hT.graph e))).rename
        Fin.elim0 id))
      ((ofLexpV (k := 2) (n := 0) ((LHom.sumInl : L →ᴸ Lexp L).onFormula (hT.graph e))).rename
        id Fin.elim0))
    (.equal (.pi (.varG 1)) (.varV 1)))

/-- (Ax♭ 6) `acπ` commutes with the function symbol `f` of `L_T`. -/
@[expose] def flatAcπFunAx : (Σ n, L.Functions n) → FForm L 0 0
  | ⟨n, f⟩ => sentenceF (k := 0) (l := n)
      (.equal (.ac (.pi (.funG f fun i => .varG i))) (.funV f fun i => .ac (.pi (.varG i))))

/-- (Ax♭ 6) `acπ` preserves the relation symbol `R` of `L_T`. -/
@[expose] def flatAcπRelAx : (Σ n, L.Relations n) → FForm L 0 0
  | ⟨n, R⟩ => sentenceF (k := 0) (l := n)
      (FForm.conj (.imp (.relG R fun i => .varG i) (.relV R fun i => .ac (.pi (.varG i))))
        (.imp (.relV R fun i => .ac (.pi (.varG i))) (.relG R fun i => .varG i)))

/-- **Definition 2.2**: the theory `TCVF^♭` in `L_TΓ^♭`.
* `TCVF` (its `L_TΓ`-part): the sentences of `T` on `VF`; `vv` is a signed valuation onto `Γ`
  (`vvZero`, `vvNe`, `vvMul`, `vvMono`; onto by (Ax♭ 3)) whose valuation ring is T-convex;
* (Ax♭ 1) `K` is closed under `L_T` and lies in `𝒪`;
* (Ax♭ 2) `ac` is an angular component map with values in `K`;
* (Ax♭ 3) `π` is a cross-section with the power scheme;
* (Ax♭ 4) `Γ`, with its copy of `L_T` and `exp`, `log`, is a model of `T_exp`;
* (Ax♭ 5) `exp`, `log` on `VF` vanish off `K`, and `K` with them is a model of `T_exp`;
* (Ax♭ 6) `acπ = ac ∘ π` is an `L_exp`-isomorphism `Γ → K`. -/
@[expose] noncomputable def TCVFflat : Set (FForm L 0 0) :=
  Set.range (fun φ : T => flatTAx φ.1) ∪ Set.range (fun φ : Texp => sentG φ.1) ∪
    Set.range (fun φ : Texp => sentK φ.1) ∪ Set.range (flatClosedAx (L := L)) ∪
    Set.range (flatSingleAx hT.terms) ∪ Set.range (flatTconvexAx hT) ∪
    Set.range (flatPowerAx hT) ∪ Set.range (flatAcπFunAx (L := L)) ∪
    Set.range (flatAcπRelAx (L := L))

variable {V G : Type u} [Field V] [LinearOrder V] [IsStrictOrderedRing V] [Field G]
  [LinearOrder G] [IsStrictOrderedRing G] [L.Structure V] [L.Structure G]

/-- The meaning of the axioms of `TCVF^♭` in an `L_TΓ^♭`-structure whose two `L_T`-reducts are
ordered fields through the terms of `T`. -/
structure FlatProps (S : FlatData V G) : Prop where
  models_T : V ⊨ T
  models_Texp : @Theory.Model (Lexp L) G (lexpStr S.expG S.logG) Texp
  relTexp : ∀ φ ∈ Texp, S.Models (sentK φ)
  closed : ∀ {n} (f : L.Functions n) (x : Fin n → V), (∀ i, x i ∈ S.K) → funMap f x ∈ S.K
  single : ∀ a, flatSingleProp S a
  tconvex : ∀ φ : L.Formula (Option (Fin 1)), TotalGraph (M := V) φ →
    ContinuousGraph (M := V) φ → ∀ x y : V, |S.vv x| ≤ 1 → GraphRel φ x y → |S.vv y| ≤ 1
  power : ∀ (e : E) (γ γ' : G) (z : V), 0 < γ → (hT.graph e).Realize ![γ, γ'] →
    (hT.graph e).Realize ![S.π γ, z] → S.π γ' = z
  acπFun : ∀ {n} (f : L.Functions n) (γ : Fin n → G),
    S.ac (S.π (funMap f γ)) = funMap f (fun i => S.ac (S.π (γ i)))
  acπRel : ∀ {n} (R : L.Relations n) (γ : Fin n → G),
    RelMap R γ ↔ RelMap R (fun i => S.ac (S.π (γ i)))

variable {hT Texp} (S : FlatData V G)

theorem models_flatTAx (φ : L.Sentence) : S.Models (flatTAx φ) ↔ V ⊨ φ := by
  letI := lexpStr (L := L) S.expV S.logV
  rw [flatTAx, models_sentV, LHom.realize_onSentence]

theorem models_flatClosedAx {n : ℕ} (f : L.Functions n) :
    S.Models (flatClosedAx ⟨n, f⟩) ↔ ∀ x : Fin n → V, (∀ i, x i ∈ S.K) → funMap f x ∈ S.K := by
  rw [flatClosedAx, FlatData.models_sentenceF]
  refine forall_congr' fun x => ?_
  simp only [Fin.forall_fin_zero_pi]
  show (FForm.allOf _).Sat S x _ → _ ↔ _
  rw [FForm.sat_allOf, List.forall_mem_ofFn_iff]
  rfl

theorem models_flatTconvexAx (hFG : InterpretsOrderedFieldTerms (A := G) hT.terms)
    (hFV : InterpretsOrderedFieldTerms (A := V) hT.terms) (φ : L.Formula (Option (Fin 1))) :
    S.Models (flatTconvexAx hT φ) ↔ (TotalGraph (M := V) φ → ContinuousGraph (M := V) φ →
      ∀ x y : V, |S.vv x| ≤ 1 → GraphRel φ x y → |S.vv y| ≤ 1) := by
  letI := lexpStr (L := L) S.expV S.logV
  unfold flatTconvexAx
  rw [FlatData.Models, FForm.sat_imp, FForm.sat_conj,
    show (flatTAx (totL φ)).Sat S Fin.elim0 Fin.elim0 ↔ V ⊨ totL φ from models_flatTAx S _,
    show (flatTAx (contL hT.terms φ)).Sat S Fin.elim0 Fin.elim0 ↔ V ⊨ contL hT.terms φ from
      models_flatTAx S _, model_totL_iff, model_contL_iff hFV,
    show (sentenceF (k := 2) (l := 0) _).Sat S Fin.elim0 Fin.elim0 ↔ _ from
      FlatData.models_sentenceF S _]
  have hgraph : ∀ x y : V, (ofLexpV (k := 2) (n := 0)
      ((LHom.sumInl : L →ᴸ Lexp L).onFormula (graphL φ 0 1))).Sat S
        (Fin.cons x (Fin.cons y finZeroElim)) (finZeroElim : Fin 0 → G) ↔ GraphRel φ x y := by
    intro x y
    rw [Subsingleton.elim (finZeroElim : Fin 0 → G) Fin.elim0, sat_ofLexpV0,
      LHom.realize_onFormula, realize_graphL]
    rfl
  simp only [FForm.sat_imp, FForm.sat_conj, sat_absLeOneGF S hFG, FTerm.eval,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero, Fin.cons_one, and_imp, hgraph]

theorem models_flatPowerAx (hFG : InterpretsOrderedFieldTerms (A := G) hT.terms) (e : E) :
    S.Models (flatPowerAx hT e) ↔ ∀ (γ γ' : G) (z : V), 0 < γ →
      (hT.graph e).Realize ![γ, γ'] → (hT.graph e).Realize ![S.π γ, z] → S.π γ' = z := by
  rw [flatPowerAx, FlatData.models_sentenceF]
  have hG : ∀ (xv : Fin 2 → V) (xg : Fin 2 → G),
      ((ofLexpG (k := 2) (n := 0) ((LHom.sumInl : L →ᴸ Lexp L).onFormula (hT.graph e))).rename
        Fin.elim0 id).Sat S xv xg ↔ (hT.graph e).Realize xg := by
    intro xv xg
    letI := lexpStr (L := L) S.expG S.logG
    rw [FForm.sat_rename, Subsingleton.elim (xv ∘ Fin.elim0) Fin.elim0, sat_ofLexpG0,
      LHom.realize_onFormula]
    rfl
  have hV : ∀ (xv : Fin 2 → V) (xg : Fin 2 → G),
      ((ofLexpV (k := 2) (n := 0) ((LHom.sumInl : L →ᴸ Lexp L).onFormula (hT.graph e))).rename
        id Fin.elim0).Sat S xv xg ↔ (hT.graph e).Realize xv := by
    intro xv xg
    letI := lexpStr (L := L) S.expV S.logV
    rw [FForm.sat_rename, Subsingleton.elim (xg ∘ Fin.elim0) Fin.elim0, sat_ofLexpV0,
      LHom.realize_onFormula]
    rfl
  constructor
  · intro h γ γ' z hγ h1 h2
    have := h ![S.π γ, z] ![γ, γ']
    simp only [FForm.sat_imp, FForm.sat_conj, sat_ltG S hFG, eval_zeroG S hFG, hG, hV] at this
    exact this ⟨⟨⟨hγ, rfl⟩, h1⟩, h2⟩
  · intro h xv xg
    simp only [FForm.sat_imp, FForm.sat_conj, sat_ltG S hFG, eval_zeroG S hFG, hG, hV]
    rintro ⟨⟨⟨hγ, h0⟩, h1⟩, h2⟩
    have e1 : xg = ![xg 0, xg 1] := by funext i; fin_cases i <;> rfl
    have e2 : xv = ![S.π (xg 0), xv 1] := by
      funext i; fin_cases i
      · exact h0
      · rfl
    rw [e1] at h1
    rw [e2] at h2
    exact h (xg 0) (xg 1) (xv 1) hγ h1 h2

theorem models_flatAcπFunAx {n : ℕ} (f : L.Functions n) :
    S.Models (flatAcπFunAx ⟨n, f⟩) ↔
      ∀ γ : Fin n → G, S.ac (S.π (funMap f γ)) = funMap f (fun i => S.ac (S.π (γ i))) := by
  rw [flatAcπFunAx, FlatData.models_sentenceF]
  simp only [Fin.forall_fin_zero_pi]
  exact Iff.rfl

theorem models_flatAcπRelAx {n : ℕ} (R : L.Relations n) :
    S.Models (flatAcπRelAx ⟨n, R⟩) ↔
      ∀ γ : Fin n → G, RelMap R γ ↔ RelMap R (fun i => S.ac (S.π (γ i))) := by
  rw [flatAcπRelAx, FlatData.models_sentenceF]
  simp only [Fin.forall_fin_zero_pi, FForm.sat_conj, FForm.sat_imp]
  exact forall_congr' fun γ => ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ => ⟨h₁, h₂⟩⟩

/-- The models of `TCVF^♭` are the structures satisfying `FlatProps`. -/
theorem modelsTheory_TCVFflat_iff (hFV : InterpretsOrderedFieldTerms (A := V) hT.terms)
    (hFG : InterpretsOrderedFieldTerms (A := G) hT.terms) :
    S.ModelsTheory (TCVFflat hT Texp) ↔ FlatProps hT Texp S := by
  have key : S.ModelsTheory (TCVFflat hT Texp) ↔
      (∀ φ : T, S.Models (flatTAx φ.1)) ∧ (∀ φ : Texp, S.Models (sentG φ.1)) ∧
      (∀ φ : Texp, S.Models (sentK φ.1)) ∧ (∀ p, S.Models (flatClosedAx (L := L) p)) ∧
      (∀ a, S.Models (flatSingleAx hT.terms a)) ∧ (∀ φ, S.Models (flatTconvexAx hT φ)) ∧
      (∀ e, S.Models (flatPowerAx hT e)) ∧ (∀ p, S.Models (flatAcπFunAx (L := L) p)) ∧
      (∀ p, S.Models (flatAcπRelAx (L := L) p)) := by
    simp only [FlatData.ModelsTheory, TCVFflat, Set.mem_union, Set.mem_range]
    constructor
    · intro h
      exact ⟨fun φ => h _ (by tauto), fun φ => h _ (by tauto), fun φ => h _ (by tauto),
        fun p => h _ (by tauto), fun a => h _ (by tauto), fun φ => h _ (by tauto),
        fun e => h _ (by tauto), fun p => h _ (by tauto), fun p => h _ (by tauto)⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ψ hψ
      rcases hψ with ((((((((⟨φ, rfl⟩ | ⟨φ, rfl⟩) | ⟨φ, rfl⟩) | ⟨p, rfl⟩) | ⟨a, rfl⟩) |
        ⟨φ, rfl⟩) | ⟨e, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩)
      exacts [h1 φ, h2 φ, h3 φ, h4 p, h5 a, h6 φ, h7 e, h8 p, h9 p]
  rw [key]
  letI := lexpStr (L := L) S.expG S.logG
  simp only [models_flatTAx, models_sentG, models_flatSingleAx_iff S hFV hFG,
    models_flatTconvexAx S hFG hFV, models_flatPowerAx S hFG, Sigma.forall,
    models_flatClosedAx, models_flatAcπFunAx, models_flatAcπRelAx, Subtype.forall]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨⟨fun φ hφ => h1 φ hφ⟩, ⟨fun φ hφ => h2 φ hφ⟩, h3, fun f x hx => h4 _ f x hx, h5, h6,
      h7, fun f γ => h8 _ f γ, fun R γ => h9 _ R γ⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨fun φ hφ => h1.realize_of_mem φ hφ, fun φ hφ => h2.realize_of_mem φ hφ, h3,
      fun _ f x hx => h4 f x hx, h5, h6, h7, fun _ f γ => h8 f γ, fun _ R γ => h9 R γ⟩

end Theory

end PseudoExp.Section2
