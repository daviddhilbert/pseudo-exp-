module

public import PseudoExpSection2.Prop29Flat

/-!
# Remark 2.14: Proposition 2.9 for `TKVF`

**Remark 2.14** (`TKVFModel.remark_2_14`): in a model of `TKVF`, every subset of `K^m` definable by
an `L_TK`-formula with parameters from `VF` is `L_exp(K)`-definable in `K`.

The paper views the model as `M^♭`. Every `L_TK`-formula is equivalent in `M^♭` to an
`L_TΓ^♭`-formula (`toFlat`, `toFlat_spec`), so Proposition 2.9 for `TCVF^♭` applies. All symbols
of `L_TK` other than `π` are `VF`-terms of `L_TΓ^♭` (with `vv = ac ∘ π ∘ vv^♭`, since
`acπ = id`). `π` of `L_TK` applies to all of `K`, so it is unnested:
`z = π(y)` becomes `(K(y) ∧ ∃γ (ac(π γ) = y ∧ z = π γ)) ∨ (¬K(y) ∧ z = 0)`. For each term `t`,
`thetaT t` is the formula `z = t(x)` (`thetaT_spec`).
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u

variable {L : Language.{u, u}}

/-! ### Renaming the variables of sorted formulas -/

namespace FTerm

variable {nv ng nv' ng' : ℕ}

/-- Rename the variables of a sorted term. -/
@[expose] def rename (fv : Fin nv → Fin nv') (fg : Fin ng → Fin ng') :
    {s : FSort} → FTerm L nv ng s → FTerm L nv' ng' s
  | _, .varV i => .varV (fv i)
  | _, .varG j => .varG (fg j)
  | _, .funV f ts => .funV f (fun i => (ts i).rename fv fg)
  | _, .funG f ts => .funG f (fun i => (ts i).rename fv fg)
  | _, .vv t => .vv (t.rename fv fg)
  | _, .ac t => .ac (t.rename fv fg)
  | _, .pi t => .pi (t.rename fv fg)
  | _, .expV t => .expV (t.rename fv fg)
  | _, .logV t => .logV (t.rename fv fg)
  | _, .expG t => .expG (t.rename fv fg)
  | _, .logG t => .logG (t.rename fv fg)

theorem realize_rename {M : Type*} [(LTK L).Structure M] (fv : Fin nv → Fin nv')
    (fg : Fin ng → Fin ng') (xv : Fin nv' → M) (xg : Fin ng' → M) {s : FSort}
    (t : FTerm L nv ng s) : (t.rename fv fg).realize xv xg = t.realize (xv ∘ fv) (xg ∘ fg) := by
  induction t with
  | varV i => rfl
  | varG j => rfl
  | funV f ts ih =>
    show funMap _ (fun i => ((ts i).rename fv fg).realize xv xg) = funMap _ _
    simp only [ih]
  | funG f ts ih =>
    show funMap _ (fun i => ((ts i).rename fv fg).realize xv xg) = funMap _ _
    simp only [ih]
  | vv t ih | ac t ih | pi t ih | expV t ih | logV t ih | expG t ih | logG t ih =>
    show tkFun L _ ((t.rename fv fg).realize xv xg) = tkFun L _ _
    rw [ih]

/-- An `L_T`-term with `VF`-terms substituted for its variables. -/
@[expose] def ofTermV {β : Type*} : L.Term β → (β → FTerm L nv ng .vf) → FTerm L nv ng .vf
  | .var b, ts => ts b
  | .func f us, ts => .funV f (fun i => ofTermV (us i) ts)

end FTerm

/-- Lift a map of variables to one more variable at the end. -/
@[expose] def liftFin {a b : ℕ} (f : Fin a → Fin b) : Fin (a + 1) → Fin (b + 1) :=
  Fin.lastCases (Fin.last b) (fun i => (f i).castSucc)

theorem snoc_comp_liftFin {α : Type*} {a b : ℕ} (f : Fin a → Fin b) (x : Fin b → α) (y : α) :
    (Fin.snoc x y : Fin (b + 1) → α) ∘ liftFin f = Fin.snoc (x ∘ f) y := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [liftFin]

namespace FForm

/-- Rename the variables of a sorted formula. -/
@[expose] def rename : {nv ng nv' ng' : ℕ} → (Fin nv → Fin nv') → (Fin ng → Fin ng') →
    FForm L nv ng → FForm L nv' ng'
  | _, _, _, _, _, _, .falsum => .falsum
  | _, _, _, _, fv, fg, .equal t t' => .equal (t.rename fv fg) (t'.rename fv fg)
  | _, _, _, _, fv, fg, .relV R ts => .relV R (fun i => (ts i).rename fv fg)
  | _, _, _, _, fv, fg, .relG R ts => .relG R (fun i => (ts i).rename fv fg)
  | _, _, _, _, fv, fg, .K t => .K (t.rename fv fg)
  | _, _, _, _, fv, fg, .imp φ ψ => .imp (φ.rename fv fg) (ψ.rename fv fg)
  | _, _, _, _, fv, fg, .allV φ => .allV (φ.rename (liftFin fv) fg)
  | _, _, _, _, fv, fg, .allG φ => .allG (φ.rename fv (liftFin fg))

variable {M : Type*} [(LTK L).Structure M]

theorem realize_rename : ∀ {nv ng nv' ng' : ℕ} (fv : Fin nv → Fin nv') (fg : Fin ng → Fin ng')
    (φ : FForm L nv ng) (xv : Fin nv' → M) (xg : Fin ng' → M),
    (φ.rename fv fg).Realize xv xg ↔ φ.Realize (xv ∘ fv) (xg ∘ fg)
  | _, _, _, _, _, _, .falsum, _, _ => Iff.rfl
  | _, _, _, _, fv, fg, .equal t t', xv, xg => by
    show _ = _ ↔ _ = _
    rw [FTerm.realize_rename, FTerm.realize_rename]
  | _, _, _, _, fv, fg, .relV R ts, xv, xg => by
    show RelMap (L := LTK L) (Sum.inl R) (fun i => ((ts i).rename fv fg).realize xv xg) ↔ _
    simp only [FTerm.realize_rename]
    rfl
  | _, _, _, _, fv, fg, .relG R ts, xv, xg => by
    show RelMap (L := LTK L) (Sum.inl R) (fun i => ((ts i).rename fv fg).realize xv xg) ↔ _
    simp only [FTerm.realize_rename]
    rfl
  | _, _, _, _, fv, fg, .K t, xv, xg => by
    show tkK L _ ↔ tkK L _
    rw [FTerm.realize_rename]
  | _, _, _, _, fv, fg, .imp φ ψ, xv, xg => by
    show (_ → _) ↔ (_ → _)
    rw [realize_rename fv fg φ, realize_rename fv fg ψ]
  | _, _, _, _, fv, fg, .allV φ, xv, xg => by
    show (∀ x, _) ↔ (∀ x, _)
    refine forall_congr' fun x => ?_
    rw [realize_rename (liftFin fv) fg φ, snoc_comp_liftFin]
  | _, _, _, _, fv, fg, .allG φ, xv, xg => by
    show (∀ x, tkK L x → _) ↔ (∀ x, tkK L x → _)
    refine forall_congr' fun x => imp_congr_right fun _ => ?_
    rw [realize_rename fv (liftFin fg) φ, snoc_comp_liftFin]

variable {nv ng : ℕ}

/-- Existential quantifier over a new `VF`-variable. -/
@[expose] def exV (φ : FForm L (nv + 1) ng) : FForm L nv ng := (FForm.allV φ.neg).neg

/-- Existential quantifier over a new `Γ`-variable, ranging over `K`. -/
@[expose] def exG (φ : FForm L nv (ng + 1)) : FForm L nv ng := (FForm.allG φ.neg).neg

/-- Existential quantifiers over `n` new `VF`-variables. -/
@[expose] def exVs : (n : ℕ) → FForm L (nv + n) ng → FForm L nv ng
  | 0, φ => φ
  | n + 1, φ => exVs n (exV φ)

theorem realize_exV (φ : FForm L (nv + 1) ng) (xv : Fin nv → M) (xg : Fin ng → M) :
    (exV φ).Realize xv xg ↔ ∃ x, φ.Realize (Fin.snoc xv x) xg := by
  show ¬(∀ x, ¬φ.Realize (Fin.snoc xv x) xg) ↔ _
  simp only [not_forall, not_not]

theorem realize_exG (φ : FForm L nv (ng + 1)) (xv : Fin nv → M) (xg : Fin ng → M) :
    (exG φ).Realize xv xg ↔ ∃ x, tkK L x ∧ φ.Realize xv (Fin.snoc xg x) := by
  show ¬(∀ x, tkK L x → ¬φ.Realize xv (Fin.snoc xg x)) ↔ _
  simp only [not_forall, not_not, exists_prop]

theorem realize_exVs : ∀ (n : ℕ) (φ : FForm L (nv + n) ng) (xv : Fin nv → M) (xg : Fin ng → M),
    (exVs n φ).Realize xv xg ↔ ∃ ys : Fin n → M, φ.Realize (Fin.append xv ys) xg
  | 0, φ, xv, xg => by
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      rw [Fin.append_elim0]
      exact h
    · rintro ⟨ys, h⟩
      rw [Subsingleton.elim ys Fin.elim0, Fin.append_elim0] at h
      exact h
  | n + 1, φ, xv, xg => by
    show (exVs n (exV φ)).Realize xv xg ↔ _
    rw [realize_exVs n (exV φ)]
    constructor
    · rintro ⟨ys, h⟩
      obtain ⟨y, hy⟩ := (realize_exV φ _ xg).mp h
      refine ⟨Fin.snoc ys y, ?_⟩
      rw [Fin.append_snoc]
      exact hy
    · rintro ⟨ys, h⟩
      refine ⟨Fin.init ys, (realize_exV φ _ xg).mpr ⟨ys (Fin.last n), ?_⟩⟩
      rw [← Fin.append_snoc, Fin.snoc_init_self]
      exact h

end FForm

/-! ### The formulas `z = t(x)` -/

theorem TKFunctions.arity_eq {n : ℕ} : TKFunctions n → n = 1
  | .vv => rfl
  | .ac => rfl
  | .π => rfl
  | .exp => rfl
  | .log => rfl

theorem TKRelations.arity_eq {n : ℕ} : TKRelations n → n = 1
  | .K => rfl

/-- The map sending the variables `(x, z)` of `θ(x, z)` to `x` (through `e`) and the `i`-th of
`l` new variables. -/
@[expose] def embArg {N P l : ℕ} (e : Fin N → Fin P) (i : Fin l) : Fin (N + 1) → Fin (P + l) :=
  Fin.lastCases (Fin.natAdd P i) (fun j => Fin.castAdd l (e j))

theorem append_comp_embArg {α : Type*} {N P l : ℕ} (e : Fin N → Fin P) (i : Fin l)
    (y : Fin P → α) (ys : Fin l → α) :
    Fin.append y ys ∘ embArg e i = Fin.snoc (y ∘ e) (ys i) := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [embArg]

section Theta

variable (z0 : L.Term Empty)

/-- The formula `z = π(z₀)` of `L_TΓ^♭`, for `π` of `L_TK`. -/
@[expose] def piRel {nv : ℕ} (z z₀ : Fin nv) : FForm L nv 0 :=
  FForm.disj
    (FForm.conj (.K (.varV z₀))
      (FForm.exG (FForm.conj (.equal (.ac (.pi (.varG 0))) (.varV z₀))
        (.equal (.varV z) (.pi (.varG 0))))))
    (FForm.conj (FForm.neg (.K (.varV z₀))) (.equal (.varV z) (FTerm.ofTermV z0 Empty.elim)))

/-- The formula `z = s(z₀)` for a unary symbol `s` of `L_TK` beyond `L_T`. -/
@[expose] def unaryRel {nv : ℕ} : {n : ℕ} → TKFunctions n → Fin nv → Fin nv → FForm L nv 0
  | _, .vv, z, z₀ => .equal (.varV z) (.ac (.pi (.vv (.varV z₀))))
  | _, .ac, z, z₀ => .equal (.varV z) (.ac (.varV z₀))
  | _, .π, z, z₀ => piRel z0 z z₀
  | _, .exp, z, z₀ => .equal (.varV z) (.expV (.varV z₀))
  | _, .log, z, z₀ => .equal (.varV z) (.logV (.varV z₀))

/-- `thetaT t`: the formula `z = t(x)` of `L_TΓ^♭`, in the variables `x` and the last
variable `z`. -/
@[expose] noncomputable def thetaT {N : ℕ} : (LTK L).Term (Fin N) → FForm L (N + 1) 0
  | .var i => .equal (.varV (Fin.last N)) (.varV i.castSucc)
  | .func (Sum.inl f) ts => FForm.exVs _ (FForm.conj
      (FForm.allOf (List.ofFn fun i => (thetaT (ts i)).rename (embArg Fin.castSucc i) id))
      (.equal (.varV (Fin.castAdd _ (Fin.last N))) (.funV f fun i => .varV (Fin.natAdd (N + 1) i))))
  | .func (Sum.inr s) ts => FForm.exV (FForm.conj
      ((thetaT (ts (Fin.cast s.arity_eq.symm 0))).rename (liftFin Fin.castSucc) id)
      (unaryRel z0 s (Fin.last N).castSucc (Fin.last (N + 1))))

/-- The atomic formula `R(z)` on the last `l` variables. -/
@[expose] def atomR {P l : ℕ} : (LTK L).Relations l → FForm L (P + l) 0
  | Sum.inl R => .relV R (fun i => .varV (Fin.natAdd P i))
  | Sum.inr r => .K (.varV (Fin.natAdd P (Fin.cast r.arity_eq.symm 0)))

/-- The variables of a bounded formula, as the variables of a sorted formula. -/
@[expose] def bvar (k n : ℕ) : Fin k ⊕ Fin n → Fin (k + n) :=
  Sum.elim (Fin.castAdd n) (Fin.natAdd k)

/-- The translation of an `L_TK`-formula into `L_TΓ^♭`; the bound variables become the last
`VF`-variables. -/
@[expose] noncomputable def toFlat {k : ℕ} : {n : ℕ} → (LTK L).BoundedFormula (Fin k) n →
    FForm L (k + n) 0
  | _, .falsum => .falsum
  | n, .equal t₁ t₂ => FForm.exV (FForm.conj (thetaT z0 (t₁.relabel (bvar k n)))
      (thetaT z0 (t₂.relabel (bvar k n))))
  | n, .rel R ts => FForm.exVs _ (FForm.conj
      (FForm.allOf (List.ofFn fun i =>
        (thetaT z0 ((ts i).relabel (bvar k n))).rename (embArg id i) id))
      (atomR R))
  | _, .imp φ ψ => .imp (toFlat φ) (toFlat ψ)
  | n, .all φ => .allV (toFlat (k := k) (n := n + 1) φ)

end Theta

/-! ### The translation is faithful in models of `TKVF` -/

variable {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

variable (D : TKVFModel hT hexp M)

theorem realize_ofTermV {nv ng : ℕ} {β : Type*} (t : L.Term β) (ts : β → FTerm L nv ng .vf)
    (xv : Fin nv → M) (xg : Fin ng → M) :
    letI := D.toLTKStructure
    (FTerm.ofTermV t ts).realize xv xg = t.realize (fun b => (ts b).realize xv xg) := by
  let _ := D.toLTKStructure
  induction t with
  | var b => rfl
  | func f us ih =>
    show funMap (L := LTK L) (Sum.inl f) (fun i => (FTerm.ofTermV (us i) ts).realize xv xg) = _
    simp only [ih]
    rfl

theorem realize_unaryRel {nv : ℕ} {n : ℕ} (s : tkExtra.Functions n) (z z₀ : Fin nv) (xv : Fin nv → M) :
    letI := D.toLTKStructure
    (unaryRel hT.terms.zero s z z₀).Realize xv Fin.elim0 ↔
      xv z = funMap (L := LTK L) (Sum.inr s) (fun _ => xv z₀) := by
  letI := D.toLTKStructure
  cases s with
  | vv =>
    show xv z = D.ac (D.π (D.vv (xv z₀))) ↔ xv z = D.vv (xv z₀)
    rw [D.toSignedValuedData.ac_π_vv]
  | ac => exact Iff.rfl
  | exp => exact Iff.rfl
  | log => exact Iff.rfl
  | π =>
    show (piRel hT.terms.zero z z₀).Realize xv Fin.elim0 ↔ xv z = D.π (xv z₀)
    simp only [piRel, FForm.realize_disj, FForm.realize_conj, FForm.realize_exG,
      FForm.realize_neg]
    show ((xv z₀ ∈ D.K ∧ ∃ γ, γ ∈ D.K ∧
        D.ac (D.π ((Fin.snoc (Fin.elim0 : Fin 0 → M) γ : Fin 1 → M) 0)) = xv z₀ ∧
        xv z = D.π ((Fin.snoc (Fin.elim0 : Fin 0 → M) γ : Fin 1 → M) 0)) ∨
        (xv z₀ ∉ D.K ∧ xv z = (FTerm.ofTermV hT.terms.zero Empty.elim).realize xv Fin.elim0)) ↔ _
    rw [realize_ofTermV, show (fun b : Empty => (Empty.elim b : FTerm L nv 0 .vf).realize xv
      Fin.elim0) = Empty.elim from funext fun b => b.elim, D.interprets_terms.zero]
    simp only [Fin.snoc_zero]
    by_cases hK : xv z₀ ∈ D.K
    · constructor
      · rintro (⟨-, γ, hγ, hac, hz⟩ | ⟨h, -⟩)
        · rw [hz, ← hac, D.toSignedValuedData.ac_π_of_mem hγ]
        · exact absurd hK h
      · intro hz
        exact Or.inl ⟨hK, xv z₀, hK, D.toSignedValuedData.ac_π_of_mem hK, hz⟩
    · rw [D.π_of_not_mem _ hK]
      constructor
      · rintro (⟨h, -⟩ | ⟨-, hz⟩)
        · exact absurd h hK
        · exact hz
      · intro hz
        exact Or.inr ⟨hK, hz⟩

theorem thetaT_spec {N : ℕ} (t : (LTK L).Term (Fin N)) (x : Fin N → M) (z : M) :
    letI := D.toLTKStructure
    (thetaT hT.terms.zero t).Realize (Fin.snoc x z) Fin.elim0 ↔ z = t.realize x := by
  let _ := D.toLTKStructure
  induction t generalizing z with
  | var i =>
    show (Fin.snoc x z : Fin (N + 1) → M) (Fin.last N) =
      (Fin.snoc x z : Fin (N + 1) → M) i.castSucc ↔ z = x i
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
  | func f ts ih =>
    rcases f with f | s
    · show (FForm.exVs _ _).Realize _ _ ↔ _
      rw [FForm.realize_exVs]
      simp only [FForm.realize_conj, FForm.realize_allOf, List.forall_mem_ofFn_iff,
        FForm.realize_rename, append_comp_embArg, Function.comp_id, Fin.snoc_comp_castSucc, ih]
      show (∃ ys : Fin _ → M, (∀ i, ys i = (ts i).realize x) ∧
        Fin.append (Fin.snoc x z) ys (Fin.castAdd _ (Fin.last N)) =
          funMap (L := LTK L) (Sum.inl f) (fun i => Fin.append (Fin.snoc x z) ys
            (Fin.natAdd (N + 1) i))) ↔ z = funMap (L := LTK L) (Sum.inl f) _
      simp only [Fin.append_left, Fin.append_right, Fin.snoc_last]
      constructor
      · rintro ⟨ys, hys, hz⟩
        rw [hz]
        congr 1
        exact funext hys
      · intro hz
        exact ⟨fun i => (ts i).realize x, fun i => rfl, hz⟩
    · have hs := s.arity_eq
      subst hs
      show (FForm.exV _).Realize _ _ ↔ _
      rw [FForm.realize_exV]
      simp only [FForm.realize_conj, FForm.realize_rename, snoc_comp_liftFin,
        Fin.snoc_comp_castSucc, Function.comp_id, ih, D.realize_unaryRel]
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      constructor
      · rintro ⟨y, hy, hz⟩
        rw [hz, hy]
        show funMap (L := LTK L) (Sum.inr s) (fun _ => (ts 0).realize x) = _
        congr 1
        funext i
        rw [Fin.fin_one_eq_zero i]
      · intro hz
        refine ⟨(ts 0).realize x, rfl, ?_⟩
        rw [hz]
        show funMap (L := LTK L) (Sum.inr s) _ = funMap (L := LTK L) (Sum.inr s) _
        congr 1
        funext i
        rw [Fin.fin_one_eq_zero i]

theorem append_comp_bvar {α : Type*} {k n : ℕ} (xs : Fin k → α) (ys : Fin n → α) :
    Fin.append xs ys ∘ bvar k n = Sum.elim xs ys := by
  funext z
  rcases z with i | j <;> simp [bvar]

theorem realize_atomR {P l : ℕ} (R : (LTK L).Relations l) (y : Fin P → M) (ys : Fin l → M) :
    letI := D.toLTKStructure
    (atomR (P := P) R).Realize (Fin.append y ys) Fin.elim0 ↔ RelMap R ys := by
  letI := D.toLTKStructure
  rcases R with R | r
  · show RelMap (L := LTK L) (Sum.inl R) (fun i => Fin.append y ys (Fin.natAdd P i)) ↔ _
    simp only [Fin.append_right]
  · have hr := r.arity_eq
    subst hr
    cases r
    show Fin.append y ys (Fin.natAdd P 0) ∈ D.K ↔ ys 0 ∈ D.K
    rw [Fin.append_right]

/-- The translation `toFlat` is faithful in the model `M^♭`. -/
theorem toFlat_spec {k : ℕ} : ∀ {n : ℕ} (φ : (LTK L).BoundedFormula (Fin k) n) (xs : Fin k → M)
    (ys : Fin n → M),
    letI := D.toLTKStructure
    (toFlat hT.terms.zero φ).Realize (Fin.append xs ys) Fin.elim0 ↔ φ.Realize xs ys := by
  letI := D.toLTKStructure
  intro n φ
  induction φ with
  | falsum => intro xs ys; exact Iff.rfl
  | equal t₁ t₂ =>
    intro xs ys
    show (FForm.exV _).Realize _ _ ↔ _
    rw [FForm.realize_exV]
    simp only [FForm.realize_conj, D.thetaT_spec, Term.realize_relabel, append_comp_bvar]
    constructor
    · rintro ⟨z, h₁, h₂⟩
      exact h₁.symm.trans h₂
    · intro h
      exact ⟨_, rfl, h⟩
  | rel R ts =>
    intro xs ys
    show (FForm.exVs _ _).Realize _ _ ↔ _
    rw [FForm.realize_exVs]
    simp only [FForm.realize_conj, FForm.realize_allOf, List.forall_mem_ofFn_iff,
      FForm.realize_rename, append_comp_embArg, Function.comp_id, D.thetaT_spec,
      Term.realize_relabel, append_comp_bvar, D.realize_atomR]
    constructor
    · rintro ⟨zs, hzs, hR⟩
      rw [show zs = fun i => (ts i).realize (Sum.elim xs ys) from funext hzs] at hR
      exact hR
    · intro h
      exact ⟨fun i => (ts i).realize (Sum.elim xs ys), fun i => rfl, h⟩
  | imp φ ψ ih₁ ih₂ =>
    intro xs ys
    show (_ → _) ↔ (_ → _)
    rw [ih₁, ih₂]
  | all φ ih =>
    intro xs ys
    show (∀ y, _) ↔ (∀ y, _)
    refine forall_congr' fun y => ?_
    rw [← Fin.append_snoc]
    exact ih xs (Fin.snoc ys y)

/-- **Remark 2.14**: in a model of `TKVF`, a subset of `K^m` defined by an `L_TK`-formula with
parameters `a` from `VF` is `L_exp(K)`-definable in `K` (with parameters from `K`). Assumes the
cited hypotheses of Proposition 2.9. -/
theorem remark_2_14 (hMS : MarkerSteinhornTame.{u, u, u} T hT.terms) (hA : TheoremA hT hexp)
    (h58 : Prop58b hT hexp) (h328 : Lemma328 hT hexp) (hcell : CellCover T hT.terms)
    {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    {m p : ℕ} (φ : (LTK L).Formula (Fin m ⊕ Fin p)) (a : Fin p → M) :
    D.EDef (D.tkSet φ a) := by
  letI := D.toLTKStructure
  let φ' : (LTK L).Formula (Fin (m + p)) := φ.relabel (bvar m p)
  have h := D.prop_2_9 hMS hA h58 h328 hcell hTc hres hval (pv := p) (pg := 0)
    (toFlat (k := m + p) (n := 0) hT.terms.zero φ') a Fin.elim0 (fun j => j.elim0)
  convert h using 2
  ext X
  show φ.Realize (Sum.elim (fun i => (X i : M)) a) ↔
    (toFlat (k := m + p) (n := 0) hT.terms.zero φ').Realize
      (Fin.append (m := m) (n := p) (fun i => (X i : M)) a : Fin (m + p) → M) Fin.elim0
  have h1 := D.toFlat_spec φ' (Fin.append (m := m) (n := p) (fun i => (X i : M)) a : Fin (m + p) → M) Fin.elim0
  have h2 : (Fin.append (Fin.append (m := m) (n := p) (fun i => (X i : M)) a : Fin (m + p) → M) (Fin.elim0 : Fin 0 → M)) =
      Fin.append (fun i : Fin m => (X i : M)) a := by
    rw [Fin.append_elim0]
    rfl
  rw [h2] at h1
  rw [h1, Subsingleton.elim (Fin.elim0 : Fin 0 → M) default]
  show _ ↔ Formula.Realize φ' _
  rw [Formula.realize_relabel, append_comp_bvar]

end TKVFModel

end PseudoExp.Section2
