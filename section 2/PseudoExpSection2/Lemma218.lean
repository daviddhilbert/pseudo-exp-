module

public import PseudoExpSection2.FlatInterpret
public import PseudoExpSection2.KDelta
import all Section2.ConvexLanguage

/-!
# Lemma 2.18: fibers defined by `L_TΓ`-formulas

**Lemma 2.18** (`TKVFModel.lemma_2_18`): for `A ⊆ VF^n` defined by a formula with parameters `c`
there are a map `p : VF^n → KΔ^m`, definable over `c`, and an `L_TΓ`-formula `φ(X, Y, c)` such
that every fiber `p⁻¹(a)` lies in `A` or is disjoint from it, and for `a ∈ p(VF^n)` the fiber
`p⁻¹(a)` is defined by `φ(X, a, c)`.

`L_TΓ`-formulas are the formulas of `L_TΓ^♭` in the symbols of `L_TΓ`: `L_T` on `VF`, `vv` and the
order of `Γ` (`FForm.IsTΓ`). The formulas produced use no operation of the group `Γ`, so they lie in
the smaller fragment where the terms of sort `Γ` are variables and values `vv(t)`.

The proof is the paper's, organized as an induction on terms. A `Part` is a definable map
`p : VF^n → KΔ^m` whose fibers are defined by an `L_TΓ`-formula. A term `t` is represented on a
part if `t(x) = u(x, p(x))` for an `L_T`-term `u` (`Part.RepT`), and a formula `ψ` if
`ψ(x) ↔ χ(x, p(x))` for an `L_TΓ`-formula `χ` (`Part.RepF`). For `ζ` one of `vv`, `ac`, `π`,
`exp`, `log`, the term `ζ(t)` is represented after adding the coordinates `lg(t)`, the indicator
of `t = lg(t)`, and `ζ(t)`: on the fibers of the first two, `ζ(t)` is constant, since `vv`, `ac`
depend only on `rv(t)` and `π`, `exp`, `log` vanish off `K` (`zeta_eq_of_lg_eq`). The fiber
conditions are `L_TΓ`-formulas because `lg(u) = w` is `rv(u) = rv(w)` for `w ∈ KΔ`
(`lg_eq_iff`).
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u

variable {L : Language.{u, u}}

/-! ### The fragment `L_TΓ` -/

/-- `VF`-terms of `L_T`. -/
inductive FTerm.IsTV {nv ng : ℕ} : FTerm L nv ng .vf → Prop
  | varV (i : Fin nv) : IsTV (.varV i)
  | funV {n : ℕ} (f : L.Functions n) (ts : Fin n → FTerm L nv ng .vf) :
      (∀ i, IsTV (ts i)) → IsTV (.funV f ts)

/-- `Γ`-terms of the fragment: variables and values. -/
inductive FTerm.IsTG {nv ng : ℕ} : FTerm L nv ng .g → Prop
  | varG (j : Fin ng) : IsTG (.varG j)
  | vv (t : FTerm L nv ng .vf) : t.IsTV → IsTG (.vv t)

/-- Formulas of `L_TΓ` (in the fragment without the group operations of `Γ`). -/
inductive FForm.IsTΓ : {nv ng : ℕ} → FForm L nv ng → Prop
  | falsum {nv ng : ℕ} : IsTΓ (FForm.falsum (nv := nv) (ng := ng))
  | equalV {nv ng : ℕ} {t t' : FTerm L nv ng .vf} : t.IsTV → t'.IsTV → IsTΓ (.equal t t')
  | equalG {nv ng : ℕ} {t t' : FTerm L nv ng .g} : t.IsTG → t'.IsTG → IsTΓ (.equal t t')
  | relV {nv ng n : ℕ} (R : L.Relations n) {ts : Fin n → FTerm L nv ng .vf} :
      (∀ i, (ts i).IsTV) → IsTΓ (.relV R ts)
  | relG {nv ng n : ℕ} (R : L.Relations n) {ts : Fin n → FTerm L nv ng .g} :
      (∀ i, (ts i).IsTG) → IsTΓ (.relG R ts)
  | imp {nv ng : ℕ} {φ ψ : FForm L nv ng} : IsTΓ φ → IsTΓ ψ → IsTΓ (.imp φ ψ)
  | allV {nv ng : ℕ} {φ : FForm L (nv + 1) ng} : IsTΓ φ → IsTΓ (.allV φ)
  | allG {nv ng : ℕ} {φ : FForm L nv (ng + 1)} : IsTΓ φ → IsTΓ (.allG φ)

namespace FTerm

theorem IsTV.rename {nv ng nv' ng' : ℕ} (fv : Fin nv → Fin nv') (fg : Fin ng → Fin ng')
    {t : FTerm L nv ng .vf} (h : t.IsTV) : (t.rename fv fg).IsTV := by
  induction h with
  | varV i => exact .varV _
  | funV f ts _ ih => exact .funV f _ ih

theorem IsTG.rename {nv ng nv' ng' : ℕ} (fv : Fin nv → Fin nv') (fg : Fin ng → Fin ng')
    {t : FTerm L nv ng .g} (h : t.IsTG) : (t.rename fv fg).IsTG := by
  cases h with
  | varG j => exact .varG _
  | vv t ht => exact .vv _ (ht.rename fv fg)

theorem IsTV.ofTermV {nv ng : ℕ} {β : Type*} (t : L.Term β) (ts : β → FTerm L nv ng .vf)
    (h : ∀ b, (ts b).IsTV) : (FTerm.ofTermV t ts).IsTV := by
  induction t with
  | var b => exact h b
  | func f us ih => exact .funV f _ ih

end FTerm

namespace FForm

theorem IsTΓ.rename : ∀ {nv ng nv' ng' : ℕ} {φ : FForm L nv ng} (fv : Fin nv → Fin nv')
    (fg : Fin ng → Fin ng'), φ.IsTΓ → (φ.rename fv fg).IsTΓ
  | _, _, _, _, _, _, _, .falsum => .falsum
  | _, _, _, _, _, fv, fg, .equalV h h' => .equalV (h.rename fv fg) (h'.rename fv fg)
  | _, _, _, _, _, fv, fg, .equalG h h' => .equalG (h.rename fv fg) (h'.rename fv fg)
  | _, _, _, _, _, fv, fg, .relV R h => .relV R (fun i => (h i).rename fv fg)
  | _, _, _, _, _, fv, fg, .relG R h => .relG R (fun i => (h i).rename fv fg)
  | _, _, _, _, _, fv, fg, .imp h h' => .imp (h.rename fv fg) (h'.rename fv fg)
  | _, _, _, _, _, fv, fg, .allV h => .allV (h.rename (liftFin fv) fg)
  | _, _, _, _, _, fv, fg, .allG h => .allG (h.rename fv (liftFin fg))

variable {nv ng : ℕ}

theorem IsTΓ.neg {φ : FForm L nv ng} (h : φ.IsTΓ) : φ.neg.IsTΓ := .imp h .falsum

theorem IsTΓ.conj {φ ψ : FForm L nv ng} (h : φ.IsTΓ) (h' : ψ.IsTΓ) : (φ.conj ψ).IsTΓ :=
  (IsTΓ.imp h h'.neg).neg

theorem IsTΓ.disj {φ ψ : FForm L nv ng} (h : φ.IsTΓ) (h' : ψ.IsTΓ) : (φ.disj ψ).IsTΓ :=
  .imp h.neg h'

theorem isTΓ_verum : (FForm.verum : FForm L nv ng).IsTΓ := IsTΓ.falsum.neg

end FForm

/-! ### `lg` and `rv` -/

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] (D : SignedValuedData M)

/-- For `w ∈ KΔ`, `lg(u) = w` exactly when `u` and `w` have the same `rv`. -/
theorem lg_eq_iff {w u : M} (hw : w ∈ D.KΔ) :
    D.lg u = w ↔ (u = 0 ∧ w = 0) ∨ (u ≠ 0 ∧ |D.vv (w / u - 1)| < 1) := by
  constructor
  · intro h
    by_cases hu : u = 0
    · exact Or.inl ⟨hu, by rw [← h, hu, D.lg_zero]⟩
    · exact Or.inr ⟨hu, h ▸ D.abs_vv_lg_div_sub_one_lt hu⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hu, h⟩)
    · exact D.lg_zero
    · rw [← D.lg_eq_of_abs_vv_div_sub_one_lt hu h, D.lg_of_mem_KΔ hw]

theorem vv_lg (u : M) : D.vv (D.lg u) = D.vv u := by
  by_cases hu : u = 0
  · rw [hu, D.lg_zero]
  have h := D.abs_vv_lg_div_sub_one_lt hu
  have e : D.lg u = u * (1 + (D.lg u / u - 1)) := by field_simp; ring
  rw [e, D.vv_mul, D.vv_one_add h, mul_one]

theorem ac_lg (u : M) : D.ac (D.lg u) = D.ac u := by
  by_cases hu : u = 0
  · rw [hu, D.lg_zero]
  have h := D.abs_vv_lg_div_sub_one_lt hu
  have e : D.lg u = u * (1 + (D.lg u / u - 1)) := by field_simp; ring
  rw [e, D.ac_mul, D.ac_one_add h, mul_one]

theorem K_subset_KΔ : (D.K : Set M) ⊆ D.KΔ := fun k hk =>
  ⟨k, hk, 1, D.K.one_mem, by rw [D.π_one, mul_one]⟩

theorem not_mem_K_of_ne_lg {u : M} (h : u ≠ D.lg u) : u ∉ D.K := fun hK =>
  h (D.lg_of_mem_KΔ (D.K_subset_KΔ hK)).symm

end SignedValuedData

/-! ### `ζ(t)` on the fibers of `lg(t)` and of the indicator of `t = lg(t)` -/

variable {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

variable (D : TKVFModel hT hexp M)

/-- `vv`, `ac`, `π`, `exp`, `log` are constant on the sets where `lg` and the indicator of
`u = lg(u)` are constant. -/
theorem zeta_eq_of_lg_eq (s : TKFunctions 1) {u u' : M} (hl : D.lg u = D.lg u')
    (he : u = D.lg u ↔ u' = D.lg u') :
    letI := D.toLTKStructure
    tkFun L s u = tkFun L s u' := by
  letI := D.toLTKStructure
  by_cases h : u = D.lg u
  · have h' := he.mp h
    rw [h, h', hl]
  · have h' : u' ≠ D.lg u' := fun h'' => h (he.mpr h'')
    have hK := D.toSignedValuedData.not_mem_K_of_ne_lg h
    have hK' := D.toSignedValuedData.not_mem_K_of_ne_lg h'
    cases s with
    | vv =>
      show D.vv u = D.vv u'
      rw [← D.toSignedValuedData.vv_lg u, hl, D.toSignedValuedData.vv_lg]
    | ac =>
      show D.ac u = D.ac u'
      rw [← D.toSignedValuedData.ac_lg u, hl, D.toSignedValuedData.ac_lg]
    | π =>
      show D.π u = D.π u'
      rw [D.π_of_not_mem _ hK, D.π_of_not_mem _ hK']
    | exp =>
      show D.exp u = D.exp u'
      rw [D.exp_of_not_mem _ hK, D.exp_of_not_mem _ hK']
    | log =>
      show D.log u = D.log u'
      rw [D.log_of_not_mem _ hK, D.log_of_not_mem _ hK']

theorem tkFun_mem_KΔ (s : TKFunctions 1) (u : M) :
    letI := D.toLTKStructure
    tkFun L s u ∈ D.KΔ := by
  letI := D.toLTKStructure
  have hK : ∀ v, v ∈ D.K → v ∈ D.KΔ := fun v hv => D.toSignedValuedData.K_subset_KΔ hv
  cases s with
  | vv =>
    show D.vv u ∈ D.KΔ
    by_cases hu : u = 0
    · rw [hu, D.vv_zero]; exact hK _ D.K.zero_mem
    · exact hK _ (D.vv_mem u hu)
  | ac =>
    show D.ac u ∈ D.KΔ
    by_cases hu : u = 0
    · rw [hu, D.ac_zero]; exact hK _ D.K.zero_mem
    · exact hK _ (D.ac_mem u hu)
  | π =>
    show D.π u ∈ D.KΔ
    by_cases hu : u ∈ D.K
    · exact ⟨1, D.K.one_mem, u, hu, by rw [one_mul]⟩
    · rw [D.π_of_not_mem _ hu]; exact hK _ D.K.zero_mem
  | exp => exact hK _ (D.exp_mem_K u)
  | log => exact hK _ (D.log_mem_K u)

end TKVFModel

/-! ### Variable layouts -/

/-- The position of `x` in the variables `(x, y, c)`. -/
@[expose] def posX (n m q : ℕ) : Fin n → Fin (n + m + q) := fun i => Fin.castAdd q (Fin.castAdd m i)
/-- The position of `y` in the variables `(x, y, c)`. -/
@[expose] def posY (n m q : ℕ) : Fin m → Fin (n + m + q) := fun j => Fin.castAdd q (Fin.natAdd n j)
/-- The position of `c` in the variables `(x, y, c)`. -/
@[expose] def posC (n m q : ℕ) : Fin q → Fin (n + m + q) := fun k => Fin.natAdd (n + m) k
/-- The variables `(x, y, c)`, as a sum. -/
@[expose] def posS (n m q : ℕ) : (Fin n ⊕ Fin m) ⊕ Fin q → Fin (n + m + q) :=
  Sum.elim (Sum.elim (posX n m q) (posY n m q)) (posC n m q)

/-- A map of variables `(x, y, c) ↦ (fx x, fy y, fc c)`. -/
@[expose] def layout {n m q N : ℕ} (fx : Fin n → Fin N) (fy : Fin m → Fin N) (fc : Fin q → Fin N) :
    Fin (n + m + q) → Fin N :=
  Fin.append (Fin.append fx fy) fc

/-- Rename the middle block of variables of a sum. -/
@[expose] def smap {n q m m' : ℕ} (g : Fin m → Fin m') :
    (Fin n ⊕ Fin m) ⊕ Fin q → (Fin n ⊕ Fin m') ⊕ Fin q :=
  Sum.map (Sum.map id g) id

section Layout

variable {α : Type*} {n m q : ℕ}

theorem comp_append {N k l : ℕ} (v : Fin N → α) (a : Fin k → Fin N) (b : Fin l → Fin N) :
    v ∘ Fin.append a b = Fin.append (v ∘ a) (v ∘ b) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem comp_layout {N : ℕ} (v : Fin N → α) (fx : Fin n → Fin N) (fy : Fin m → Fin N)
    (fc : Fin q → Fin N) :
    v ∘ layout fx fy fc = Fin.append (Fin.append (v ∘ fx) (v ∘ fy)) (v ∘ fc) := by
  simp only [layout, comp_append]

theorem vec_posX (x : Fin n → α) (y : Fin m → α) (c : Fin q → α) :
    Fin.append (Fin.append x y) c ∘ posX n m q = x := by
  funext i; simp [posX]

theorem vec_posY (x : Fin n → α) (y : Fin m → α) (c : Fin q → α) :
    Fin.append (Fin.append x y) c ∘ posY n m q = y := by
  funext i; simp [posY]

theorem vec_posC (x : Fin n → α) (y : Fin m → α) (c : Fin q → α) :
    Fin.append (Fin.append x y) c ∘ posC n m q = c := by
  funext i; simp [posC]

theorem vec_posS (x : Fin n → α) (y : Fin m → α) (c : Fin q → α) :
    Fin.append (Fin.append x y) c ∘ posS n m q = Sum.elim (Sum.elim x y) c := by
  funext z
  rcases z with (i | j) | k <;> simp [posS, posX, posY, posC]

theorem sum_comp_smap {m' : ℕ} (g : Fin m → Fin m') (x : Fin n → α) (y : Fin m' → α)
    (c : Fin q → α) :
    Sum.elim (Sum.elim x y) c ∘ smap g = Sum.elim (Sum.elim x (y ∘ g)) c := by
  funext z
  rcases z with (i | j) | k <;> rfl

theorem snoc_eq_snoc_iff {k : ℕ} {a a' : Fin k → α} {b b' : α} :
    (Fin.snoc a b : Fin (k + 1) → α) = Fin.snoc a' b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := congrArg (fun f => f ∘ Fin.castSucc) h
      simpa only [Fin.snoc_comp_castSucc] using this
    · have := congrFun h (Fin.last k)
      simpa only [Fin.snoc_last] using this
  · rintro ⟨rfl, rfl⟩
    rfl

theorem eq_snoc_iff {k : ℕ} {y : Fin (k + 1) → α} {a : Fin k → α} {b : α} :
    y = Fin.snoc a b ↔ y ∘ Fin.castSucc = a ∧ y (Fin.last k) = b := by
  conv_lhs => rw [← Fin.snoc_init_self y]
  rw [snoc_eq_snoc_iff]
  rfl

end Layout

/-! ### Parts -/

namespace TKVFModel

variable (D : TKVFModel hT hexp M)

/-- A definable map `p : VF^n → KΔ^m` (its graph defined by `Ψ`, with the parameters `c`) whose
fibers are defined by the `L_TΓ`-formula `φ(x, p(x), c)`. -/
structure Part (n : ℕ) {q : ℕ} (c : Fin q → M) where
  m : ℕ
  p : (Fin n → M) → Fin m → M
  φ : FForm L (n + m + q) 0
  Ψ : (LTK L).Formula ((Fin n ⊕ Fin m) ⊕ Fin q)
  isTΓ : φ.IsTΓ
  mem : ∀ x j, p x j ∈ D.KΔ
  graph : ∀ x y, (letI := D.toLTKStructure; Ψ.Realize (Sum.elim (Sum.elim x y) c)) ↔ y = p x
  fib : ∀ x x', (letI := D.toLTKStructure
    φ.Realize (Fin.append (Fin.append x' (p x)) c) Fin.elim0) ↔ p x' = p x

variable {D} {n q : ℕ} {c : Fin q → M}

/-- A term is an `L_T`-term in `x`, `p(x)` and `c` on the part. -/
@[expose] def Part.RepT (P : D.Part n c) (t : (LTK L).Term (Fin n ⊕ Fin q)) : Prop :=
  ∃ w : L.Term ((Fin n ⊕ Fin P.m) ⊕ Fin q), ∀ x,
    (letI := D.toLTKStructure; t.realize (Sum.elim x c)) =
      w.realize (Sum.elim (Sum.elim x (P.p x)) c)

/-- A formula is an `L_TΓ`-formula in `x`, `p(x)` and `c` on the part. -/
@[expose] def Part.RepF (P : D.Part n c) (ψ : (LTK L).Formula (Fin n ⊕ Fin q)) : Prop :=
  ∃ χ : FForm L (n + P.m + q) 0, χ.IsTΓ ∧ ∀ x,
    (letI := D.toLTKStructure; ψ.Realize (Sum.elim x c)) ↔
      (letI := D.toLTKStructure; χ.Realize (Fin.append (Fin.append x (P.p x)) c) Fin.elim0)

/-- `P'` refines `P`: what is represented on `P` is represented on `P'`. -/
@[expose] def Part.Ext (P P' : D.Part n c) : Prop :=
  (∀ t, P.RepT t → P'.RepT t) ∧ (∀ ψ, P.RepF ψ → P'.RepF ψ)

theorem Part.Ext.refl (P : D.Part n c) : P.Ext P := ⟨fun _ h => h, fun _ h => h⟩

theorem Part.Ext.trans {P P' P'' : D.Part n c} (h : P.Ext P') (h' : P'.Ext P'') : P.Ext P'' :=
  ⟨fun t ht => h'.1 t (h.1 t ht), fun ψ hψ => h'.2 ψ (h.2 ψ hψ)⟩

variable (D n c) in
/-- The part with no coordinates. -/
noncomputable def Part.triv : D.Part n c where
  m := 0
  p _ := Fin.elim0
  φ := FForm.verum
  Ψ := ⊤
  isTΓ := FForm.isTΓ_verum
  mem _ j := j.elim0
  graph x y := ⟨fun _ => Subsingleton.elim _ _, fun _ => by simp⟩
  fib x x' := ⟨fun _ => Subsingleton.elim _ _, fun _ h => h⟩

/-- A function of `x` whose graph is defined by an `L_TK`-formula with the parameters `c`. -/
@[expose] def GraphF (g : (Fin n → M) → M) (Γ : (LTK L).Formula ((Fin n ⊕ Fin 1) ⊕ Fin q)) :
    Prop :=
  ∀ x z, (letI := D.toLTKStructure; Γ.Realize (Sum.elim (Sum.elim x ![z]) c)) ↔ z = g x

/-- Add a coordinate `g`, whose fibers over those of `P` are defined by the `L_TΓ`-formula `χ`. -/
@[reducible] noncomputable def Part.snoc (P : D.Part n c) (g : (Fin n → M) → M) (hmem : ∀ x, g x ∈ D.KΔ)
    (Γ : (LTK L).Formula ((Fin n ⊕ Fin 1) ⊕ Fin q)) (hΓ : GraphF (D := D) (c := c) g Γ)
    (χ : FForm L (n + (P.m + 1) + q) 0) (hχ : χ.IsTΓ)
    (hχs : ∀ x x', P.p x' = P.p x → ((letI := D.toLTKStructure
      χ.Realize (Fin.append (Fin.append x' (Fin.snoc (P.p x) (g x))) c) Fin.elim0) ↔
        g x' = g x)) :
    D.Part n c where
  m := P.m + 1
  p x := Fin.snoc (P.p x) (g x)
  φ := FForm.conj (P.φ.rename (layout (posX n (P.m + 1) q) (posY n (P.m + 1) q ∘ Fin.castSucc)
    (posC n (P.m + 1) q)) id) χ
  Ψ := P.Ψ.relabel (smap Fin.castSucc) ⊓ Γ.relabel (smap fun _ => Fin.last P.m)
  isTΓ := (P.isTΓ.rename _ _).conj hχ
  mem x j := by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.snoc_last]; exact hmem x
    · rw [Fin.snoc_castSucc]; exact P.mem x j
  graph x y := by
    letI := D.toLTKStructure
    rw [Formula.realize_inf, Formula.realize_relabel, Formula.realize_relabel, sum_comp_smap,
      sum_comp_smap, P.graph, eq_snoc_iff]
    have e : (y ∘ fun _ : Fin 1 => Fin.last P.m) = ![y (Fin.last P.m)] := const_eq_vec _
    rw [e, hΓ]
  fib x x' := by
    letI := D.toLTKStructure
    rw [FForm.realize_conj, FForm.realize_rename, comp_layout, vec_posX, vec_posC,
      ← Function.comp_assoc, vec_posY, Fin.snoc_comp_castSucc, Function.comp_id, P.fib,
      snoc_eq_snoc_iff]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, (hχs x x' h₁).mp h₂⟩,
      fun ⟨h₁, h₂⟩ => ⟨h₁, (hχs x x' h₁).mpr h₂⟩⟩

theorem Part.ext_snoc (P : D.Part n c) (g : (Fin n → M) → M) (hmem : ∀ x, g x ∈ D.KΔ)
    (Γ : (LTK L).Formula ((Fin n ⊕ Fin 1) ⊕ Fin q)) (hΓ : GraphF (D := D) (c := c) g Γ)
    (χ : FForm L (n + (P.m + 1) + q) 0) (hχ : χ.IsTΓ) (hχs) :
    P.Ext (P.snoc g hmem Γ hΓ χ hχ hχs) := by
  refine ⟨fun t ⟨w, hw⟩ => ⟨w.relabel (smap Fin.castSucc), fun x => ?_⟩,
    fun ψ ⟨χ', hχ', hψ⟩ => ⟨χ'.rename (layout (posX n (P.m + 1) q)
      (posY n (P.m + 1) q ∘ Fin.castSucc) (posC n (P.m + 1) q)) id, hχ'.rename _ _,
      fun x => ?_⟩⟩
  · rw [hw x, Term.realize_relabel, sum_comp_smap]
    show _ = w.realize (Sum.elim (Sum.elim x ((Fin.snoc (P.p x) (g x) : Fin (P.m + 1) → M) ∘
      Fin.castSucc)) c)
    rw [Fin.snoc_comp_castSucc]
  · letI := D.toLTKStructure
    rw [hψ x]
    show _ ↔ (χ'.rename _ id).Realize (Fin.append (Fin.append x
      (Fin.snoc (P.p x) (g x) : Fin (P.m + 1) → M)) c) Fin.elim0
    rw [FForm.realize_rename, comp_layout, vec_posX, vec_posC, ← Function.comp_assoc, vec_posY,
      Fin.snoc_comp_castSucc, Function.comp_id]

theorem Part.repT_snoc (P : D.Part n c) (g : (Fin n → M) → M) (hmem : ∀ x, g x ∈ D.KΔ)
    (Γ : (LTK L).Formula ((Fin n ⊕ Fin 1) ⊕ Fin q)) (hΓ : GraphF (D := D) (c := c) g Γ)
    (χ : FForm L (n + (P.m + 1) + q) 0) (hχ : χ.IsTΓ) (hχs)
    (t : (LTK L).Term (Fin n ⊕ Fin q))
    (ht : ∀ x, (letI := D.toLTKStructure; t.realize (Sum.elim x c)) = g x) :
    (P.snoc g hmem Γ hΓ χ hχ hχs).RepT t :=
  ⟨Term.var (Sum.inl (Sum.inr (Fin.last P.m))), fun x => by
    rw [ht x]
    show g x = (Fin.snoc (P.p x) (g x) : Fin (P.m + 1) → M) (Fin.last P.m)
    rw [Fin.snoc_last]⟩

end TKVFModel

/-! ### `L_TΓ`-formulas for the fiber conditions -/

section Helpers

variable (F : OrderedFieldTerms L) {nv ng : ℕ}

/-- `0` as a `VF`-term. -/
@[expose] def zeroV : FTerm L nv ng .vf := FTerm.ofTermV F.zero Empty.elim
/-- `1` as a `VF`-term. -/
@[expose] def oneV : FTerm L nv ng .vf := FTerm.ofTermV F.one Empty.elim
/-- `a · b`. -/
@[expose] def mulV (a b : FTerm L nv ng .vf) : FTerm L nv ng .vf := FTerm.ofTermV F.mul ![a, b]
/-- `a - b`. -/
@[expose] def subV (a b : FTerm L nv ng .vf) : FTerm L nv ng .vf := FTerm.ofTermV F.sub ![a, b]
/-- `a⁻¹`. -/
@[expose] def invV (a : FTerm L nv ng .vf) : FTerm L nv ng .vf := FTerm.ofTermV F.inv ![a]
/-- `a < b` in `Γ`. -/
@[expose] def ltG (a b : FTerm L nv ng .g) : FForm L nv ng :=
  FForm.conj (.relG F.le ![a, b]) (FForm.neg (.equal a b))
/-- `|vv(w)| < 1`, through the order of `Γ`. -/
@[expose] def absLtOneG (w : FTerm L nv ng .vf) : FForm L nv ng :=
  FForm.conj (ltG F (.vv (subV F (zeroV F) (oneV F))) (.vv w)) (ltG F (.vv w) (.vv (oneV F)))
/-- `rv(U) = rv(W)`, which is `lg(U) = W` for `W ∈ KΔ`. -/
@[expose] def rvEqF (U W : FTerm L nv ng .vf) : FForm L nv ng :=
  FForm.disj (FForm.conj (.equal U (zeroV F)) (.equal W (zeroV F)))
    (FForm.conj (FForm.neg (.equal U (zeroV F)))
      (absLtOneG F (subV F (mulV F W (invV F U)) (oneV F))))
/-- `E = 1 ↔ U = W`, in the form `(E = 1 ∧ U = W) ∨ (E ≠ 1 ∧ U ≠ W)`. -/
@[expose] def indF (E U W : FTerm L nv ng .vf) : FForm L nv ng :=
  FForm.disj (FForm.conj (.equal E (oneV F)) (.equal U W))
    (FForm.conj (FForm.neg (.equal E (oneV F))) (FForm.neg (.equal U W)))

theorem isTV_vec2 {a b : FTerm L nv ng .vf} (ha : a.IsTV) (hb : b.IsTV) :
    ∀ i, (![a, b] i).IsTV := by
  intro i; fin_cases i <;> assumption

theorem isTV_zeroV : (zeroV F : FTerm L nv ng .vf).IsTV :=
  FTerm.IsTV.ofTermV _ _ (fun b => b.elim)
theorem isTV_oneV : (oneV F : FTerm L nv ng .vf).IsTV :=
  FTerm.IsTV.ofTermV _ _ (fun b => b.elim)
theorem isTV_mulV {a b : FTerm L nv ng .vf} (ha : a.IsTV) (hb : b.IsTV) : (mulV F a b).IsTV :=
  FTerm.IsTV.ofTermV _ _ (isTV_vec2 ha hb)
theorem isTV_subV {a b : FTerm L nv ng .vf} (ha : a.IsTV) (hb : b.IsTV) : (subV F a b).IsTV :=
  FTerm.IsTV.ofTermV _ _ (isTV_vec2 ha hb)
theorem isTV_invV {a : FTerm L nv ng .vf} (ha : a.IsTV) : (invV F a).IsTV :=
  FTerm.IsTV.ofTermV _ _ (fun i => by fin_cases i; exact ha)

theorem isTΓ_ltG {a b : FTerm L nv ng .g} (ha : a.IsTG) (hb : b.IsTG) : (ltG F a b).IsTΓ :=
  (FForm.IsTΓ.relG F.le (fun i => by fin_cases i <;> assumption)).conj
    (FForm.IsTΓ.equalG ha hb).neg

theorem isTΓ_absLtOneG {w : FTerm L nv ng .vf} (hw : w.IsTV) : (absLtOneG F w).IsTΓ :=
  (isTΓ_ltG F (.vv _ (isTV_subV F (isTV_zeroV F) (isTV_oneV F))) (.vv _ hw)).conj
    (isTΓ_ltG F (.vv _ hw) (.vv _ (isTV_oneV F)))

theorem isTΓ_rvEqF {U W : FTerm L nv ng .vf} (hU : U.IsTV) (hW : W.IsTV) :
    (rvEqF F U W).IsTΓ :=
  ((FForm.IsTΓ.equalV hU (isTV_zeroV F)).conj (FForm.IsTΓ.equalV hW (isTV_zeroV F))).disj
    ((FForm.IsTΓ.equalV hU (isTV_zeroV F)).neg.conj (isTΓ_absLtOneG F
      (isTV_subV F (isTV_mulV F hW (isTV_invV F hU)) (isTV_oneV F))))

theorem isTΓ_indF {E U W : FTerm L nv ng .vf} (hE : E.IsTV) (hU : U.IsTV) (hW : W.IsTV) :
    (indF F E U W).IsTΓ :=
  ((FForm.IsTΓ.equalV hE (isTV_oneV F)).conj (FForm.IsTΓ.equalV hU hW)).disj
    ((FForm.IsTΓ.equalV hE (isTV_oneV F)).neg.conj (FForm.IsTΓ.equalV hU hW).neg)

end Helpers

namespace TKVFModel

variable (D : TKVFModel hT hexp M) {nv ng : ℕ} (xv : Fin nv → M) (xg : Fin ng → M)

theorem realize_zeroV : (letI := D.toLTKStructure
    (zeroV hT.terms : FTerm L nv ng .vf).realize xv xg) = 0 := by
  letI := D.toLTKStructure
  rw [zeroV, realize_ofTermV, show (fun b : Empty => (Empty.elim b : FTerm L nv ng .vf).realize
    (M := M) (L := L) xv xg) = Empty.elim from funext fun b => b.elim]
  exact D.interprets_terms.zero

theorem realize_oneV : (letI := D.toLTKStructure
    (oneV hT.terms : FTerm L nv ng .vf).realize xv xg) = 1 := by
  letI := D.toLTKStructure
  rw [oneV, realize_ofTermV, show (fun b : Empty => (Empty.elim b : FTerm L nv ng .vf).realize
    (M := M) (L := L) xv xg) = Empty.elim from funext fun b => b.elim]
  exact D.interprets_terms.one

theorem realize_mulV (a b : FTerm L nv ng .vf) : (letI := D.toLTKStructure
    (mulV hT.terms a b).realize xv xg) =
      (letI := D.toLTKStructure; a.realize xv xg) * (letI := D.toLTKStructure; b.realize xv xg) := by
  rw [mulV, realize_ofTermV, D.interprets_terms.mul]
  rfl

theorem realize_subV (a b : FTerm L nv ng .vf) : (letI := D.toLTKStructure
    (subV hT.terms a b).realize xv xg) =
      (letI := D.toLTKStructure; a.realize xv xg) - (letI := D.toLTKStructure; b.realize xv xg) := by
  rw [subV, realize_ofTermV, D.interprets_terms.sub]
  rfl

theorem realize_invV (a : FTerm L nv ng .vf) : (letI := D.toLTKStructure
    (invV hT.terms a).realize xv xg) = (letI := D.toLTKStructure; a.realize xv xg)⁻¹ := by
  rw [invV, realize_ofTermV, D.interprets_terms.inv]
  rfl

theorem realize_ltG (a b : FTerm L nv ng .g) : (letI := D.toLTKStructure
    (ltG hT.terms a b).Realize xv xg) ↔
      (letI := D.toLTKStructure; a.realize xv xg) < (letI := D.toLTKStructure; b.realize xv xg) := by
  letI := D.toLTKStructure
  rw [ltG, FForm.realize_conj, FForm.realize_neg, lt_iff_le_and_ne]
  have h := D.interprets_terms.le (fun i => (![a, b] i).realize xv xg)
  exact and_congr h Iff.rfl

theorem realize_absLtOneG (w : FTerm L nv ng .vf) : (letI := D.toLTKStructure
    (absLtOneG hT.terms w).Realize xv xg) ↔
      |D.vv (letI := D.toLTKStructure; w.realize xv xg)| < 1 := by
  letI := D.toLTKStructure
  rw [absLtOneG, FForm.realize_conj, realize_ltG, realize_ltG, abs_lt]
  show D.vv ((subV hT.terms (zeroV hT.terms) (oneV hT.terms)).realize xv xg) < _ ∧
    _ < D.vv ((oneV hT.terms).realize xv xg) ↔ _
  rw [realize_subV, realize_zeroV, realize_oneV, zero_sub, D.vv_neg_one, D.vv_one]
  rfl

theorem realize_rvEqF (U W : FTerm L nv ng .vf) : (letI := D.toLTKStructure
    (rvEqF hT.terms U W).Realize xv xg) ↔
      (letI := D.toLTKStructure; (U.realize xv xg = 0 ∧ W.realize xv xg = 0) ∨
        (U.realize xv xg ≠ 0 ∧ |D.vv (W.realize xv xg / U.realize xv xg - 1)| < 1)) := by
  letI := D.toLTKStructure
  rw [rvEqF, FForm.realize_disj, FForm.realize_conj, FForm.realize_conj, FForm.realize_neg,
    realize_absLtOneG, realize_subV, realize_mulV, realize_invV, realize_oneV, ← div_eq_mul_inv]
  show (U.realize xv xg = (zeroV hT.terms).realize xv xg ∧
    W.realize xv xg = (zeroV hT.terms).realize xv xg ∨
    ¬U.realize xv xg = (zeroV hT.terms).realize xv xg ∧ _) ↔ _
  rw [realize_zeroV]

theorem realize_indF (Ev U W : FTerm L nv ng .vf) : (letI := D.toLTKStructure
    (indF hT.terms Ev U W).Realize xv xg) ↔
      (letI := D.toLTKStructure; (Ev.realize xv xg = 1 ∧ U.realize xv xg = W.realize xv xg) ∨
        (Ev.realize xv xg ≠ 1 ∧ U.realize xv xg ≠ W.realize xv xg)) := by
  letI := D.toLTKStructure
  rw [indF, FForm.realize_disj, FForm.realize_conj, FForm.realize_conj, FForm.realize_neg,
    FForm.realize_neg]
  show (Ev.realize xv xg = (oneV hT.terms).realize xv xg ∧ _ ∨
    ¬Ev.realize xv xg = (oneV hT.terms).realize xv xg ∧ _) ↔ _
  rw [realize_oneV]
  rfl

end TKVFModel

/-! ### Representing terms and formulas -/

namespace TKVFModel

variable {D : TKVFModel hT hexp M} {n q : ℕ} {c : Fin q → M}

/-- `lg(a)` as an `L_TK`-term. -/
@[expose] def lgT {V : Type*} (F : OrderedFieldTerms L) (a : (LTK L).Term V) : (LTK L).Term V :=
  mulT F (appT .π (appT .vv a)) (mulT F (appT .ac a) (invT F (appT .vv a)))

/-- The new coordinate in the graph formula of `Part.snoc`. -/
@[expose] def zT {n q : ℕ} : (LTK L).Term ((Fin n ⊕ Fin 1) ⊕ Fin q) := Term.var (Sum.inl (Sum.inr 0))

/-- A term in `x`, `c` as a term in `x`, `z`, `c`. -/
@[expose] def liftQ {n q : ℕ} (t : (LTK L).Term (Fin n ⊕ Fin q)) :
    (LTK L).Term ((Fin n ⊕ Fin 1) ⊕ Fin q) := t.relabel (Sum.map Sum.inl id)

/-- A formula in `x`, `c` as a formula in `x`, `z`, `c`. -/
@[expose] def liftQF {n q : ℕ} (ψ : (LTK L).Formula (Fin n ⊕ Fin q)) :
    (LTK L).Formula ((Fin n ⊕ Fin 1) ⊕ Fin q) := ψ.relabel (Sum.map Sum.inl id)

theorem comp_map_inl {α : Type*} (x : Fin n → α) (z : Fin 1 → α) (c : Fin q → α) :
    Sum.elim (Sum.elim x z) c ∘ Sum.map Sum.inl id = Sum.elim x c := by
  funext v; rcases v with i | k <;> rfl

theorem realize_liftQ (t : (LTK L).Term (Fin n ⊕ Fin q)) (x : Fin n → M) (z : M) :
    (letI := D.toLTKStructure; (liftQ t).realize (Sum.elim (Sum.elim x ![z]) c)) =
      (letI := D.toLTKStructure; t.realize (Sum.elim x c)) := by
  letI := D.toLTKStructure
  rw [liftQ, Term.realize_relabel, comp_map_inl]

theorem realize_liftQF (ψ : (LTK L).Formula (Fin n ⊕ Fin q)) (x : Fin n → M) (z : M) :
    (letI := D.toLTKStructure; (liftQF ψ).Realize (Sum.elim (Sum.elim x ![z]) c)) ↔
      (letI := D.toLTKStructure; ψ.Realize (Sum.elim x c)) := by
  letI := D.toLTKStructure
  rw [liftQF, Formula.realize_relabel, comp_map_inl]

theorem realize_lgT {V : Type*} (w : V → M) (a : (LTK L).Term V) :
    (letI := D.toLTKStructure; (lgT hT.terms a).realize w) =
      D.lg (letI := D.toLTKStructure; a.realize w) := by
  letI := D.toLTKStructure
  simp only [lgT, realize_mulT D.interprets_terms, realize_invT D.interprets_terms, realize_appT]
  rw [SignedValuedData.lg, div_eq_mul_inv]
  rfl

theorem realize_zT (x : Fin n → M) (z : M) :
    (letI := D.toLTKStructure; (zT : (LTK L).Term ((Fin n ⊕ Fin 1) ⊕ Fin q)).realize
      (Sum.elim (Sum.elim x ![z]) c)) = z := rfl

theorem realize_U {k : ℕ} (P : D.Part n c) (w : L.Term ((Fin n ⊕ Fin P.m) ⊕ Fin q))
    (g : Fin P.m → Fin k) (x : Fin n → M) (y : Fin k → M) :
    (letI := D.toLTKStructure;
      (FTerm.ofTermV w (fun v => (FTerm.varV (posS n k q (smap g v)) :
        FTerm L (n + k + q) 0 .vf))).realize (Fin.append (Fin.append x y) c) Fin.elim0) =
      w.realize (Sum.elim (Sum.elim x (y ∘ g)) c) := by
  rw [realize_ofTermV]
  congr 1
  funext v
  show Fin.append (Fin.append x y) c (posS n k q (smap g v)) = _
  rw [show Fin.append (Fin.append x y) c (posS n k q (smap g v)) =
    (Fin.append (Fin.append x y) c ∘ posS n k q ∘ smap g) v from rfl, ← Function.comp_assoc,
    vec_posS, sum_comp_smap]

theorem isTV_U {k : ℕ} {m : ℕ} (w : L.Term ((Fin n ⊕ Fin m) ⊕ Fin q)) (g : Fin m → Fin k) :
    (FTerm.ofTermV w (fun v => (FTerm.varV (posS n k q (smap g v)) :
      FTerm L (n + k + q) 0 .vf))).IsTV :=
  FTerm.IsTV.ofTermV _ _ (fun _ => .varV _)

theorem graph_ind {α : Type*} [Zero α] [One α] (z : α) (P : Prop) [Decidable P] :
    ((z = 1 ∧ P) ∨ (z = 0 ∧ ¬P)) ↔ z = if P then 1 else 0 := by
  by_cases hP : P <;> simp [hP]

theorem ind_iff {α : Type*} [Zero α] [One α] [NeZero (1 : α)] (P P' : Prop) [Decidable P]
    [Decidable P'] :
    (((if P then (1 : α) else 0) = 1 ∧ P') ∨ ((if P then (1 : α) else 0) ≠ 1 ∧ ¬P')) ↔
      (if P' then (1 : α) else 0) = (if P then 1 else 0) := by
  by_cases hP : P <;> by_cases hP' : P' <;> simp [hP, hP']

theorem ind_eq_iff {α : Type*} [Zero α] [One α] [NeZero (1 : α)] (P P' : Prop) [Decidable P]
    [Decidable P'] :
    (if P' then (1 : α) else 0) = (if P then 1 else 0) ↔ (P' ↔ P) := by
  by_cases hP : P <;> by_cases hP' : P' <;> simp [hP, hP']

/-- The step for `ζ ∈ {vv, ac, π, exp, log}`: after adding the coordinates `lg(t)`, the indicator
of `t = lg(t)` and `ζ(t)`, the term `ζ(t)` is represented. -/
theorem Part.exists_ext_zeta (P : D.Part n c) (ts : Fin 1 → (LTK L).Term (Fin n ⊕ Fin q))
    (ht : P.RepT (ts 0)) (s : tkExtra.Functions 1) :
    ∃ P' : D.Part n c, P.Ext P' ∧ P'.RepT (Term.func (Sum.inr s) ts) := by
  classical
  letI := D.toLTKStructure
  obtain ⟨w, hw⟩ := ht
  let tv : (Fin n → M) → M := fun x => (ts 0).realize (Sum.elim x c)
  have hw' : ∀ x x', P.p x' = P.p x → w.realize (Sum.elim (Sum.elim x' (P.p x)) c) = tv x' :=
    fun x x' h => by rw [← h]; exact (hw x').symm
  -- step 1: `lg(t)`
  let g₁ : (Fin n → M) → M := fun x => D.lg (tv x)
  let Γ₁ : (LTK L).Formula ((Fin n ⊕ Fin 1) ⊕ Fin q) := zT.equal (lgT hT.terms (liftQ (ts 0)))
  have hΓ₁ : GraphF (D := D) (c := c) g₁ Γ₁ := by
    intro x z
    rw [Formula.realize_equal, realize_zT, realize_lgT, realize_liftQ]
  let U₁ : FTerm L (n + (P.m + 1) + q) 0 .vf :=
    FTerm.ofTermV w (fun v => .varV (posS n (P.m + 1) q (smap Fin.castSucc v)))
  let W₁ : FTerm L (n + (P.m + 1) + q) 0 .vf := .varV (posY n (P.m + 1) q (Fin.last P.m))
  have hχ₁ : ∀ x x', P.p x' = P.p x →
      ((rvEqF hT.terms U₁ W₁).Realize (Fin.append (Fin.append x'
        (Fin.snoc (P.p x) (g₁ x) : Fin (P.m + 1) → M)) c) Fin.elim0 ↔ g₁ x' = g₁ x) := by
    intro x x' h
    rw [realize_rvEqF]
    have eU : U₁.realize (Fin.append (Fin.append x'
        (Fin.snoc (P.p x) (g₁ x) : Fin (P.m + 1) → M)) c) Fin.elim0 = tv x' := by
      rw [realize_U, Fin.snoc_comp_castSucc, hw' x x' h]
    have eW : W₁.realize (Fin.append (Fin.append x'
        (Fin.snoc (P.p x) (g₁ x) : Fin (P.m + 1) → M)) c) Fin.elim0 = g₁ x := by
      show (Fin.append (Fin.append x' (Fin.snoc (P.p x) (g₁ x) : Fin (P.m + 1) → M)) c ∘
        posY n (P.m + 1) q) (Fin.last P.m) = g₁ x
      rw [vec_posY, Fin.snoc_last]
    rw [eU, eW]
    exact (D.toSignedValuedData.lg_eq_iff (D.toSignedValuedData.lg_mem_KΔ (tv x))).symm
  let P₁ := P.snoc g₁ (fun x => D.toSignedValuedData.lg_mem_KΔ _) Γ₁ hΓ₁ (rvEqF hT.terms U₁ W₁)
    (isTΓ_rvEqF _ (isTV_U _ _) (.varV _)) hχ₁
  -- step 2: the indicator of `t = lg(t)`
  let g₂ : (Fin n → M) → M := fun x => if tv x = D.lg (tv x) then 1 else 0
  let Γ₂ : (LTK L).Formula ((Fin n ⊕ Fin 1) ⊕ Fin q) :=
    (zT.equal (oneT hT.terms) ⊓ (liftQ (ts 0)).equal (lgT hT.terms (liftQ (ts 0)))) ⊔
      (zT.equal (zeroT hT.terms) ⊓ ∼((liftQ (ts 0)).equal (lgT hT.terms (liftQ (ts 0)))))
  have hΓ₂ : GraphF (D := D) (c := c) g₂ Γ₂ := by
    intro x z
    simp only [Γ₂, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
      Formula.realize_equal, realize_zT, realize_lgT, realize_liftQ,
      realize_oneT D.interprets_terms, realize_zeroT D.interprets_terms, g₂]
    exact graph_ind z _
  have hmem₂ : ∀ x, g₂ x ∈ D.KΔ := by
    intro x
    show (if tv x = D.lg (tv x) then (1 : M) else 0) ∈ D.KΔ
    split_ifs
    · exact D.toSignedValuedData.K_subset_KΔ D.K.one_mem
    · exact D.toSignedValuedData.K_subset_KΔ D.K.zero_mem
  let U₂ : FTerm L (n + (P₁.m + 1) + q) 0 .vf :=
    FTerm.ofTermV w (fun v => .varV (posS n (P₁.m + 1) q (smap (Fin.castSucc ∘ Fin.castSucc) v)))
  let W₂ : FTerm L (n + (P₁.m + 1) + q) 0 .vf :=
    .varV (posY n (P₁.m + 1) q (Fin.castSucc (Fin.last P.m)))
  let E₂ : FTerm L (n + (P₁.m + 1) + q) 0 .vf := .varV (posY n (P₁.m + 1) q (Fin.last P₁.m))
  have hχ₂ : ∀ x x', P₁.p x' = P₁.p x →
      ((indF hT.terms E₂ U₂ W₂).Realize (Fin.append (Fin.append x'
        (Fin.snoc (P₁.p x) (g₂ x) : Fin (P₁.m + 1) → M)) c) Fin.elim0 ↔ g₂ x' = g₂ x) := by
    intro x x' h
    have h' : P.p x' = P.p x ∧ g₁ x' = g₁ x := snoc_eq_snoc_iff.mp h
    rw [realize_indF]
    have eU : U₂.realize (Fin.append (Fin.append x'
        (Fin.snoc (P₁.p x) (g₂ x) : Fin (P₁.m + 1) → M)) c) Fin.elim0 = tv x' := by
      rw [realize_U]
      show w.realize (Sum.elim (Sum.elim x' (((Fin.snoc (Fin.snoc (P.p x) (g₁ x) :
        Fin (P.m + 1) → M) (g₂ x) : Fin (P.m + 1 + 1) → M) ∘ Fin.castSucc) ∘ Fin.castSucc)) c) = _
      rw [Fin.snoc_comp_castSucc, Fin.snoc_comp_castSucc, hw' x x' h'.1]
    have eW : W₂.realize (Fin.append (Fin.append x'
        (Fin.snoc (P₁.p x) (g₂ x) : Fin (P₁.m + 1) → M)) c) Fin.elim0 = g₁ x := by
      show (Fin.append (Fin.append x' (Fin.snoc (P₁.p x) (g₂ x) : Fin (P₁.m + 1) → M)) c ∘
        posY n (P₁.m + 1) q) (Fin.castSucc (Fin.last P.m)) = g₁ x
      rw [vec_posY, Fin.snoc_castSucc]
      show (Fin.snoc (P.p x) (g₁ x) : Fin (P.m + 1) → M) (Fin.last P.m) = g₁ x
      rw [Fin.snoc_last]
    have eE : E₂.realize (Fin.append (Fin.append x'
        (Fin.snoc (P₁.p x) (g₂ x) : Fin (P₁.m + 1) → M)) c) Fin.elim0 = g₂ x := by
      show (Fin.append (Fin.append x' (Fin.snoc (P₁.p x) (g₂ x) : Fin (P₁.m + 1) → M)) c ∘
        posY n (P₁.m + 1) q) (Fin.last P₁.m) = g₂ x
      rw [vec_posY, Fin.snoc_last]
    rw [eU, eW, eE, ← h'.2]
    show (g₂ x = 1 ∧ tv x' = D.lg (tv x') ∨ g₂ x ≠ 1 ∧ tv x' ≠ D.lg (tv x')) ↔ g₂ x' = g₂ x
    exact ind_iff _ _
  let P₂ := P₁.snoc g₂ hmem₂ Γ₂ hΓ₂ (indF hT.terms E₂ U₂ W₂)
    (isTΓ_indF _ (.varV _) (isTV_U _ _) (.varV _)) hχ₂
  -- step 3: `ζ(t)`
  let s' : TKFunctions 1 := s
  let g₃ : (Fin n → M) → M := fun x => tkFun L s' (tv x)
  let Γ₃ : (LTK L).Formula ((Fin n ⊕ Fin 1) ⊕ Fin q) := zT.equal (appT s' (liftQ (ts 0)))
  have hΓ₃ : GraphF (D := D) (c := c) g₃ Γ₃ := by
    intro x z
    rw [Formula.realize_equal, realize_zT, realize_appT, realize_liftQ]
  have hχ₃ : ∀ x x', P₂.p x' = P₂.p x →
      ((FForm.verum : FForm L (n + (P₂.m + 1) + q) 0).Realize (Fin.append (Fin.append x'
        (Fin.snoc (P₂.p x) (g₃ x) : Fin (P₂.m + 1) → M)) c) Fin.elim0 ↔ g₃ x' = g₃ x) := by
    intro x x' h
    obtain ⟨h₁, h₂⟩ := snoc_eq_snoc_iff.mp h
    have hl : g₁ x' = g₁ x := (snoc_eq_snoc_iff.mp h₁).2
    have he : tv x' = D.lg (tv x') ↔ tv x = D.lg (tv x) := (ind_eq_iff (α := M) _ _).mp h₂
    exact ⟨fun _ => D.zeta_eq_of_lg_eq s' hl he, fun _ h => h⟩
  let P₃ := P₂.snoc g₃ (fun x => D.tkFun_mem_KΔ s' _) Γ₃ hΓ₃ FForm.verum FForm.isTΓ_verum hχ₃
  refine ⟨P₃, ((P.ext_snoc _ _ _ _ _ _ _).trans (P₁.ext_snoc _ _ _ _ _ _ _)).trans
    (P₂.ext_snoc _ _ _ _ _ _ _), P₂.repT_snoc _ _ _ _ _ _ _ _ fun x => ?_⟩
  show funMap (L := LTK L) (Sum.inr s) (fun i => (ts i).realize (Sum.elim x c)) =
    funMap (L := LTK L) (tkSym L s') ![tv x]
  congr 1
  funext i
  rw [Fin.fin_one_eq_zero i]
  rfl

theorem Part.exists_ext_repT_list : ∀ {k : ℕ} (ts : Fin k → (LTK L).Term (Fin n ⊕ Fin q)),
    (∀ i (P : D.Part n c), ∃ P', P.Ext P' ∧ P'.RepT (ts i)) →
      ∀ P : D.Part n c, ∃ P', P.Ext P' ∧ ∀ i, P'.RepT (ts i)
  | 0, _, _, P => ⟨P, Part.Ext.refl P, fun i => i.elim0⟩
  | _ + 1, ts, h, P => by
    obtain ⟨P₁, h₁, hr₁⟩ := h 0 P
    obtain ⟨P₂, h₂, hr₂⟩ := exists_ext_repT_list (fun i => ts i.succ) (fun i => h i.succ) P₁
    exact ⟨P₂, h₁.trans h₂, fun i => Fin.cases (h₂.1 _ hr₁) hr₂ i⟩

/-- Every term is represented on a refinement of any part. -/
theorem Part.exists_ext_repT (t : (LTK L).Term (Fin n ⊕ Fin q)) :
    ∀ P : D.Part n c, ∃ P', P.Ext P' ∧ P'.RepT t := by
  induction t with
  | var v =>
    intro P
    refine ⟨P, Part.Ext.refl P, ?_⟩
    rcases v with i | j
    · exact ⟨Term.var (Sum.inl (Sum.inl i)), fun x => rfl⟩
    · exact ⟨Term.var (Sum.inr j), fun x => rfl⟩
  | func f ts ih =>
    intro P
    obtain ⟨P', hP', hr⟩ := exists_ext_repT_list ts ih P
    rcases f with f | s
    · choose w hw using hr
      refine ⟨P', hP', Term.func f w, fun x => ?_⟩
      letI := D.toLTKStructure
      show funMap (L := LTK L) (Sum.inl f) (fun i => (ts i).realize (Sum.elim x c)) =
        funMap f (fun i => (w i).realize _)
      simp only [hw]
      rfl
    · have hs := TKFunctions.arity_eq s
      subst hs
      obtain ⟨P'', hP'', hr''⟩ := P'.exists_ext_zeta ts (hr 0) s
      exact ⟨P'', hP'.trans hP'', hr''⟩

/-- A term with no bound variables, as a term in `x`, `c`. -/
@[expose] def dropB (t : (LTK L).Term ((Fin n ⊕ Fin q) ⊕ Fin 0)) : (LTK L).Term (Fin n ⊕ Fin q) :=
  t.relabel (Sum.elim id Fin.elim0)

theorem realize_dropB (t : (LTK L).Term ((Fin n ⊕ Fin q) ⊕ Fin 0)) (x : Fin n → M)
    (xs : Fin 0 → M) :
    (letI := D.toLTKStructure; t.realize (Sum.elim (Sum.elim x c) xs)) =
      (letI := D.toLTKStructure; (dropB t).realize (Sum.elim x c)) := by
  letI := D.toLTKStructure
  rw [dropB, Term.realize_relabel]
  congr 1
  funext v
  rcases v with v | i
  · rfl
  · exact i.elim0

/-- The `VF`-term of `L_TΓ` for a representing `L_T`-term. -/
@[expose] def Part.UT (P : D.Part n c) (w : L.Term ((Fin n ⊕ Fin P.m) ⊕ Fin q)) :
    FTerm L (n + P.m + q) 0 .vf :=
  FTerm.ofTermV w (fun v => .varV (posS n P.m q v))

theorem Part.realize_UT (P : D.Part n c) (w : L.Term ((Fin n ⊕ Fin P.m) ⊕ Fin q))
    (x : Fin n → M) :
    (letI := D.toLTKStructure; (P.UT w).realize (Fin.append (Fin.append x (P.p x)) c) Fin.elim0) =
      w.realize (Sum.elim (Sum.elim x (P.p x)) c) := by
  have := realize_U (D := D) P w id x (P.p x)
  simp only [smap, Sum.map_id_id, Function.comp_id] at this
  exact this

theorem Part.isTV_UT (P : D.Part n c) (w : L.Term ((Fin n ⊕ Fin P.m) ⊕ Fin q)) :
    (P.UT w).IsTV :=
  FTerm.IsTV.ofTermV _ _ (fun _ => .varV _)

/-- Every quantifier-free formula is represented on a refinement of any part. -/
theorem Part.exists_ext_repF {ψ : (LTK L).Formula (Fin n ⊕ Fin q)} (hψ : ψ.IsQF) :
    ∀ P : D.Part n c, ∃ P', P.Ext P' ∧ P'.RepF ψ := by
  induction hψ with
  | falsum => intro P; exact ⟨P, Part.Ext.refl P, FForm.falsum, .falsum, fun x => Iff.rfl⟩
  | of_isAtomic h =>
    intro P
    cases h with
    | equal t₁ t₂ =>
      obtain ⟨P', hP', hr⟩ := exists_ext_repT_list ![dropB t₁, dropB t₂]
        (fun i => by fin_cases i <;> exact exists_ext_repT _) P
      obtain ⟨w₁, hw₁⟩ := hr 0
      obtain ⟨w₂, hw₂⟩ := hr 1
      refine ⟨P', hP', .equal (P'.UT w₁) (P'.UT w₂), .equalV (P'.isTV_UT _) (P'.isTV_UT _),
        fun x => ?_⟩
      letI := D.toLTKStructure
      show t₁.realize (Sum.elim (Sum.elim x c) default) =
        t₂.realize (Sum.elim (Sum.elim x c) default) ↔ _
      rw [realize_dropB, realize_dropB]
      show _ ↔ (P'.UT w₁).realize _ _ = (P'.UT w₂).realize _ _
      rw [P'.realize_UT, P'.realize_UT]
      exact Iff.of_eq (congrArg₂ _ (hw₁ x) (hw₂ x))
    | rel R ts =>
      rcases R with R | r
      · obtain ⟨P', hP', hr⟩ := exists_ext_repT_list (fun i => dropB (ts i))
          (fun i => exists_ext_repT _) P
        choose w hw using hr
        refine ⟨P', hP', .relV R (fun i => P'.UT (w i)),
          .relV R (fun i => P'.isTV_UT _), fun x => ?_⟩
        letI := D.toLTKStructure
        show RelMap (L := LTK L) (Sum.inl R)
          (fun i => (ts i).realize (Sum.elim (Sum.elim x c) default)) ↔
          RelMap (L := LTK L) (Sum.inl R) (fun i => (P'.UT (w i)).realize _ _)
        simp only [realize_dropB, P'.realize_UT, hw]
      · have hr := TKRelations.arity_eq r
        subst hr
        cases r
        obtain ⟨P', hP', hr⟩ := exists_ext_repT_list
          ![Term.func (tkSym L .ac) ![dropB (ts 0)], dropB (ts 0)]
          (fun i => by fin_cases i <;> exact exists_ext_repT _) P
        obtain ⟨w₁, hw₁⟩ := hr 0
        obtain ⟨w₂, hw₂⟩ := hr 1
        refine ⟨P', hP', .equal (P'.UT w₁) (P'.UT w₂), .equalV (P'.isTV_UT _) (P'.isTV_UT _),
          fun x => ?_⟩
        letI := D.toLTKStructure
        show (ts 0).realize (Sum.elim (Sum.elim x c) default) ∈ D.K ↔
          (P'.UT w₁).realize _ _ = (P'.UT w₂).realize _ _
        rw [P'.realize_UT, P'.realize_UT, realize_dropB, D.toSignedValuedData.mem_K_iff_ac_eq]
        have e₁ := hw₁ x
        have e₂ := hw₂ x
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e₁ e₂
        rw [← e₁, ← e₂]
        rfl
  | imp _ _ ih₁ ih₂ =>
    intro P
    obtain ⟨P₁, e₁, r₁⟩ := ih₁ P
    obtain ⟨P₂, e₂, χ₂, hχ₂, h₂⟩ := ih₂ P₁
    obtain ⟨χ₁, hχ₁, h₁⟩ := e₂.2 _ r₁
    refine ⟨P₂, e₁.trans e₂, .imp χ₁ χ₂, .imp hχ₁ hχ₂, fun x => ?_⟩
    letI := D.toLTKStructure
    exact imp_congr (h₁ x) (h₂ x)

end TKVFModel

/-- A formula with parameters `b` defines a set that is definable over the parameters `b`. -/
theorem definable_formula_params_range {L' : Language} {N : Type*} [L'.Structure N] {n q : ℕ}
    (b : Fin q → N) (θ : L'.Formula (Fin n ⊕ Fin q)) :
    (Set.range b).Definable L' {z | θ.Realize (Sum.elim z b)} := by
  rw [Set.definable_iff_exists_formula_sum]
  refine ⟨θ.relabel (Sum.elim Sum.inr (fun j => Sum.inl ⟨b j, j, rfl⟩)), ?_⟩
  ext z
  simp only [Set.mem_ofPred_eq, Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext w
  rcases w with i | j <;> rfl

/-- A parameter-free formula defines a set that is definable over any set of parameters. -/
theorem definable_formula_noparams_over {L' : Language} {N : Type*} [L'.Structure N] {n : ℕ}
    (A : Set N) (θ : L'.Formula (Fin n)) : A.Definable L' {z | θ.Realize z} := by
  rw [Set.definable_iff_exists_formula_sum]
  refine ⟨θ.relabel Sum.inr, ?_⟩
  ext z
  simp only [Set.mem_ofPred_eq, Formula.realize_relabel, Sum.elim_comp_inr]

/-! ### Lemma 2.18 -/

namespace TKVFModel

/-- **Lemma 2.18**: let `A ⊆ VF^n` be defined by an `L_TK`-formula `ψ(x, c)` with parameters `c`.
There are a map `p : VF^n → KΔ^m`, definable with the parameters `c`, and an `L_TΓ`-formula
`φ(X, Y, c)` such that
* each fiber of `p` lies in `A` or is disjoint from it, and
* for `a = p(x)`, the fiber `p⁻¹(a)` is defined by `φ(X, a, c)`.

Assumes the cited hypotheses of Theorem 2.13 (for quantifier elimination in `TKVF`). -/
theorem lemma_2_18 {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    (D : TKVFModel hT hexp M) {n q : ℕ} (ψ : (LTK L).Formula (Fin n ⊕ Fin q)) (c : Fin q → M) :
    ∃ (m : ℕ) (p : (Fin n → M) → Fin m → M) (φ : FForm L (n + m + q) 0),
      φ.IsTΓ ∧ (∀ x j, p x j ∈ D.KΔ) ∧
      (letI := D.toLTKStructure; (Set.range c).Definable (LTK L)
        {z : Fin (n + m) → M | (fun j => z (Fin.natAdd n j)) = p (fun i => z (Fin.castAdd m i))}) ∧
      (∀ x x', p x' = p x → ((letI := D.toLTKStructure; ψ.Realize (Sum.elim x' c)) ↔
        (letI := D.toLTKStructure; ψ.Realize (Sum.elim x c)))) ∧
      ∀ x x', (letI := D.toLTKStructure;
        φ.Realize (Fin.append (Fin.append x' (p x)) c) Fin.elim0) ↔ p x' = p x := by
  classical
  letI := D.toLTKStructure
  -- quantifier elimination in `TKVF`
  obtain ⟨ψ', hψ', hequiv⟩ : ∃ ψ' : (LTK L).Formula (Fin n ⊕ Fin q), ψ'.IsQF ∧
      ∀ v : Fin n ⊕ Fin q → M, ψ.Realize v ↔ ψ'.Realize v := by
    let e : Fin n ⊕ Fin q ≃ Fin (n + q) := finSumFinEquiv
    obtain ⟨χ, hχ, hent⟩ := eliminatesQuantifiers_TKVF hT hexp hTc hres hval (n + q)
      (ψ.relabel e)
    refine ⟨χ.relabel e.symm, hχ.relabel (fun a => Sum.inl (e.symm a)), fun v => ?_⟩
    have : M ⊨ TKVF hT Texp := D.models_TKVF
    have : Nonempty M := ⟨0⟩
    have h := realizes_iff_of_entails hent (v ∘ e.symm)
    rw [Formula.realize_relabel] at h
    rw [Formula.realize_relabel, ← h, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id]
  -- a part on which `ψ'` is represented
  obtain ⟨P, -, χ, hχ, hrep⟩ := (Part.triv D n c).exists_ext_repF hψ'
  -- the indicator of `A`
  let gA : (Fin n → M) → M := fun x => if ψ'.Realize (Sum.elim x c) then 1 else 0
  let ΓA : (LTK L).Formula ((Fin n ⊕ Fin 1) ⊕ Fin q) :=
    (zT.equal (oneT hT.terms) ⊓ liftQF ψ') ⊔ (zT.equal (zeroT hT.terms) ⊓ ∼(liftQF ψ'))
  have hΓA : GraphF (D := D) (c := c) gA ΓA := by
    intro x z
    simp only [ΓA, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
      Formula.realize_equal, realize_zT, realize_liftQF, realize_oneT D.interprets_terms,
      realize_zeroT D.interprets_terms, gA]
    exact graph_ind z _
  have hmemA : ∀ x, gA x ∈ D.KΔ := by
    intro x
    show (if ψ'.Realize (Sum.elim x c) then (1 : M) else 0) ∈ D.KΔ
    split_ifs
    · exact D.toSignedValuedData.K_subset_KΔ D.K.one_mem
    · exact D.toSignedValuedData.K_subset_KΔ D.K.zero_mem
  let χ' : FForm L (n + (P.m + 1) + q) 0 := χ.rename (layout (posX n (P.m + 1) q)
    (posY n (P.m + 1) q ∘ Fin.castSucc) (posC n (P.m + 1) q)) id
  let E : FTerm L (n + (P.m + 1) + q) 0 .vf := .varV (posY n (P.m + 1) q (Fin.last P.m))
  let χA : FForm L (n + (P.m + 1) + q) 0 :=
    FForm.disj (FForm.conj (.equal E (oneV hT.terms)) χ')
      (FForm.conj (FForm.neg (.equal E (oneV hT.terms))) (FForm.neg χ'))
  have hχA : χA.IsTΓ :=
    ((FForm.IsTΓ.equalV (.varV _) (isTV_oneV _)).conj (hχ.rename _ _)).disj
      ((FForm.IsTΓ.equalV (.varV _) (isTV_oneV _)).neg.conj (hχ.rename _ _).neg)
  have hχAs : ∀ x x', P.p x' = P.p x →
      (χA.Realize (Fin.append (Fin.append x' (Fin.snoc (P.p x) (gA x) : Fin (P.m + 1) → M)) c)
        Fin.elim0 ↔ gA x' = gA x) := by
    intro x x' h
    have eχ : χ'.Realize (Fin.append (Fin.append x' (Fin.snoc (P.p x) (gA x) :
        Fin (P.m + 1) → M)) c) Fin.elim0 ↔ ψ'.Realize (Sum.elim x' c) := by
      rw [FForm.realize_rename, comp_layout, vec_posX, vec_posC, ← Function.comp_assoc, vec_posY,
        Fin.snoc_comp_castSucc, Function.comp_id, ← h]
      exact (hrep x').symm
    have eE : E.realize (Fin.append (Fin.append x' (Fin.snoc (P.p x) (gA x) :
        Fin (P.m + 1) → M)) c) Fin.elim0 = gA x := by
      show (Fin.append (Fin.append x' (Fin.snoc (P.p x) (gA x) : Fin (P.m + 1) → M)) c ∘
        posY n (P.m + 1) q) (Fin.last P.m) = gA x
      rw [vec_posY, Fin.snoc_last]
    rw [FForm.realize_disj, FForm.realize_conj, FForm.realize_conj, FForm.realize_neg,
      FForm.realize_neg, eχ]
    show (E.realize _ _ = (oneV hT.terms).realize _ _ ∧ _ ∨
      ¬E.realize _ _ = (oneV hT.terms).realize _ _ ∧ _) ↔ _
    rw [eE, realize_oneV]
    exact ind_iff _ _
  let PA := P.snoc gA hmemA ΓA hΓA χA hχA hχAs
  refine ⟨PA.m, PA.p, PA.φ, PA.isTΓ, PA.mem, ?_, ?_, PA.fib⟩
  · -- `p` is definable
    have hdef := definable_formula_params_range c
      (PA.Ψ.relabel (Sum.map (Sum.elim (Fin.castAdd PA.m) (Fin.natAdd n)) id))
    convert hdef using 1
    ext z
    simp only [Set.mem_ofPred_eq, Formula.realize_relabel]
    have e : Sum.elim z c ∘ Sum.map (Sum.elim (Fin.castAdd PA.m) (Fin.natAdd n)) id =
        Sum.elim (Sum.elim (fun i => z (Fin.castAdd PA.m i)) (fun j => z (Fin.natAdd n j))) c := by
      funext v
      rcases v with (i | j) | k <;> rfl
    rw [e, PA.graph]
  · -- the fibers of `p` are uniform for `A`
    intro x x' h
    have h' := (snoc_eq_snoc_iff.mp h).2
    have hiff : ψ'.Realize (Sum.elim x' c) ↔ ψ'.Realize (Sum.elim x c) :=
      (ind_eq_iff (α := M) _ _).mp h'
    rw [hequiv, hequiv]
    exact hiff

end TKVFModel

end PseudoExp.Section2
