module

public import PseudoExpSection2.LemmaV

/-!
# Proposition 2.9: `K` is stably embedded

Proposition 2.9: every subset of `K^m` definable in the model (with parameters) is
`L_exp(K)`-definable in `K`. The paper works in `TCVF^♭` and first applies quantifier elimination
(Theorem 2.5), so that `A` is defined by a quantifier-free formula. In `TCVF^♭` the cross-section
`π` takes arguments in the value sort only, so in a quantifier-free formula `π` is applied only to
terms built from values `vv(t)`, parameters and the symbols of `L_exp`.

This file proves the core of the proposition in a model of `TKVF`, for the quantifier-free
formulas of that shape (`IsFrag`, `IsGTerm`, `FragQF`), which are the images of the
quantifier-free formulas of `TCVF^♭` under the interpretation of Theorem 2.13
(`prop_2_9_qf`). The proof follows the paper's induction on terms, with `lemmaV` as the inductive
step: on finitely many `L_exp(K)`-definable pieces, every term is an `L_T`-term at `(X, g(X))` with
`g` an `L_exp(K)`-definable map and parameters from `VF` (`PDecomp`); value terms are constant on
pieces (`PConst`), so `π` of them is a parameter.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

/-! ### The fragment -/

mutual

/-- Terms in which `π` is applied only to value terms. -/
inductive IsFrag {m p : ℕ} : (LTK L).Term (Fin m ⊕ Fin p) → Prop
  | var (v : Fin m ⊕ Fin p) : IsFrag (Term.var v)
  | funL {n : ℕ} (f : L.Functions n) (ts : Fin n → (LTK L).Term (Fin m ⊕ Fin p)) :
      (∀ i, IsFrag (ts i)) → IsFrag (Term.func (Sum.inl f) ts)
  | vv (ts : Fin 1 → (LTK L).Term (Fin m ⊕ Fin p)) : IsFrag (ts 0) →
      IsFrag (Term.func (tkSym L .vv) ts)
  | ac (ts : Fin 1 → (LTK L).Term (Fin m ⊕ Fin p)) : IsFrag (ts 0) →
      IsFrag (Term.func (tkSym L .ac) ts)
  | exp (ts : Fin 1 → (LTK L).Term (Fin m ⊕ Fin p)) : IsFrag (ts 0) →
      IsFrag (Term.func (tkSym L .exp) ts)
  | log (ts : Fin 1 → (LTK L).Term (Fin m ⊕ Fin p)) : IsFrag (ts 0) →
      IsFrag (Term.func (tkSym L .log) ts)
  | pi (ts : Fin 1 → (LTK L).Term (Fin m ⊕ Fin p)) : IsGTerm (ts 0) →
      IsFrag (Term.func (tkSym L .π) ts)

/-- Value terms: built from values `vv(t)` and parameters by the symbols of `L_exp`. -/
inductive IsGTerm {m p : ℕ} : (LTK L).Term (Fin m ⊕ Fin p) → Prop
  | param (j : Fin p) : IsGTerm (Term.var (Sum.inr j))
  | vv (ts : Fin 1 → (LTK L).Term (Fin m ⊕ Fin p)) : IsFrag (ts 0) →
      IsGTerm (Term.func (tkSym L .vv) ts)
  | funL {n : ℕ} (f : L.Functions n) (ts : Fin n → (LTK L).Term (Fin m ⊕ Fin p)) :
      (∀ i, IsGTerm (ts i)) → IsGTerm (Term.func (Sum.inl f) ts)
  | exp (ts : Fin 1 → (LTK L).Term (Fin m ⊕ Fin p)) : IsGTerm (ts 0) →
      IsGTerm (Term.func (tkSym L .exp) ts)
  | log (ts : Fin 1 → (LTK L).Term (Fin m ⊕ Fin p)) : IsGTerm (ts 0) →
      IsGTerm (Term.func (tkSym L .log) ts)

end

/-! ### Piecewise representations -/

namespace TKVFModel

variable (D : TKVFModel hT hexp M)

/-- The value of an `L_TK`-term at a point of `K^m`, with parameters `a`. -/
@[expose] def tkEval {m p : ℕ} (F : (LTK L).Term (Fin m ⊕ Fin p)) (a : Fin p → M)
    (X : Fin m → D.kSubstructure) : M :=
  letI := D.toLTKStructure
  F.realize (Sum.elim (fun i => (X i : M)) a)

/-- `L_exp(K)`-definable sets of `K`-tuples. -/
@[expose] def EDef {m : ℕ} (S : Set (Fin m → D.kSubstructure)) : Prop :=
  letI := D.kExpLogStructure
  (Set.univ : Set D.kSubstructure).Definable (Lexp L) S

/-- On `P`, the terms `ts` are `L_T`-terms `u` at `(X, g(X))`, with `g` an `L_exp(K)`-definable map
and parameters `c` from `VF`. -/
@[expose] def ReprN {m p n : ℕ} (ts : Fin n → (LTK L).Term (Fin m ⊕ Fin p)) (a : Fin p → M)
    (P : Set (Fin m → D.kSubstructure)) : Prop :=
  ∃ (k : ℕ) (g : (Fin m → D.kSubstructure) → Fin k → D.kSubstructure), D.DefFun g ∧
    ∃ (q : ℕ) (c : Fin q → M) (u : Fin n → L.Term (Fin (m + k) ⊕ Fin q)),
      ∀ X ∈ P, ∀ j, D.tkEval (ts j) a X =
        (u j).realize (Sum.elim (fun i => ((Fin.append X (g X) i : D.kSubstructure) : M)) c)

/-- A piecewise representation of the terms `ts` on finitely many `L_exp(K)`-definable pieces
covering `K^m`. -/
@[expose] def PDecomp {m p n : ℕ} (ts : Fin n → (LTK L).Term (Fin m ⊕ Fin p))
    (a : Fin p → M) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (P : ι → Set (Fin m → D.kSubstructure)),
    (∀ i, D.EDef (P i)) ∧ (∀ i, D.ReprN ts a (P i)) ∧ ∀ X, ∃ i, X ∈ P i

/-- The terms `ts` are constant on each of finitely many `L_exp(K)`-definable pieces covering
`K^m`. -/
@[expose] def PConst {m p n : ℕ} (ts : Fin n → (LTK L).Term (Fin m ⊕ Fin p))
    (a : Fin p → M) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (P : ι → Set (Fin m → D.kSubstructure)),
    (∀ i, D.EDef (P i)) ∧ (∀ i, ∃ v : Fin n → M, ∀ X ∈ P i, ∀ j, D.tkEval (ts j) a X = v j) ∧
      ∀ X, ∃ i, X ∈ P i

variable {D}

theorem PDecomp.of_fintype {ι : Type*} [Fintype ι] {m p n : ℕ}
    {ts : Fin n → (LTK L).Term (Fin m ⊕ Fin p)} {a : Fin p → M}
    (P : ι → Set (Fin m → D.kSubstructure)) (hd : ∀ i, D.EDef (P i))
    (hr : ∀ i, D.ReprN ts a (P i)) (hc : ∀ X, ∃ i, X ∈ P i) : D.PDecomp ts a := by
  refine ⟨Fin (Fintype.card ι), inferInstance, fun j => P ((Fintype.equivFin ι).symm j),
    fun j => hd _, fun j => hr _, fun X => ?_⟩
  obtain ⟨i, hi⟩ := hc X
  exact ⟨Fintype.equivFin ι i, by simpa using hi⟩

theorem PConst.of_fintype {ι : Type*} [Fintype ι] {m p n : ℕ}
    {ts : Fin n → (LTK L).Term (Fin m ⊕ Fin p)} {a : Fin p → M}
    (P : ι → Set (Fin m → D.kSubstructure)) (hd : ∀ i, D.EDef (P i))
    (hr : ∀ i, ∃ v : Fin n → M, ∀ X ∈ P i, ∀ j, D.tkEval (ts j) a X = v j)
    (hc : ∀ X, ∃ i, X ∈ P i) : D.PConst ts a := by
  refine ⟨Fin (Fintype.card ι), inferInstance, fun j => P ((Fintype.equivFin ι).symm j),
    fun j => hd _, fun j => hr _, fun X => ?_⟩
  obtain ⟨i, hi⟩ := hc X
  exact ⟨Fintype.equivFin ι i, by simpa using hi⟩

theorem EDef.inter {m : ℕ} {S S' : Set (Fin m → D.kSubstructure)} (h : D.EDef S)
    (h' : D.EDef S') : D.EDef (S ∩ S') := by
  let _ := D.kExpLogStructure
  exact Set.Definable.inter h h'

theorem ReprN.mono {m p n : ℕ} {ts : Fin n → (LTK L).Term (Fin m ⊕ Fin p)} {a : Fin p → M}
    {P P' : Set (Fin m → D.kSubstructure)} (h : D.ReprN ts a P) (hP : P' ⊆ P) :
    D.ReprN ts a P' := by
  obtain ⟨k, g, hg, q, c, u, hu⟩ := h
  exact ⟨k, g, hg, q, c, u, fun X hX => hu X (hP hX)⟩

theorem realize_relabel_emb₂ {m k k' q q' : ℕ} (t : L.Term (Fin (m + k) ⊕ Fin q))
    (e : Fin (m + k) → Fin (m + k')) (e' : Fin q → Fin q') (z : Fin (m + k') → D.kSubstructure)
    (z₀ : Fin (m + k) → D.kSubstructure) (c : Fin q' → M) (c₀ : Fin q → M) (hz : z ∘ e = z₀)
    (hc : c ∘ e' = c₀) :
    (t.relabel (Sum.map e e')).realize (Sum.elim (fun i => (z i : M)) c) =
      t.realize (Sum.elim (fun i => (z₀ i : M)) c₀) := by
  rw [Term.realize_relabel]
  congr 1
  funext w
  rcases w with i | j
  · simp only [Function.comp_apply, Sum.map_inl, Sum.elim_inl]
    rw [← hz]
    rfl
  · simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr]
    rw [← hc]
    rfl

theorem ReprN.nil {m p : ℕ} (a : Fin p → M) (P : Set (Fin m → D.kSubstructure)) :
    D.ReprN (Fin.elim0 : Fin 0 → (LTK L).Term (Fin m ⊕ Fin p)) a P :=
  ⟨0, fun _ => Fin.elim0, D.defFun_zero, 0, Fin.elim0, Fin.elim0, fun _ _ j => j.elim0⟩

theorem ReprN.cons {m p n : ℕ} {t₀ : (LTK L).Term (Fin m ⊕ Fin p)}
    {ts : Fin n → (LTK L).Term (Fin m ⊕ Fin p)} {a : Fin p → M}
    {P : Set (Fin m → D.kSubstructure)} (h₀ : D.ReprN ![t₀] a P) (h₁ : D.ReprN ts a P) :
    D.ReprN (Fin.cons t₀ ts) a P := by
  obtain ⟨k₀, g₀, hg₀, q₀, c₀, u₀, hu₀⟩ := h₀
  obtain ⟨k₁, g₁, hg₁, q₁, c₁, u₁, hu₁⟩ := h₁
  refine ⟨k₀ + k₁, fun X => Fin.append (g₀ X) (g₁ X), D.defFun_append hg₀ hg₁, q₀ + q₁,
    Fin.append c₀ c₁, Fin.cons ((u₀ 0).relabel (Sum.map (emb₁ m k₀ k₁) (Fin.castAdd q₁)))
      (fun j => (u₁ j).relabel (Sum.map (emb₂ m k₀ k₁) (Fin.natAdd q₀))), fun X hX j => ?_⟩
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [Fin.cons_zero]
    rw [realize_relabel_emb₂ (u₀ 0) (emb₁ m k₀ k₁) (Fin.castAdd q₁) _ _ (Fin.append c₀ c₁) c₀
      (append_comp_emb₁ X _ _) (funext fun i => Fin.append_left c₀ c₁ i)]
    exact hu₀ X hX 0
  · simp only [Fin.cons_succ]
    rw [realize_relabel_emb₂ (u₁ j) (emb₂ m k₀ k₁) (Fin.natAdd q₀) _ _ (Fin.append c₀ c₁) c₁
      (append_comp_emb₂ X _ _) (funext fun i => Fin.append_right c₀ c₁ i)]
    exact hu₁ X hX j

theorem PDecomp.cons {m p n : ℕ} {t₀ : (LTK L).Term (Fin m ⊕ Fin p)}
    {ts : Fin n → (LTK L).Term (Fin m ⊕ Fin p)} {a : Fin p → M} (h₀ : D.PDecomp ![t₀] a)
    (h₁ : D.PDecomp ts a) : D.PDecomp (Fin.cons t₀ ts) a := by
  obtain ⟨ι₀, _, P₀, hd₀, hr₀, hc₀⟩ := h₀
  obtain ⟨ι₁, _, P₁, hd₁, hr₁, hc₁⟩ := h₁
  refine ⟨ι₀ × ι₁, inferInstance, fun i => P₀ i.1 ∩ P₁ i.2, fun i => (hd₀ _).inter (hd₁ _),
    fun i => ((hr₀ i.1).mono Set.inter_subset_left).cons ((hr₁ i.2).mono Set.inter_subset_right),
    fun X => ?_⟩
  obtain ⟨i₀, h₀⟩ := hc₀ X
  obtain ⟨i₁, h₁⟩ := hc₁ X
  exact ⟨(i₀, i₁), h₀, h₁⟩

theorem PDecomp.of_forall {m p n : ℕ} {ts : Fin n → (LTK L).Term (Fin m ⊕ Fin p)}
    {a : Fin p → M} (h : ∀ j, D.PDecomp ![ts j] a) : D.PDecomp ts a := by
  induction n with
  | zero =>
    have : ts = Fin.elim0 := funext fun j => j.elim0
    subst this
    refine ⟨Unit, inferInstance, fun _ => Set.univ, fun _ => ?_, fun _ => ReprN.nil a _,
      fun _ => ⟨(), trivial⟩⟩
    let _ := D.kExpLogStructure
    exact Set.definable_univ
  | succ n ih =>
    have e : ts = Fin.cons (ts 0) (Fin.tail ts) := (Fin.cons_self_tail ts).symm
    rw [e]
    exact (h 0).cons (ih fun j => h j.succ)

theorem PConst.cons {m p n : ℕ} {t₀ : (LTK L).Term (Fin m ⊕ Fin p)}
    {ts : Fin n → (LTK L).Term (Fin m ⊕ Fin p)} {a : Fin p → M} (h₀ : D.PConst ![t₀] a)
    (h₁ : D.PConst ts a) : D.PConst (Fin.cons t₀ ts) a := by
  obtain ⟨ι₀, _, P₀, hd₀, hr₀, hc₀⟩ := h₀
  obtain ⟨ι₁, _, P₁, hd₁, hr₁, hc₁⟩ := h₁
  refine ⟨ι₀ × ι₁, inferInstance, fun i => P₀ i.1 ∩ P₁ i.2, fun i => (hd₀ _).inter (hd₁ _),
    fun i => ?_, fun X => ?_⟩
  · obtain ⟨v₀, hv₀⟩ := hr₀ i.1
    obtain ⟨v₁, hv₁⟩ := hr₁ i.2
    refine ⟨Fin.cons (v₀ 0) v₁, fun X hX j => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using hv₀ X hX.1 0
    · simpa using hv₁ X hX.2 j
  · obtain ⟨i₀, h₀⟩ := hc₀ X
    obtain ⟨i₁, h₁⟩ := hc₁ X
    exact ⟨(i₀, i₁), h₀, h₁⟩

theorem PConst.of_forall {m p n : ℕ} {ts : Fin n → (LTK L).Term (Fin m ⊕ Fin p)}
    {a : Fin p → M} (h : ∀ j, D.PConst ![ts j] a) : D.PConst ts a := by
  induction n with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => Set.univ, fun _ => ?_,
      fun _ => ⟨Fin.elim0, fun _ _ j => j.elim0⟩, fun _ => ⟨(), trivial⟩⟩
    let _ := D.kExpLogStructure
    exact Set.definable_univ
  | succ n ih =>
    have e : ts = Fin.cons (ts 0) (Fin.tail ts) := (Fin.cons_self_tail ts).symm
    rw [e]
    exact (h 0).cons (ih fun j => h j.succ)

/-! ### Evaluation -/

theorem tkEval_var {m p : ℕ} (a : Fin p → M) (v : Fin m ⊕ Fin p) (X : Fin m → D.kSubstructure) :
    D.tkEval (Term.var v) a X = Sum.elim (fun i => (X i : M)) a v := rfl

theorem tkEval_funL {m p n : ℕ} (a : Fin p → M) (f : L.Functions n)
    (ts : Fin n → (LTK L).Term (Fin m ⊕ Fin p)) (X : Fin m → D.kSubstructure) :
    D.tkEval (Term.func (Sum.inl f) ts) a X = funMap f (fun i => D.tkEval (ts i) a X) := rfl

theorem tkEval_vv {m p : ℕ} (a : Fin p → M) (ts : Fin 1 → (LTK L).Term (Fin m ⊕ Fin p))
    (X : Fin m → D.kSubstructure) :
    D.tkEval (Term.func (tkSym L .vv) ts) a X = D.vv (D.tkEval (ts 0) a X) := rfl

theorem tkEval_ac {m p : ℕ} (a : Fin p → M) (ts : Fin 1 → (LTK L).Term (Fin m ⊕ Fin p))
    (X : Fin m → D.kSubstructure) :
    D.tkEval (Term.func (tkSym L .ac) ts) a X = D.ac (D.tkEval (ts 0) a X) := rfl

theorem tkEval_π {m p : ℕ} (a : Fin p → M) (ts : Fin 1 → (LTK L).Term (Fin m ⊕ Fin p))
    (X : Fin m → D.kSubstructure) :
    D.tkEval (Term.func (tkSym L .π) ts) a X = D.π (D.tkEval (ts 0) a X) := rfl

theorem tkEval_exp {m p : ℕ} (a : Fin p → M) (ts : Fin 1 → (LTK L).Term (Fin m ⊕ Fin p))
    (X : Fin m → D.kSubstructure) :
    D.tkEval (Term.func (tkSym L .exp) ts) a X = D.kFun .exp (D.tkEval (ts 0) a X) := rfl

theorem tkEval_log {m p : ℕ} (a : Fin p → M) (ts : Fin 1 → (LTK L).Term (Fin m ⊕ Fin p))
    (X : Fin m → D.kSubstructure) :
    D.tkEval (Term.func (tkSym L .log) ts) a X = D.kFun .log (D.tkEval (ts 0) a X) := rfl

/-! ### The cases of the induction -/

theorem edef_univ {m : ℕ} : D.EDef (Set.univ : Set (Fin m → D.kSubstructure)) := by
  let _ := D.kExpLogStructure
  exact Set.definable_univ

/-- A piece cut out of `K^m` by `(X, g(X)) ∈ Q` with `Q` `L_T(K)`-definable. -/
theorem edef_append_mem {m k : ℕ} {g : (Fin m → D.kSubstructure) → Fin k → D.kSubstructure}
    (hg : D.DefFun g) {Q : Set (Fin (m + k) → D.kSubstructure)}
    (hQ : (Set.univ : Set D.kSubstructure).Definable L Q) :
    D.EDef {X | Fin.append X (g X) ∈ Q} := by
  let _ := D.kExpLogStructure
  have hC := hQ.map_expansion (LHom.sumInl : L →ᴸ Lexp L)
  have himg := (hC.inter hg).image_comp (Fin.castAdd k : Fin m → Fin (m + k))
  show (Set.univ : Set D.kSubstructure).Definable (Lexp L) _
  convert himg using 1
  ext X
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_inter_iff, graphOf]
  constructor
  · intro hX
    refine ⟨Fin.append X (g X), ⟨hX, ?_⟩, ?_⟩
    · simp
    · funext i; simp
  · rintro ⟨z, ⟨hz, hzg⟩, rfl⟩
    have : Fin.append (z ∘ Fin.castAdd k) (g (z ∘ Fin.castAdd k)) = z := by
      have hzg' : g (z ∘ Fin.castAdd k) = fun j => z (Fin.natAdd m j) := hzg
      rw [hzg']
      funext i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp
    rw [this]
    exact hz

/-- A new `K`-coordinate `h(X, g(X))` with `h` having an `L_T(K)`-definable graph. -/
theorem defFun_snoc_fun {m k : ℕ} {g : (Fin m → D.kSubstructure) → Fin k → D.kSubstructure}
    (hg : D.DefFun g) (h : (Fin (m + k) → D.kSubstructure) → D.kSubstructure)
    (hh : (Set.univ : Set D.kSubstructure).Definable L
      {z : Fin (m + k + 1) → D.kSubstructure | z (Fin.last _) = h (Fin.init z)}) :
    D.DefFun (fun X => Fin.snoc (g X) (h (Fin.append X (g X)))) := by
  let _ := D.kExpLogStructure
  let last : Fin (m + (k + 1)) := Fin.natAdd m (Fin.last k)
  let f : Fin (m + k + 1) → Fin (m + (k + 1)) := Fin.snoc (embSnoc m k) last
  have hgraph : D.graphOf (fun X => Fin.snoc (g X) (h (Fin.append X (g X)))) =
      (fun z => z ∘ embSnoc m k) ⁻¹' D.graphOf g ∩
        (fun z => z ∘ f) ⁻¹' {z | z (Fin.last _) = h (Fin.init z)} := by
    ext z
    simp only [graphOf, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    rw [snoc_eq_iff]
    have hpre : (g (fun i => (z ∘ embSnoc m k) (Fin.castAdd k i)) =
        fun j => (z ∘ embSnoc m k) (Fin.natAdd m j)) ↔
        g (fun i => z (Fin.castAdd (k + 1) i)) = fun j => z (Fin.natAdd m (Fin.castSucc j)) := by
      simp [embSnoc]
    have hf1 : (z ∘ f) (Fin.last _) = z last := by simp [f]
    have hf2 : Fin.init (z ∘ f) = z ∘ embSnoc m k := by
      funext i; simp [f, Fin.init]
    rw [hpre, hf1, hf2]
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨h₁, ?_⟩
      have hz : Fin.append (fun i => z (Fin.castAdd (k + 1) i))
          (g fun i => z (Fin.castAdd (k + 1) i)) = z ∘ embSnoc m k := by
        rw [h₁]
        funext i
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [embSnoc]
      rw [← hz]
      exact h₂.symm
    · rintro ⟨h₁, h₂⟩
      refine ⟨h₁, ?_⟩
      have hz : Fin.append (fun i => z (Fin.castAdd (k + 1) i))
          (g fun i => z (Fin.castAdd (k + 1) i)) = z ∘ embSnoc m k := by
        rw [h₁]
        funext i
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [embSnoc]
      rw [hz]
      exact h₂.symm
  unfold DefFun
  rw [hgraph]
  exact (hg.preimage_comp (embSnoc m k)).inter
    ((hh.map_expansion (LHom.sumInl : L →ᴸ Lexp L)).preimage_comp f)

theorem pdecomp_var {m p : ℕ} (a : Fin p → M) (v : Fin m ⊕ Fin p) :
    D.PDecomp ![Term.var v] a := by
  refine ⟨Unit, inferInstance, fun _ => Set.univ, fun _ => edef_univ, fun _ => ?_,
    fun _ => ⟨(), trivial⟩⟩
  rcases v with i | j
  · refine ⟨0, fun _ => Fin.elim0, D.defFun_zero, 0, Fin.elim0,
      ![Term.var (Sum.inl (Fin.castAdd 0 i))], fun X _ j' => ?_⟩
    rw [Fin.fin_one_eq_zero j']
    simp [tkEval_var]
  · refine ⟨0, fun _ => Fin.elim0, D.defFun_zero, 1, ![a j], ![Term.var (Sum.inr 0)],
      fun X _ j' => ?_⟩
    rw [Fin.fin_one_eq_zero j']
    simp [tkEval_var]

theorem pconst_param {m p : ℕ} (a : Fin p → M) (j : Fin p) :
    D.PConst ![(Term.var (Sum.inr j) : (LTK L).Term (Fin m ⊕ Fin p))] a :=
  ⟨Unit, inferInstance, fun _ => Set.univ, fun _ => edef_univ,
    fun _ => ⟨![a j], fun X _ j' => by rw [Fin.fin_one_eq_zero j']; rfl⟩, fun _ => ⟨(), trivial⟩⟩

theorem pdecomp_of_pconst {m p : ℕ} {F : (LTK L).Term (Fin m ⊕ Fin p)} {a : Fin p → M}
    (h : D.PConst ![F] a) : D.PDecomp ![F] a := by
  obtain ⟨ι, _, P, hd, hv, hc⟩ := h
  refine ⟨ι, inferInstance, P, hd, fun i => ?_, hc⟩
  obtain ⟨v, hv⟩ := hv i
  refine ⟨0, fun _ => Fin.elim0, D.defFun_zero, 1, ![v 0], ![Term.var (Sum.inr 0)],
    fun X hX j => ?_⟩
  rw [Fin.fin_one_eq_zero j]
  simpa using hv X hX 0

theorem pdecomp_funL {m p n : ℕ} {a : Fin p → M} (f : L.Functions n)
    {ts : Fin n → (LTK L).Term (Fin m ⊕ Fin p)} (h : D.PDecomp ts a) :
    D.PDecomp ![Term.func (Sum.inl f) ts] a := by
  obtain ⟨ι, _, P, hd, hr, hc⟩ := h
  refine ⟨ι, inferInstance, P, hd, fun i => ?_, hc⟩
  obtain ⟨k, g, hg, q, c, u, hu⟩ := hr i
  refine ⟨k, g, hg, q, c, ![Term.func f u], fun X hX j => ?_⟩
  rw [Fin.fin_one_eq_zero j]
  simp only [Matrix.cons_val_zero, tkEval_funL, Term.realize_func]
  congr 1
  funext l
  exact hu X hX l

theorem pconst_funL {m p n : ℕ} {a : Fin p → M} (f : L.Functions n)
    {ts : Fin n → (LTK L).Term (Fin m ⊕ Fin p)} (h : D.PConst ts a) :
    D.PConst ![Term.func (Sum.inl f) ts] a := by
  obtain ⟨ι, _, P, hd, hv, hc⟩ := h
  refine ⟨ι, inferInstance, P, hd, fun i => ?_, hc⟩
  obtain ⟨v, hv⟩ := hv i
  refine ⟨![funMap f v], fun X hX j => ?_⟩
  rw [Fin.fin_one_eq_zero j]
  simp only [Matrix.cons_val_zero, tkEval_funL]
  congr 1
  funext l
  exact hv X hX l

theorem pconst_kFun {m p : ℕ} {a : Fin p → M} (s : TKFunctions 1) (f : ExpLogFunctions 1)
    (hs : ∀ (ts : Fin 1 → (LTK L).Term (Fin m ⊕ Fin p)) X,
      D.tkEval (Term.func (tkSym L s) ts) a X = D.kFun f (D.tkEval (ts 0) a X))
    {ts : Fin 1 → (LTK L).Term (Fin m ⊕ Fin p)} (h : D.PConst ![ts 0] a) :
    D.PConst ![Term.func (tkSym L s) ts] a := by
  obtain ⟨ι, _, P, hd, hv, hc⟩ := h
  refine ⟨ι, inferInstance, P, hd, fun i => ?_, hc⟩
  obtain ⟨v, hv⟩ := hv i
  refine ⟨![D.kFun f (v 0)], fun X hX j => ?_⟩
  rw [Fin.fin_one_eq_zero j]
  simp only [Matrix.cons_val_zero, hs]
  rw [show D.tkEval (ts 0) a X = v 0 from hv X hX 0]

theorem pdecomp_kFun (hMS : MarkerSteinhornTame.{u, u, u} T hT.terms) {m p : ℕ} {a : Fin p → M}
    (s : TKFunctions 1) (f : ExpLogFunctions 1)
    (hs : ∀ (ts : Fin 1 → (LTK L).Term (Fin m ⊕ Fin p)) X,
      D.tkEval (Term.func (tkSym L s) ts) a X = D.kFun f (D.tkEval (ts 0) a X))
    {ts : Fin 1 → (LTK L).Term (Fin m ⊕ Fin p)} (h : D.PDecomp ![ts 0] a) :
    D.PDecomp ![Term.func (tkSym L s) ts] a := by
  obtain ⟨ι, _, P, hd, hr, hc⟩ := h
  refine ⟨ι, inferInstance, P, hd, fun i => ?_, hc⟩
  obtain ⟨k, g, hg, q, c, u, hu⟩ := hr i
  refine ⟨k + 1, _, D.defFun_snoc hMS c g hg (u 0) f, q, c,
    ![Term.var (Sum.inl (Fin.natAdd m (Fin.last k)))], fun X hX j => ?_⟩
  rw [Fin.fin_one_eq_zero j]
  simp only [Matrix.cons_val_zero, hs, Term.realize_var, Sum.elim_inl, Fin.append_right,
    Fin.snoc_last]
  rw [show D.tkEval (ts 0) a X = _ from hu X hX 0]

theorem pdecomp_pi {m p : ℕ} {a : Fin p → M} {ts : Fin 1 → (LTK L).Term (Fin m ⊕ Fin p)}
    (h : D.PConst ![ts 0] a) : D.PDecomp ![Term.func (tkSym L .π) ts] a := by
  obtain ⟨ι, _, P, hd, hv, hc⟩ := h
  refine ⟨ι, inferInstance, P, hd, fun i => ?_, hc⟩
  obtain ⟨v, hv⟩ := hv i
  refine ⟨0, fun _ => Fin.elim0, D.defFun_zero, 1, ![D.π (v 0)], ![Term.var (Sum.inr 0)],
    fun X hX j => ?_⟩
  rw [Fin.fin_one_eq_zero j]
  simp only [Matrix.cons_val_zero, tkEval_π, Term.realize_var, Sum.elim_inr]
  rw [show D.tkEval (ts 0) a X = v 0 from hv X hX 0]

/-- The conclusion of `lemmaV` for the model `D`. -/
@[expose] def LemmaVFor (D : TKVFModel hT hexp M) : Prop :=
  ∀ {m p : ℕ} (t : L.Term (Fin m ⊕ Fin p)) (a : Fin p → M),
    ∃ F : Set (Set (Fin m → D.kSubstructure)), F.Finite ∧ (∀ P ∈ F, GoodPiece D t a P) ∧
      ∀ X, ∃ P ∈ F, X ∈ P

/-- The step through `lemmaV`: on the pieces of a representation of `F`, cut by the good pieces of
its `L_T`-term, `vv(F)` is constant and `ac(F)` is a new `L_T(K)`-definable coordinate. -/
theorem vv_ac_step (hV : LemmaVFor D) {m p : ℕ} {a : Fin p → M}
    {ts : Fin 1 → (LTK L).Term (Fin m ⊕ Fin p)} (h : D.PDecomp ![ts 0] a) :
    D.PConst ![Term.func (tkSym L .vv) ts] a ∧ D.PDecomp ![Term.func (tkSym L .ac) ts] a := by
  classical
  obtain ⟨ι, _, P, hd, hr, hc⟩ := h
  choose k g hgr using hr
  have hg : ∀ i, D.DefFun (g i) := fun i => (hgr i).1
  choose q c u hu using fun i => (hgr i).2
  choose 𝒬 h𝒬 using fun i => hV (u i 0) (c i)
  have : ∀ i, Fintype ↥(𝒬 i) := fun i => (h𝒬 i).1.fintype
  let P' : (Σ i, ↥(𝒬 i)) → Set (Fin m → D.kSubstructure) := fun iQ =>
    P iQ.1 ∩ {X | Fin.append X (g iQ.1 X) ∈ (iQ.2 : Set (Fin (m + k iQ.1) → D.kSubstructure))}
  have hP'def : ∀ iQ, D.EDef (P' iQ) := fun iQ =>
    (hd iQ.1).inter (edef_append_mem (hg iQ.1) ((h𝒬 iQ.1).2.1 _ iQ.2.2).1)
  have hP'cov : ∀ X, ∃ iQ, X ∈ P' iQ := by
    intro X
    obtain ⟨i, hi⟩ := hc X
    obtain ⟨Q, hQ, hXQ⟩ := (h𝒬 i).2.2 (Fin.append X (g i X))
    exact ⟨⟨i, ⟨Q, hQ⟩⟩, hi, hXQ⟩
  have hval : ∀ iQ, ∀ X ∈ P' iQ, D.tkEval (ts 0) a X = (u iQ.1 0).realize
      (Sum.elim (fun j => ((Fin.append X (g iQ.1 X) j : D.kSubstructure) : M)) (c iQ.1)) :=
    fun iQ X hX => hu iQ.1 X hX.1 0
  refine ⟨PConst.of_fintype P' hP'def (fun iQ => ?_) hP'cov,
    PDecomp.of_fintype P' hP'def (fun iQ => ?_) hP'cov⟩
  · -- `vv(F)` is constant on each piece
    obtain ⟨i, Q, hQ⟩ := iQ
    have hgood := (h𝒬 i).2.1 Q hQ
    by_cases hne : ∃ Z, Z ∈ Q
    · refine ⟨![D.vv ((u i 0).realize (Sum.elim (fun j => (hne.choose j : M)) (c i)))],
        fun X hX j => ?_⟩
      rw [Fin.fin_one_eq_zero j]
      simp only [Matrix.cons_val_zero, tkEval_vv]
      rw [hval _ X hX]
      exact hgood.2.1 _ hX.2 _ hne.choose_spec
    · refine ⟨![0], fun X hX _ => absurd ⟨_, hX.2⟩ hne⟩
  · -- `ac(F)` is a new coordinate
    obtain ⟨i, Q, hQ⟩ := iQ
    have hgood := (h𝒬 i).2.1 Q hQ
    let h : (Fin (m + k i) → D.kSubstructure) → D.kSubstructure := fun Z =>
      if Z ∈ Q then ⟨D.ac ((u i 0).realize (Sum.elim (fun j => (Z j : M)) (c i))), D.ac_mem_K' _⟩
      else 0
    have hh : (Set.univ : Set D.kSubstructure).Definable L
        {z : Fin (m + k i + 1) → D.kSubstructure | z (Fin.last _) = h (Fin.init z)} := by
      have h0 := definable_K_formula (D := D) ((Term.var (Sum.inl (Fin.last (m + k i)))).equal
        (Term.var (Sum.inr 0))) ![(0 : D.kSubstructure)]
      refine definable_congr (hgood.2.2.union
        ((hgood.1.preimage_comp (fun l : Fin (m + k i) => l.castSucc)).compl.inter h0)) ?_
      ext z
      have hinit : (z ∘ fun l : Fin (m + k i) => l.castSucc) = Fin.init z := rfl
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage,
        Set.mem_ofPred_eq, Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_zero, h, hinit]
      by_cases hz : Fin.init z ∈ Q
      · simp [hz, Subtype.ext_iff]
      · simp [hz]
    refine ⟨k i + 1, _, defFun_snoc_fun (hg i) h hh, q i, c i,
      ![Term.var (Sum.inl (Fin.natAdd m (Fin.last (k i))))], fun X hX j => ?_⟩
    rw [Fin.fin_one_eq_zero j]
    simp only [Matrix.cons_val_zero, tkEval_ac, Term.realize_var, Sum.elim_inl,
      Fin.append_right, Fin.snoc_last]
    rw [hval _ X hX]
    have hX2 : Fin.append X (g i X) ∈ Q := hX.2
    simp only [h, hX2, ↓reduceIte]

/-- The induction on terms: terms of the fragment have piecewise representations, and value terms
are piecewise constant. -/
theorem pdecomp_term (hMS : MarkerSteinhornTame.{u, u, u} T hT.terms) (hV : LemmaVFor D)
    {m p : ℕ} (a : Fin p → M) (F : (LTK L).Term (Fin m ⊕ Fin p)) :
    (IsFrag F → D.PDecomp ![F] a) ∧ (IsGTerm F → D.PConst ![F] a) := by
  induction F with
  | var v =>
    refine ⟨fun _ => pdecomp_var a v, fun h => ?_⟩
    cases h
    exact pconst_param a _
  | func f ts ih =>
    rcases f with f | f
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · cases h with
        | funL _ _ h' => exact pdecomp_funL f (PDecomp.of_forall fun j => (ih j).1 (h' j))
      · cases h with
        | funL _ _ h' => exact pconst_funL f (PConst.of_forall fun j => (ih j).2 (h' j))
    · cases f with
      | vv =>
        refine ⟨fun h => ?_, fun h => ?_⟩
        · cases h with
          | vv _ h' => exact pdecomp_of_pconst (vv_ac_step hV ((ih 0).1 h')).1
        · cases h with
          | vv _ h' => exact (vv_ac_step hV ((ih 0).1 h')).1
      | ac =>
        refine ⟨fun h => ?_, fun h => ?_⟩
        · cases h with
          | ac _ h' => exact (vv_ac_step hV ((ih 0).1 h')).2
        · cases h
      | π =>
        refine ⟨fun h => ?_, fun h => ?_⟩
        · cases h with
          | pi _ h' => exact pdecomp_pi ((ih 0).2 h')
        · cases h
      | exp =>
        refine ⟨fun h => ?_, fun h => ?_⟩
        · cases h with
          | exp _ h' =>
            exact pdecomp_kFun hMS .exp .exp (fun ts X => tkEval_exp a ts X) ((ih 0).1 h')
        · cases h with
          | exp _ h' =>
            exact pconst_kFun .exp .exp (fun ts X => tkEval_exp a ts X) ((ih 0).2 h')
      | log =>
        refine ⟨fun h => ?_, fun h => ?_⟩
        · cases h with
          | log _ h' =>
            exact pdecomp_kFun hMS .log .log (fun ts X => tkEval_log a ts X) ((ih 0).1 h')
        · cases h with
          | log _ h' =>
            exact pconst_kFun .log .log (fun ts X => tkEval_log a ts X) ((ih 0).2 h')

end TKVFModel

/-! ### Quantifier-free formulas of the fragment -/

/-- Quantifier-free `L_TK`-formulas whose terms are in the fragment `IsFrag`. -/
inductive FragQF {m p : ℕ} : (LTK L).Formula (Fin m ⊕ Fin p) → Prop
  | falsum : FragQF ⊥
  | equal {t₁ t₂ : (LTK L).Term (Fin m ⊕ Fin p)} : IsFrag t₁ → IsFrag t₂ →
      FragQF (t₁.equal t₂)
  | rel {l : ℕ} (R : (LTK L).Relations l) {ts : Fin l → (LTK L).Term (Fin m ⊕ Fin p)} :
      (∀ i, IsFrag (ts i)) → FragQF (R.formula ts)
  | imp {φ ψ : (LTK L).Formula (Fin m ⊕ Fin p)} : FragQF φ → FragQF ψ → FragQF (φ.imp ψ)

namespace TKVFModel

variable (D : TKVFModel hT hexp M)

/-- The points of `K^m` satisfying an `L_TK`-formula with parameters `a` from `VF`. -/
@[expose] def tkSet {m p : ℕ} (φ : (LTK L).Formula (Fin m ⊕ Fin p)) (a : Fin p → M) :
    Set (Fin m → D.kSubstructure) :=
  letI := D.toLTKStructure
  {X | φ.Realize (Sum.elim (fun i => (X i : M)) a)}

variable {D}

/-- A condition on the values of terms with a piecewise representation, which is a
quantifier-free `L_T + K`-condition on the representing `L_T`-terms, defines an
`L_exp(K)`-definable set. -/
theorem edef_of_pdecomp (hMS : MarkerSteinhornTame.{u, u, u} T hT.terms) {m p n : ℕ}
    {ts : Fin n → (LTK L).Term (Fin m ⊕ Fin p)} {a : Fin p → M} (h : D.PDecomp ts a)
    (R : (Fin n → M) → Prop)
    (hR : ∀ (k q : ℕ) (c : Fin q → M) (u : Fin n → L.Term (Fin (m + k) ⊕ Fin q)),
      ∃ θ : (LK L).Formula (Fin (m + k) ⊕ Fin q), θ.IsQF ∧ ∀ v : Fin (m + k) → M,
        (letI := kOnlyStructure (D.K : Set M); θ.Realize (Sum.elim v c)) ↔
          R (fun j => (u j).realize (Sum.elim v c))) :
    D.EDef {X | R (fun j => D.tkEval (ts j) a X)} := by
  classical
  obtain ⟨ι, _, P, hd, hr, hc⟩ := h
  choose k g hgr using hr
  choose q c u hu using fun i => (hgr i).2
  choose θ hθ using fun i => hR (k i) (q i) (c i) (u i)
  have hpiece : ∀ i, D.EDef (P i ∩ {X | R (fun j => D.tkEval (ts j) a X)}) := by
    intro i
    have he := D.definable_eval hMS (c i) (g i) (hgr i).1 (θ i) (hθ i).1
    have hfun : ∀ X ∈ P i, (fun j => D.tkEval (ts j) a X) = fun j => (u i j).realize
        (Sum.elim (fun l => ((Fin.append X (g i X) l : D.kSubstructure) : M)) (c i)) :=
      fun X hX => funext (hu i X hX)
    have heq : P i ∩ {X | R (fun j => D.tkEval (ts j) a X)} = P i ∩
        {X | letI := kOnlyStructure (D.K : Set M)
          (θ i).Realize (Sum.elim (fun l => ((Fin.append X (g i X) l : D.kSubstructure) : M))
            (c i))} := by
      ext X
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hX, h'⟩
        exact ⟨hX, ((hθ i).2 _).2 (hfun X hX ▸ h')⟩
      · rintro ⟨hX, h'⟩
        exact ⟨hX, (hfun X hX).symm ▸ ((hθ i).2 _).1 h'⟩
    rw [heq]
    exact (hd i).inter he
  have hU : {X | R (fun j => D.tkEval (ts j) a X)} =
      ⋃ i, (P i ∩ {X | R (fun j => D.tkEval (ts j) a X)}) := by
    ext X
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => let ⟨i, hi⟩ := hc X; ⟨i, hi, h⟩, fun ⟨_, _, h⟩ => h⟩
  rw [hU]
  let _ := D.kExpLogStructure
  exact Set.definable_iUnion_of_finite hpiece

/-- The core of Proposition 2.9: a quantifier-free formula of the fragment, with parameters from
`VF`, defines an `L_exp(K)`-definable subset of `K^m`. -/
theorem edef_fragQF (hMS : MarkerSteinhornTame.{u, u, u} T hT.terms) (hV : LemmaVFor D)
    {m p : ℕ} (a : Fin p → M) {φ : (LTK L).Formula (Fin m ⊕ Fin p)} (hφ : FragQF φ) :
    D.EDef (D.tkSet φ a) := by
  let _ := D.kExpLogStructure
  induction hφ with
  | falsum =>
    have h0 : D.tkSet (⊥ : (LTK L).Formula (Fin m ⊕ Fin p)) a = ∅ := by
      ext X
      simp [tkSet, Formula.Realize, BoundedFormula.Realize]
    rw [h0]
    exact Set.definable_empty
  | @equal t₁ t₂ h₁ h₂ =>
    have hd : D.PDecomp ![t₁, t₂] a := PDecomp.of_forall (Fin.forall_fin_two.2
      ⟨(pdecomp_term hMS hV a t₁).1 h₁, (pdecomp_term hMS hV a t₂).1 h₂⟩)
    have := edef_of_pdecomp hMS hd (fun w => w 0 = w 1) (fun k q c u =>
      ⟨Term.equal ((LHom.sumInl : L →ᴸ LK L).onTerm (u 0))
        ((LHom.sumInl : L →ᴸ LK L).onTerm (u 1)), isQF_equal _ _, fun v => by
        let _ := kOnlyStructure (D.K : Set M)
        simp only [Formula.realize_equal, LHom.realize_onTerm]⟩)
    convert this using 1
    ext X
    let _ := D.toLTKStructure
    exact Formula.realize_equal
  | @rel l R ts hts =>
    have hd : D.PDecomp ts a := PDecomp.of_forall fun j => (pdecomp_term hMS hV a (ts j)).1 (hts j)
    rcases R with R | R
    · have := edef_of_pdecomp hMS hd (fun w => RelMap R w) (fun k q c u =>
        ⟨Relations.formula ((LHom.sumInl : L →ᴸ LK L).onRelation R)
          (fun i => (LHom.sumInl : L →ᴸ LK L).onTerm (u i)),
          (BoundedFormula.IsAtomic.rel _ _).isQF, fun v => by
          let _ := kOnlyStructure (D.K : Set M)
          simp only [Formula.realize_rel, LHom.realize_onTerm, LHom.map_onRelation]⟩)
      convert this using 1
      ext X
      let _ := D.toLTKStructure
      exact Formula.realize_rel
    · cases R
      have := edef_of_pdecomp hMS hd (fun w => w 0 ∈ D.K) (fun k q c u =>
        ⟨Relations.formula₁ (kSymLK L) ((LHom.sumInl : L →ᴸ LK L).onTerm (u 0)),
          isQF_formula₁ _ _, fun v => by
          let _ := kOnlyStructure (D.K : Set M)
          simp only [Formula.realize_rel₁, LHom.realize_onTerm]
          exact Iff.rfl⟩)
      convert this using 1
      ext X
      let _ := D.toLTKStructure
      exact Formula.realize_rel
  | @imp φ ψ _ _ ih₁ ih₂ =>
    have h0 : D.tkSet (φ.imp ψ) a = (D.tkSet φ a)ᶜ ∪ D.tkSet ψ a := by
      ext X
      simp only [tkSet, Set.mem_setOf_eq, Formula.Realize, BoundedFormula.Realize, Set.mem_union,
        Set.mem_compl_iff]
      tauto
    rw [h0]
    exact Set.Definable.union (Set.Definable.compl ih₁) ih₂

/-- Proposition 2.9 for the quantifier-free formulas of the fragment, from the cited inputs:
the trace on `K^m` of such a formula, with parameters from `VF`, is `L_exp(K)`-definable in `K`
(with parameters from `K`). -/
theorem prop_2_9_qf (hMS : MarkerSteinhornTame.{u, u, u} T hT.terms) (hA : TheoremA hT hexp)
    (h58 : Prop58b hT hexp) (h328 : Lemma328 hT hexp) (hcell : CellCover T hT.terms)
    (D : TKVFModel hT hexp M) {m p : ℕ} (a : Fin p → M) (φ : (LTK L).Formula (Fin m ⊕ Fin p))
    (hφ : FragQF φ) : D.EDef (D.tkSet φ a) :=
  edef_fragQF hMS (fun t a => lemmaV hA h58 h328 hcell D t a) a hφ

end TKVFModel

end PseudoExp.Section2
