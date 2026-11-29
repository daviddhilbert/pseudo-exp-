module

public import PseudoExpSection2.QEFinalStage
public import PseudoExpSection2.Relativize
import all Section2.ConvexLanguage

/-!
# The embedding of `K` in the quantifier-elimination proof

Let `σ : 𝕊 ↪ 𝕌` be an embedding of an `L_TK`-substructure of a model `N` of `TKVF` into a
sufficiently saturated model `V`. Since `T_exp` eliminates quantifiers (it is epigenous), the
restriction of `σ` to `K(𝕊)` extends to an `L_exp`-embedding of `K(N)` into `K(V)`
(`exists_rho`). The saturation needed for this is that of `K(V)` as an `L_exp`-structure. It
follows from the saturation of `V` by relativizing formulas to `K` (`isSat_of_relativize`).

The resulting map `ρ` is partial elementary on `K(N)` in `L_T`, because `T` eliminates
quantifiers, and it commutes with `exp` and `log` on `K(N)`. It is the input of the construction
(★) (`Star`).
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 Cardinal

universe u

/-! ### Saturation of a relativized structure -/

section Relativize

variable {L₁ L₂ : Language.{u, u}} (g : L₁ →ᴸ L₂) (P : L₂.Relations 1) {M : Type u}
  [L₂.Structure M] {S : Set M} [L₁.Structure S]

/-- If `S ⊆ M` is defined by `P` and carries the structure induced along `g`, then `S` is as
saturated as `M`. -/
theorem isSat_of_relativize (hP : ∀ x : M, RelMap P ![x] ↔ x ∈ S)
    (hfun : ∀ {n} (f : L₁.Functions n) (x : Fin n → S),
      ((funMap f x : S) : M) = funMap (g.onFunction f) (fun i => (x i : M)))
    (hrel : ∀ {n} (r : L₁.Relations n) (x : Fin n → S),
      RelMap r x ↔ RelMap (g.onRelation r) (fun i => (x i : M)))
    {κ : Cardinal.{u}} (hsat : SaturatedExtension.IsSat (L := L₂) M κ) :
    SaturatedExtension.IsSat (L := L₁) S κ := by
  classical
  intro α v hα n p hp
  let img : Set (L₂.BoundedFormula α n) := relativizeMap g P '' p
  let kf : Fin n → L₂.BoundedFormula α n := fun i => P.boundedFormula₁ (Term.var (Sum.inr i))
  let p' : Set (L₂.BoundedFormula α n) := img ∪ Set.range kf
  let v' : α → M := fun a => (v a : M)
  have hkf : ∀ (i : Fin n) (y : Fin n → M), (kf i).Realize v' y ↔ y i ∈ S := by
    intro i y
    simp only [kf, BoundedFormula.realize_rel₁, Term.realize_var, Sum.elim_inr]
    exact hP _
  have hrelz : ∀ (φ : L₁.BoundedFormula α n) (x : Fin n → S),
      (relativizeMap g P φ).Realize v' (fun i => (x i : M)) ↔ φ.Realize v x :=
    fun φ x => realize_relativizeMap g P hP hfun hrel φ v x
  have hfin : SaturatedExtension.FinSat (L := L₂) v' p' := by
    intro l hl
    let pre : L₂.BoundedFormula α n → Option (L₁.BoundedFormula α n) := fun ψ =>
      if h : ψ ∈ img then some (Classical.choose h) else none
    obtain ⟨x, hx⟩ := hp (l.filterMap pre) (by
      intro φ hφ
      obtain ⟨ψ, -, hψ⟩ := List.mem_filterMap.mp hφ
      simp only [pre] at hψ
      split_ifs at hψ with h
      cases hψ
      exact (Classical.choose_spec h).1)
    refine ⟨fun i => (x i : M), fun ψ hψ => ?_⟩
    rcases hl ψ hψ with h | ⟨i, rfl⟩
    · have hspec := Classical.choose_spec h
      rw [← hspec.2, hrelz]
      exact hx _ (List.mem_filterMap.mpr ⟨ψ, hψ, by simp only [pre, dite_eq_left h]⟩)
    · exact (hkf i _).mpr (x i).2
  obtain ⟨y, hy⟩ := hsat α v' hα p' hfin
  have hyS : ∀ i, y i ∈ S := fun i => (hkf i y).mp (hy _ (Or.inr ⟨i, rfl⟩))
  refine ⟨fun i => ⟨y i, hyS i⟩, fun φ hφ => ?_⟩
  exact (hrelz φ _).mp (hy _ (Or.inl ⟨φ, hφ, rfl⟩))

end Relativize

theorem isSat_mono {L : Language.{u, u}} {M : Type u} [L.Structure M] {κ κ' : Cardinal.{u}}
    (h : SaturatedExtension.IsSat (L := L) M κ) (hκ : κ' ≤ κ) :
    SaturatedExtension.IsSat (L := L) M κ' :=
  fun α v hα => h α v (lt_of_lt_of_le hα hκ)

/-! ### Embeddings of `L_TK`-substructures -/

section Embeddings

variable {L : Language.{u, u}} {N V : Type*} [(LTK L).Structure N] [(LTK L).Structure V]
  {S : (LTK L).Substructure N}

theorem tkFun_mem (s' : TKFunctions 1) {x : N} (hx : x ∈ S) : tkFun L s' x ∈ S :=
  S.fun_mem (tkSym L s') ![x] (fun i => by fin_cases i; exact hx)

theorem tkK_embedding_iff (σ : S ↪[LTK L] V) (x : S) : tkK L (σ x) ↔ tkK L (x : N) := by
  have := σ.map_rel (kSym L) ![x]
  rw [show (σ ∘ ![x]) = ![σ x] from fin_one_eq_vec _] at this
  rw [show tkK L (σ x) = RelMap (kSym L) ![σ x] from rfl, this]
  show RelMap (kSym L) (fun i => ((![x] i : S) : N)) ↔ _
  rw [show (fun i => ((![x] i : S) : N)) = ![(x : N)] from fin_one_eq_vec _]
  rfl

theorem tkFun_embedding (σ : S ↪[LTK L] V) (s' : TKFunctions 1) (x : S) :
    σ ⟨tkFun L s' (x : N), tkFun_mem s' x.2⟩ = tkFun L s' (σ x) := by
  have := σ.map_fun (tkSym L s') ![x]
  rw [show (σ ∘ ![x]) = ![σ x] from fin_one_eq_vec _] at this
  show σ _ = funMap (tkSym L s') ![σ x]
  rw [← this]
  congr 1
  apply Subtype.ext
  show tkFun L s' (x : N) = funMap (tkSym L s') (fun i => ((![x] i : S) : N))
  rw [show (fun i => ((![x] i : S) : N)) = ![(x : N)] from fin_one_eq_vec _]
  rfl

section Reduct

variable [L.Structure N] [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn N] [L.Structure V]
  [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn V]

/-- An `L_TK`-substructure as an `L_T`-substructure. -/
@[expose] def toLSub (S : (LTK L).Substructure N) : L.Substructure N where
  carrier := S
  fun_mem := fun {_} f x hx => by
    rw [← (LHom.sumInl : L →ᴸ LTK L).map_onFunction (M := N) f x]
    exact S.fun_mem _ x hx

/-- An `L_TK`-embedding as an `L_T`-embedding. -/
@[expose] noncomputable def toLEmb (σ : S ↪[LTK L] V) : toLSub S ↪[L] V where
  toFun x := σ ⟨x, x.2⟩
  inj' a b h := Subtype.ext (congrArg Subtype.val (σ.injective h))
  map_fun' {n} f x := by
    have h1 := σ.map_fun ((LHom.sumInl : L →ᴸ LTK L).onFunction f) (fun i => ⟨x i, (x i).2⟩)
    have h2 : (⟨funMap f (fun i => (x i : N)), (toLSub S).fun_mem f _ (fun i => (x i).2)⟩ : S) =
        funMap ((LHom.sumInl : L →ᴸ LTK L).onFunction f) (fun i => (⟨x i, (x i).2⟩ : S)) :=
      Subtype.ext ((LHom.sumInl : L →ᴸ LTK L).map_onFunction (M := N) f _).symm
    show σ ⟨funMap f (fun i => (x i : N)), _⟩ = funMap f (fun i => σ ⟨x i, (x i).2⟩)
    rw [h2, h1, (LHom.sumInl : L →ᴸ LTK L).map_onFunction (M := V)]
    rfl
  map_rel' {n} r x := by
    have h1 := σ.map_rel ((LHom.sumInl : L →ᴸ LTK L).onRelation r) (fun i => ⟨x i, (x i).2⟩)
    rw [(LHom.sumInl : L →ᴸ LTK L).map_onRelation (M := V)] at h1
    show RelMap r (fun i => σ ⟨x i, (x i).2⟩) ↔ RelMap r (fun i => (x i : N))
    rw [← (LHom.sumInl : L →ᴸ LTK L).map_onRelation (M := N) r]
    exact h1

theorem toLEmb_apply (σ : S ↪[LTK L] V) (x : toLSub S) : toLEmb σ x = σ ⟨x, x.2⟩ := rfl

end Reduct

end Embeddings

/-! ### The map `ρ` -/

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {Texp : (Lexp L).Theory}
  {N V : Type u} [L.Structure N] [(LTK L).Structure N] [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn N]
  [L.Structure V] [(LTK L).Structure V] [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn V]
  [Field N] [LinearOrder N] [IsStrictOrderedRing N] [Field V] [LinearOrder V]
  [IsStrictOrderedRing V]

/-- The `K`-structure of a model of `TKVF`: `K` with its `L_exp`-structure. The sentences of
`T_exp`, relativized to `K`, hold in `N` exactly when they hold in `K`. -/
theorem kExp_setup (hT : Hypogenous T E) (hFN : InterpretsOrderedFieldTerms (A := N) hT.terms)
    (hN : N ⊨ TKVF hT Texp) :
    ∃ (hcl : ∀ {n} (f : L.Functions n) (x : Fin n → N), (∀ i, x i ∈ {x : N | tkK L x}) →
        funMap f x ∈ {x : N | tkK L x})
      (hex : ∀ x ∈ {x : N | tkK L x}, tkFun L .exp x ∈ {x : N | tkK L x})
      (hlo : ∀ x ∈ {x : N | tkK L x}, tkFun L .log x ∈ {x : N | tkK L x}),
      @Theory.Model (Lexp L) {x : N | tkK L x}
        (expStructureOn {x : N | tkK L x} hcl (tkFun L .exp) (tkFun L .log) hex hlo) Texp ∧
      (0 : N) ∈ {x : N | tkK L x} := by
  have hPN := (models_TKVF_iff_props hT Texp hFN).mp hN
  exact ⟨fun f x hx => hPN.closed f x hx, fun x hx => hPN.single .expMem x hx,
    fun x hx => hPN.single .logMem x hx,
    models_K_of_relTexp _ _ _ _ (fun _ => Iff.rfl) hPN.relTexp,
    (kSubfield hFN hPN.closed).zero_mem⟩

/-- The construction of `ρ` from a relation `G₀` between `K(N)` and `K(V)` that is partial
elementary in `L_exp` (stated with formulas relativized to `K`): `G₀` extends to a map
`ρ : N → V` that maps `K(N)` into `K(V)`, is partial elementary on `K(N)` in `L_T`, and commutes
with `exp` and `log` on `K(N)`. -/
theorem exists_rho_of_relPE (hT : Hypogenous T E) [Nonempty N] [Nonempty V]
    (hFN : InterpretsOrderedFieldTerms (A := N) hT.terms)
    (hFV : InterpretsOrderedFieldTerms (A := V) hT.terms)
    (hN : N ⊨ TKVF hT Texp) (hV : V ⊨ TKVF hT Texp)
    (hsat : SaturatedExtension.IsSat (L := LTK L) V (Order.succ (max ℵ₀ (Cardinal.mk N))))
    (G₀ : Set (N × V)) (hG₀K : ∀ p ∈ G₀, tkK L p.1 ∧ tkK L p.2)
    (hG₀ : ∀ {n} (φ : (Lexp L).Formula (Fin n)) (x : Fin n → N × V), (∀ i, x i ∈ G₀) →
      (Formula.Realize (relativizeMap (expToTK L) (kSym L) φ) (Prod.fst ∘ x) ↔
        Formula.Realize (relativizeMap (expToTK L) (kSym L) φ) (Prod.snd ∘ x))) :
    ∃ ρ : N → V, (∀ c, tkK L c → tkK L (ρ c)) ∧
      (∀ {n} (φ : L.Formula (Fin n)) (ks : Fin n → N), (∀ i, tkK L (ks i)) →
        (φ.Realize ks ↔ φ.Realize (ρ ∘ ks))) ∧
      (∀ p ∈ G₀, ρ p.1 = p.2) ∧
      (∀ c, tkK L c → ρ (tkFun L .exp c) = tkFun L .exp (ρ c)) ∧
      (∀ c, tkK L c → ρ (tkFun L .log c) = tkFun L .log (ρ c)) := by
  classical
  have hPN := (models_TKVF_iff_props hT Texp hFN).mp hN
  have hPV := (models_TKVF_iff_props hT Texp hFV).mp hV
  have : N ⊨ T := hPN.models_T
  have : V ⊨ T := hPV.models_T
  -- the `K`-structures
  let KN : Set N := {x | tkK L x}
  let KV : Set V := {x | tkK L x}
  obtain ⟨hclN, hexN, hloN, hKN, h0N⟩ := kExp_setup hT hFN hN
  obtain ⟨hclV, hexV, hloV, hKV, h0V⟩ := kExp_setup hT hFV hV
  let _ : (Lexp L).Structure KN := expStructureOn KN hclN (tkFun L .exp) (tkFun L .log) hexN hloN
  let _ : (Lexp L).Structure KV := expStructureOn KV hclV (tkFun L .exp) (tkFun L .log) hexV hloV
  have : Nonempty KN := ⟨⟨0, h0N⟩⟩
  have : Nonempty KV := ⟨⟨0, h0V⟩⟩
  obtain ⟨hfunN, hrelN⟩ := expStructureOn_compat KN hclN hexN hloN
  obtain ⟨hfunV, hrelV⟩ := expStructureOn_compat KV hclV hexV hloV
  -- saturation of `K(V)`
  have hsatK : SaturatedExtension.IsSat (L := Lexp L) KV
      (Order.succ (max ℵ₀ (Cardinal.mk KN))) :=
    isSat_mono (isSat_of_relativize (expToTK L) (kSym L) (S := KV) (fun _ => Iff.rfl) hfunV
      hrelV hsat) (Order.succ_le_succ (max_le_max le_rfl (Cardinal.mk_set_le KN)))
  -- `G₀` as a relation between the `K`-structures
  let G₀' : Set (KN × KV) := {q | ((q.1 : N), (q.2 : V)) ∈ G₀}
  have hG₀' : PE2 (L := Lexp L) G₀' := by
    intro n φ x hx
    have h := hG₀ φ (fun i => (((x i).1 : N), ((x i).2 : V))) hx
    have e₁ : Formula.Realize (relativizeMap (expToTK L) (kSym L) φ) (fun i => ((x i).1 : N)) ↔
        φ.Realize (Prod.fst ∘ x) := by
      have := realize_relativizeMap (expToTK L) (kSym L) (S := KN) (fun _ => Iff.rfl) hfunN
        hrelN φ (Prod.fst ∘ x) (default : Fin 0 → KN)
      rw [Subsingleton.elim (fun i => ((default : Fin 0 → KN) i : N)) default] at this
      exact this
    have e₂ : Formula.Realize (relativizeMap (expToTK L) (kSym L) φ) (fun i => ((x i).2 : V)) ↔
        φ.Realize (Prod.snd ∘ x) := by
      have := realize_relativizeMap (expToTK L) (kSym L) (S := KV) (fun _ => Iff.rfl) hfunV
        hrelV φ (Prod.snd ∘ x) (default : Fin 0 → KV)
      rw [Subsingleton.elim (fun i => ((default : Fin 0 → KV) i : V)) default] at this
      exact this
    exact e₁.symm.trans (h.trans e₂)
  obtain ⟨τK, hτK⟩ := exists_elementaryEmbedding_of_PE2 hsatK hG₀'
  let ρ : N → V := fun c => if h : c ∈ KN then ((τK ⟨c, h⟩ : KV) : V) else 0
  have hρ : ∀ c (h : c ∈ KN), ρ c = ((τK ⟨c, h⟩ : KV) : V) := fun c h => dite_eq_left h
  refine ⟨ρ, fun c hc => by rw [hρ c hc]; exact (τK ⟨c, hc⟩).2, ?_, ?_, ?_, ?_⟩
  · -- partial elementarity on `K`, by quantifier elimination in `T`
    intro n φ ks hks
    let _ : L.Structure KN := (LHom.sumInl : L →ᴸ Lexp L).reduct KN
    let i : KN ↪[L] N :=
      { toFun := Subtype.val
        inj' := Subtype.val_injective
        map_fun' := fun f x => rfl
        map_rel' := fun r x => Iff.rfl }
    let j : KN ↪[L] V :=
      { toFun := fun x => ((τK x : KV) : V)
        inj' := fun a b h => τK.injective (Subtype.ext h)
        map_fun' := fun f x => congrArg Subtype.val (τK.map_fun (Sum.inl f) x)
        map_rel' := fun r x => τK.map_rel (Sum.inl r) x }
    let xs : Fin n → KN := fun k => ⟨ks k, hks k⟩
    have h := partialElementaryOfQE hT.qe i j φ xs
    have e₁ : i ∘ xs = ks := rfl
    have e₂ : j ∘ xs = ρ ∘ ks := funext fun k => (hρ (ks k) (hks k)).symm
    rwa [e₁, e₂] at h
  · intro p hp
    rw [hρ p.1 (hG₀K p hp).1]
    exact congrArg Subtype.val (hτK (⟨p.1, (hG₀K p hp).1⟩, ⟨p.2, (hG₀K p hp).2⟩) hp)
  · intro c hc
    rw [hρ _ (hexN c hc), hρ c hc]
    exact congrArg Subtype.val (τK.map_fun (Sum.inr ExpLogFunctions.exp) ![⟨c, hc⟩])
  · intro c hc
    rw [hρ _ (hloN c hc), hρ c hc]
    exact congrArg Subtype.val (τK.map_fun (Sum.inr ExpLogFunctions.log) ![⟨c, hc⟩])

/-- The first stage of the proof of Theorem 2.5: `σ` restricted to `K` extends to all of `K(N)`,
as a map `ρ : N → V` that maps `K(N)` into `K(V)`, is partial elementary on `K(N)` in `L_T`, and
commutes with `exp` and `log` on `K(N)`. -/
theorem exists_rho (hT : Hypogenous T E) (hexp : Epigenous T Texp hT.terms) [Nonempty N]
    [Nonempty V] (hFN : InterpretsOrderedFieldTerms (A := N) hT.terms)
    (hFV : InterpretsOrderedFieldTerms (A := V) hT.terms)
    (hN : N ⊨ TKVF hT Texp) (hV : V ⊨ TKVF hT Texp)
    (hsat : SaturatedExtension.IsSat (L := LTK L) V (Order.succ (max ℵ₀ (Cardinal.mk N))))
    (S : (LTK L).Substructure N) (σ : S ↪[LTK L] V) :
    ∃ ρ : N → V, (∀ c, tkK L c → tkK L (ρ c)) ∧
      (∀ {n} (φ : L.Formula (Fin n)) (ks : Fin n → N), (∀ i, tkK L (ks i)) →
        (φ.Realize ks ↔ φ.Realize (ρ ∘ ks))) ∧
      (∀ s : S, tkK L (s : N) → ρ s = σ s) ∧
      (∀ c, tkK L c → ρ (tkFun L .exp c) = tkFun L .exp (ρ c)) ∧
      (∀ c, tkK L c → ρ (tkFun L .log c) = tkFun L .log (ρ c)) := by
  classical
  -- the `K`-structures
  let KN : Set N := {x | tkK L x}
  let KV : Set V := {x | tkK L x}
  obtain ⟨hclN, hexN, hloN, hKN, h0N⟩ := kExp_setup hT hFN hN
  obtain ⟨hclV, hexV, hloV, hKV, h0V⟩ := kExp_setup hT hFV hV
  let _ : (Lexp L).Structure KN := expStructureOn KN hclN (tkFun L .exp) (tkFun L .log) hexN hloN
  let _ : (Lexp L).Structure KV := expStructureOn KV hclV (tkFun L .exp) (tkFun L .log) hexV hloV
  have : Nonempty KN := ⟨⟨0, h0N⟩⟩
  have : Nonempty KV := ⟨⟨0, h0V⟩⟩
  obtain ⟨hfunN, hrelN⟩ := expStructureOn_compat KN hclN hexN hloN
  obtain ⟨hfunV, hrelV⟩ := expStructureOn_compat KV hclV hexV hloV
  -- `σ` on `K(𝕊)`
  let SK : (Lexp L).Substructure KN :=
    { carrier := {x | (x : N) ∈ S}
      fun_mem := by
        intro n f x hx
        rcases f with f | f
        · exact (toLSub S).fun_mem f (fun i => (x i : N)) hx
        · cases f
          · exact tkFun_mem .exp (hx 0)
          · exact tkFun_mem .log (hx 0) }
  let σK : SK ↪[Lexp L] KV :=
    { toFun := fun y => ⟨σ ⟨((y : KN) : N), y.2⟩, (tkK_embedding_iff σ _).mpr (y : KN).2⟩
      inj' := by
        intro a b h
        have h' : σ ⟨((a : KN) : N), a.2⟩ = σ ⟨((b : KN) : N), b.2⟩ := congrArg Subtype.val h
        have h2 := Subtype.ext_iff.mp (σ.injective h')
        exact Subtype.ext (Subtype.ext h2)
      map_fun' := by
        intro n f x
        rcases f with f | f
        · apply Subtype.ext
          exact (toLEmb σ).map_fun f (fun i => ⟨((x i : KN) : N), (x i).2⟩)
        · cases f
          · apply Subtype.ext
            exact tkFun_embedding σ .exp ⟨((x 0 : KN) : N), (x 0).2⟩
          · apply Subtype.ext
            exact tkFun_embedding σ .log ⟨((x 0 : KN) : N), (x 0).2⟩
      map_rel' := by
        intro n r x
        rcases r with r | r
        · exact (toLEmb σ).map_rel r (fun i => ⟨((x i : KN) : N), (x i).2⟩)
        · exact r.elim }
  have : KN ⊨ Texp := hKN
  have : KV ⊨ Texp := hKV
  -- the graph of `σ` on `K(𝕊)` is partial elementary in `L_exp`, by QE of `T_exp`
  let G₀ : Set (N × V) := {p | ∃ s : S, tkK L (s : N) ∧ p = ((s : N), σ s)}
  have hG₀K : ∀ p ∈ G₀, tkK L p.1 ∧ tkK L p.2 := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨hs, (tkK_embedding_iff σ s).mpr hs⟩
  have hG₀ : ∀ {n} (φ : (Lexp L).Formula (Fin n)) (x : Fin n → N × V), (∀ i, x i ∈ G₀) →
      (Formula.Realize (relativizeMap (expToTK L) (kSym L) φ) (Prod.fst ∘ x) ↔
        Formula.Realize (relativizeMap (expToTK L) (kSym L) φ) (Prod.snd ∘ x)) := by
    intro n φ x hx
    choose s hs hxs using hx
    let y : Fin n → SK := fun i => ⟨⟨s i, hs i⟩, (s i).2⟩
    have h := partialElementaryOfQE hexp.qe SK.subtype σK φ y
    have e₁ : Formula.Realize (relativizeMap (expToTK L) (kSym L) φ) (Prod.fst ∘ x) ↔
        φ.Realize (SK.subtype ∘ y) := by
      have := realize_relativizeMap (expToTK L) (kSym L) (S := KN) (fun _ => Iff.rfl) hfunN
        hrelN φ (SK.subtype ∘ y) (default : Fin 0 → KN)
      rw [Subsingleton.elim (fun i => ((default : Fin 0 → KN) i : N)) default] at this
      have e : Prod.fst ∘ x = fun i => (((SK.subtype ∘ y) i : KN) : N) :=
        funext fun i => by rw [Function.comp_apply, hxs i]; rfl
      rw [e]
      exact this
    have e₂ : Formula.Realize (relativizeMap (expToTK L) (kSym L) φ) (Prod.snd ∘ x) ↔
        φ.Realize (σK ∘ y) := by
      have := realize_relativizeMap (expToTK L) (kSym L) (S := KV) (fun _ => Iff.rfl) hfunV
        hrelV φ (σK ∘ y) (default : Fin 0 → KV)
      rw [Subsingleton.elim (fun i => ((default : Fin 0 → KV) i : V)) default] at this
      have e : Prod.snd ∘ x = fun i => (((σK ∘ y) i : KV) : V) :=
        funext fun i => by rw [Function.comp_apply, hxs i]; rfl
      rw [e]
      exact this
    exact e₁.trans (h.trans e₂.symm)
  obtain ⟨ρ, hρK, hρpe, hρG, hρexp, hρlog⟩ :=
    exists_rho_of_relPE hT hFN hFV hN hV hsat G₀ hG₀K hG₀
  exact ⟨ρ, hρK, hρpe, fun s hs => hρG _ ⟨s, hs, rfl⟩, hρexp, hρlog⟩

/-- Relativized sentences of `L_exp` hold in a model of `TKVF` exactly when `T_exp` proves them,
since `T_exp` is complete. -/
theorem realize_relativize_fin0_iff (hT : Hypogenous T E) (hexp : Epigenous T Texp hT.terms)
    (hFN : InterpretsOrderedFieldTerms (A := N) hT.terms) (hN : N ⊨ TKVF hT Texp)
    (φ : (Lexp L).Formula (Fin 0)) (v : Fin 0 → N) :
    Formula.Realize (relativizeMap (expToTK L) (kSym L) φ) v ↔
      Texp ⊨ᵇ (φ.relabel (Fin.elim0 : Fin 0 → Empty) : (Lexp L).Sentence) := by
  let KN : Set N := {x | tkK L x}
  obtain ⟨hclN, hexN, hloN, hKN, h0N⟩ := kExp_setup hT hFN hN
  let _ : (Lexp L).Structure KN := expStructureOn KN hclN (tkFun L .exp) (tkFun L .log) hexN hloN
  have : Nonempty KN := ⟨⟨0, h0N⟩⟩
  have : KN ⊨ Texp := hKN
  obtain ⟨hfunN, hrelN⟩ := expStructureOn_compat KN hclN hexN hloN
  have h := realize_relativizeMap (expToTK L) (kSym L) (S := KN) (fun _ => Iff.rfl) hfunN hrelN φ
    (default : Fin 0 → KN) (default : Fin 0 → KN)
  rw [Subsingleton.elim (fun i => ((default : Fin 0 → KN) i : N)) default] at h
  rw [Subsingleton.elim v default]
  refine h.trans ?_
  rw [← Theory.IsComplete.realize_sentence_iff hexp.complete _ KN]
  show BoundedFormula.Realize φ default default ↔ Formula.Realize (φ.relabel Fin.elim0) default
  rw [Formula.realize_relabel, Subsingleton.elim (default ∘ Fin.elim0) default]
  rfl

end PseudoExp.Section2
