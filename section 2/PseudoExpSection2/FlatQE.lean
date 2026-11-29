module

public import PseudoExpSection2.Completeness
public import PseudoExpSection2.FlatSyntax
public import PseudoExpSection2.FlatCompactness
import all Section2.ConvexLanguage

/-!
# Theorem 2.5 and Corollary 2.6: `TCVF^♭` eliminates quantifiers, is complete, has a prime model

The models of `TCVF^♭` are read through `TKVF` (`FlatSyntax`): a model `M` of `TKVF` carries the
`TCVF^♭`-model `M^♭` with `Γ = K`.

**Theorem 2.5** (`theorem_2_5`): every formula of `L_TΓ^♭` is equivalent, in all models, to a
quantifier-free one. The proof is the Shoenfield test of the paper, in the following form. Let
`x` in `N` and `y` in `V` have the same quantifier-free `L_TΓ^♭`-type, with `V` sufficiently
saturated.

1. On the set `A` of values at `x` of the `VF`-terms of `L_TΓ^♭`, the map `t(x) ↦ t(y)` is well
   defined, and an `L_T`-embedding `σ`. Its restriction to `K` is an `L_exp`-embedding, so it
   extends to an `L_exp`-embedding `ρ` of `K(N)` (`exists_rho_of_set`, from quantifier elimination
   in `T_exp`).
2. The graph of `σ` satisfies the invariants of the construction (★) (`Good`). The domain `A` is
   not closed under the `π` of `L_TK`, which applies to all of `K`; but it is closed under `π` of
   values, since a value `vv(t)` is a term of sort `Γ`, and that is what the invariants require.
   This is where `TCVF^♭` differs from `TKVF`: the first stage of the paper, which adds the
   points of `K(𝕊) \ acπ(Γ(𝕊))`, is carried out by `ρ` and (★).
3. (★) and the final stage give an `L_TK`-embedding `τ : N ↪ V` with `τ(x) = y`
   (`exists_embedding_of_sameFQF`). Since `TKVF` eliminates quantifiers (Theorem 2.13), `τ` is
   elementary, so `x` and `y` satisfy the same `L_TΓ^♭`-formulas.

Compactness (`exists_equiv_of_determinedQ`) then gives the quantifier-free equivalent.

**Corollary 2.6** (`corollary_2_6_complete`, `corollary_2_6_prime`): any two models satisfy the
same sentences of `L_TΓ^♭`, and the prime model of `TKVF` gives a prime model of `TCVF^♭`.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 Cardinal

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {Texp : (Lexp L).Theory}

/-! ### `ρ` from a set closed under `L_T`, `exp`, `log` -/

section Rho

variable {N V : Type u} [L.Structure N] [(LTK L).Structure N]
  [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn N] [L.Structure V] [(LTK L).Structure V]
  [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn V]
  [Field N] [LinearOrder N] [IsStrictOrderedRing N] [Field V] [LinearOrder V]
  [IsStrictOrderedRing V]

/-- The first stage of the proof of Theorem 2.5 for a map `σ₀` defined on a set `A` closed under
the symbols of `L_T`, `exp` and `log`, which is an `L_exp`-embedding on `A ∩ K`: it extends to a
map `ρ` that maps `K(N)` into `K(V)`, is partial elementary on `K(N)` in `L_T`, and commutes with
`exp` and `log` on `K(N)`. -/
theorem exists_rho_of_set (hT : Hypogenous T E) (hexp : Epigenous T Texp hT.terms) [Nonempty N]
    [Nonempty V] (hFN : InterpretsOrderedFieldTerms (A := N) hT.terms)
    (hFV : InterpretsOrderedFieldTerms (A := V) hT.terms)
    (hN : N ⊨ TKVF hT Texp) (hV : V ⊨ TKVF hT Texp)
    (hsat : SaturatedExtension.IsSat (L := LTK L) V (Order.succ (max ℵ₀ (Cardinal.mk N))))
    (A : Set N) (σ₀ : N → V)
    (hAf : ∀ {n} (f : L.Functions n) (x : Fin n → N), (∀ i, x i ∈ A) → funMap f x ∈ A)
    (hAe : ∀ x ∈ A, tkFun L .exp x ∈ A) (hAl : ∀ x ∈ A, tkFun L .log x ∈ A)
    (hσK : ∀ x ∈ A, tkK L x → tkK L (σ₀ x))
    (hσinj : ∀ x ∈ A, ∀ y ∈ A, σ₀ x = σ₀ y → x = y)
    (hσf : ∀ {n} (f : L.Functions n) (x : Fin n → N), (∀ i, x i ∈ A) →
      σ₀ (funMap f x) = funMap f (σ₀ ∘ x))
    (hσr : ∀ {n} (r : L.Relations n) (x : Fin n → N), (∀ i, x i ∈ A) →
      (RelMap r (σ₀ ∘ x) ↔ RelMap r x))
    (hσe : ∀ x ∈ A, σ₀ (tkFun L .exp x) = tkFun L .exp (σ₀ x))
    (hσl : ∀ x ∈ A, σ₀ (tkFun L .log x) = tkFun L .log (σ₀ x)) :
    ∃ ρ : N → V, (∀ c, tkK L c → tkK L (ρ c)) ∧
      (∀ {n} (φ : L.Formula (Fin n)) (ks : Fin n → N), (∀ i, tkK L (ks i)) →
        (φ.Realize ks ↔ φ.Realize (ρ ∘ ks))) ∧
      (∀ x ∈ A, tkK L x → ρ x = σ₀ x) ∧
      (∀ c, tkK L c → ρ (tkFun L .exp c) = tkFun L .exp (ρ c)) ∧
      (∀ c, tkK L c → ρ (tkFun L .log c) = tkFun L .log (ρ c)) := by
  classical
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
  let SK : (Lexp L).Substructure KN :=
    { carrier := {x | (x : N) ∈ A}
      fun_mem := by
        intro n f x hx
        rcases f with f | f
        · exact hAf f (fun i => (x i : N)) hx
        · cases f
          · exact hAe _ (hx 0)
          · exact hAl _ (hx 0) }
  let σK : SK ↪[Lexp L] KV :=
    { toFun := fun y => ⟨σ₀ ((y : KN) : N), hσK _ y.2 (y : KN).2⟩
      inj' := by
        intro a b h
        have h' : σ₀ ((a : KN) : N) = σ₀ ((b : KN) : N) := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext (hσinj _ a.2 _ b.2 h'))
      map_fun' := by
        intro n f x
        rcases f with f | f
        · apply Subtype.ext
          exact hσf f (fun i => ((x i : KN) : N)) (fun i => (x i).2)
        · cases f
          · apply Subtype.ext
            exact hσe _ (x 0).2
          · apply Subtype.ext
            exact hσl _ (x 0).2
      map_rel' := by
        intro n r x
        rcases r with r | r
        · exact hσr r (fun i => ((x i : KN) : N)) (fun i => (x i).2)
        · exact r.elim }
  have : KN ⊨ Texp := hKN
  have : KV ⊨ Texp := hKV
  let G₀ : Set (N × V) := {p | p.1 ∈ A ∧ tkK L p.1 ∧ p.2 = σ₀ p.1}
  have hG₀K : ∀ p ∈ G₀, tkK L p.1 ∧ tkK L p.2 := by
    intro p hp
    obtain ⟨ha, hk, hb⟩ := hp
    exact ⟨hk, hb ▸ hσK p.1 ha hk⟩
  have hG₀ : ∀ {n} (φ : (Lexp L).Formula (Fin n)) (x : Fin n → N × V), (∀ i, x i ∈ G₀) →
      (Formula.Realize (relativizeMap (expToTK L) (kSym L) φ) (Prod.fst ∘ x) ↔
        Formula.Realize (relativizeMap (expToTK L) (kSym L) φ) (Prod.snd ∘ x)) := by
    intro n φ x hx
    let y : Fin n → SK := fun i => ⟨⟨(x i).1, (hx i).2.1⟩, (hx i).1⟩
    have h := partialElementaryOfQE hexp.qe SK.subtype σK φ y
    have e₁ : Formula.Realize (relativizeMap (expToTK L) (kSym L) φ) (Prod.fst ∘ x) ↔
        φ.Realize (SK.subtype ∘ y) := by
      have := realize_relativizeMap (expToTK L) (kSym L) (S := KN) (fun _ => Iff.rfl) hfunN
        hrelN φ (SK.subtype ∘ y) (default : Fin 0 → KN)
      rw [Subsingleton.elim (fun i => ((default : Fin 0 → KN) i : N)) default] at this
      exact this
    have e₂ : Formula.Realize (relativizeMap (expToTK L) (kSym L) φ) (Prod.snd ∘ x) ↔
        φ.Realize (σK ∘ y) := by
      have := realize_relativizeMap (expToTK L) (kSym L) (S := KV) (fun _ => Iff.rfl) hfunV
        hrelV φ (σK ∘ y) (default : Fin 0 → KV)
      rw [Subsingleton.elim (fun i => ((default : Fin 0 → KV) i : V)) default] at this
      have e : Prod.snd ∘ x = fun i => (((σK ∘ y) i : KV) : V) :=
        funext fun i => (hx i).2.2
      rw [e]
      exact this
    exact e₁.trans (h.trans e₂.symm)
  obtain ⟨ρ, hρK, hρpe, hρG, hρexp, hρlog⟩ :=
    exists_rho_of_relPE hT hFN hFV hN hV hsat G₀ hG₀K hG₀
  exact ⟨ρ, hρK, hρpe, fun x hx hk => hρG (x, σ₀ x) ⟨hx, hk, rfl⟩, hρexp, hρlog⟩

end Rho

/-! ### Tuples with the same quantifier-free `L_TΓ^♭`-type -/

theorem SignedValuedData.ac_π_of_mem {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    (D : SignedValuedData M) {c : M} (hc : c ∈ D.K) : D.ac (D.π c) = c := by
  by_cases h0 : c = 0
  · rw [h0, D.π_zero, D.ac_zero]
  · exact D.ac_π c hc h0

theorem SignedValuedData.ac_π_vv {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    (D : SignedValuedData M) (z : M) : D.ac (D.π (D.vv z)) = D.vv z := by
  by_cases h0 : z = 0
  · rw [h0, D.vv_zero, D.π_zero, D.ac_zero]
  · exact D.ac_π_of_mem (D.vv_mem z h0)

theorem tkK_elementary {M N : Type*} [(LTK L).Structure M] [(LTK L).Structure N]
    (e : M ↪ₑ[LTK L] N) (x : M) : tkK L (e x) ↔ tkK L x := by
  have := e.toEmbedding.map_rel (kSym L) ![x]
  rw [show (e.toEmbedding ∘ ![x]) = ![e x] from fin_one_eq_vec _] at this
  exact this

/-- The extension step of Theorem 2.5: tuples with the same quantifier-free `L_TΓ^♭`-type, the
`Γ`-coordinates in `K`, are matched by an `L_TK`-embedding into a sufficiently saturated model.
Assumes the cited hypotheses of Theorem 2.13. -/
theorem exists_embedding_of_sameFQF (hT : Hypogenous T E) (hexp : Epigenous T Texp hT.terms)
    {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    {N V : Type u} [(LTK L).Structure N] [(LTK L).Structure V] [Nonempty N] [Nonempty V]
    (hN : N ⊨ TKVF hT Texp) (hV : V ⊨ TKVF hT Texp)
    (hsat : SaturatedExtension.IsSat (L := LTK L) V (Order.succ (max ℵ₀ (Cardinal.mk N))))
    {nv ng : ℕ} (xv : Fin nv → N) (xg : Fin ng → N) (yv : Fin nv → V) (yg : Fin ng → V)
    (hxg : ∀ j, tkK L (xg j)) (hyg : ∀ j, tkK L (yg j))
    (h : ∀ θ : FForm L nv ng, θ.IsQF → (θ.Realize xv xg ↔ θ.Realize yv yg)) :
    ∃ τ : N ↪[LTK L] V, (∀ i, τ (xv i) = yv i) ∧ ∀ j, τ (xg j) = yg j := by
  classical
  let _ : L.Structure N := (LHom.sumInl : L →ᴸ LTK L).reduct N
  let _ : L.Structure V := (LHom.sumInl : L →ᴸ LTK L).reduct V
  obtain ⟨_, _, _, hFN⟩ := hasOrderedFieldStructure_of_models_TKVF hT hN
  obtain ⟨_, _, _, hFV⟩ := hasOrderedFieldStructure_of_models_TKVF hT hV
  let _ : TopologicalSpace N := Preorder.topology N
  have : OrderTopology N := ⟨rfl⟩
  let _ : TopologicalSpace V := Preorder.topology V
  have : OrderTopology V := ⟨rfl⟩
  have hPN := (models_TKVF_iff_props hT Texp hFN).mp hN
  have hPV := (models_TKVF_iff_props hT Texp hFV).mp hV
  let DN := TKVFModel.ofProps hT hexp hFN hPN
  let DV := TKVFModel.ofProps hT hexp hFV hPV
  have : N ⊨ T := hPN.models_T
  have : V ⊨ T := hPV.models_T
  let gN : NamedFieldPowers N hT.graph := (hT.powers N hFN).some
  let gV : NamedFieldPowers V hT.graph := (hT.powers V hFV).some
  -- the values of the `VF`-terms at `x` and at `y`
  let tx : FTerm L nv ng .vf → N := fun t => t.realize xv xg
  let ty : FTerm L nv ng .vf → V := fun t => t.realize yv yg
  have hwd : ∀ t t', tx t = tx t' ↔ ty t = ty t' := fun t t' => h (.equal t t') (.equal t t')
  let A : Set N := Set.range tx
  let σ₀ : N → V := fun z => if hz : z ∈ A then ty hz.choose else Classical.arbitrary V
  have hσ₀ : ∀ t, σ₀ (tx t) = ty t := by
    intro t
    have hz : tx t ∈ A := ⟨t, rfl⟩
    simp only [σ₀, dif_pos hz]
    exact (hwd _ _).mp hz.choose_spec
  have hA : ∀ z ∈ A, ∃ t, tx t = z := fun z hz => hz
  -- closure of `A`
  have hAf : ∀ {n} (f : L.Functions n) (x : Fin n → N), (∀ i, x i ∈ A) → funMap f x ∈ A := by
    intro n f x hx
    choose ts hts using hx
    refine ⟨.funV f ts, ?_⟩
    show funMap (L := LTK L) (Sum.inl f) (fun i => tx (ts i)) = _
    simp only [hts]
    rfl
  let S : L.Substructure N := { carrier := A, fun_mem := fun f x hx => hAf f x hx }
  let σL : S ↪[L] V :=
    { toFun := fun z => σ₀ z
      inj' := by
        rintro ⟨_, t, rfl⟩ ⟨_, t', rfl⟩ hzz
        have hzz' : σ₀ (tx t) = σ₀ (tx t') := hzz
        rw [hσ₀, hσ₀] at hzz'
        exact Subtype.ext ((hwd t t').mpr hzz')
      map_fun' := by
        intro n f x
        choose ts hts using fun i => (x i).2
        have hx : (fun i => ((x i : S) : N)) = fun i => tx (ts i) := funext fun i => (hts i).symm
        show σ₀ (funMap f (fun i => ((x i : S) : N))) = funMap f (fun i => σ₀ (x i))
        have e1 : funMap f (fun i => ((x i : S) : N)) = tx (.funV f ts) := by
          rw [hx]; rfl
        have e2 : (fun i => σ₀ (x i)) = fun i => ty (ts i) := by
          funext i
          show σ₀ ((x i : S) : N) = _
          rw [← hts i, hσ₀]
        rw [e1, hσ₀, e2]
        rfl
      map_rel' := by
        intro n r x
        choose ts hts using fun i => (x i).2
        have hx : (fun i => ((x i : S) : N)) = fun i => tx (ts i) := funext fun i => (hts i).symm
        have e2 : (fun i => σ₀ (x i)) = fun i => ty (ts i) := by
          funext i
          show σ₀ ((x i : S) : N) = _
          rw [← hts i, hσ₀]
        show RelMap r (fun i => σ₀ (x i)) ↔ RelMap r (fun i => ((x i : S) : N))
        rw [hx, e2]
        exact (h (.relV r ts) (.relV r ts)).symm }
  -- stage 1: `ρ`
  obtain ⟨ρ, hρK, hρpe, hρσ, hρexp, hρlog⟩ := exists_rho_of_set hT hexp hFN hFV hN hV hsat A σ₀
    hAf
    (by rintro _ ⟨t, rfl⟩; exact ⟨.expV t, rfl⟩)
    (by rintro _ ⟨t, rfl⟩; exact ⟨.logV t, rfl⟩)
    (by
      rintro _ ⟨t, rfl⟩ hk
      rw [hσ₀]
      exact (h (.K t) (.K t)).mp hk)
    (by
      rintro _ ⟨t, rfl⟩ _ ⟨t', rfl⟩ hzz
      rw [hσ₀, hσ₀] at hzz
      exact (hwd t t').mpr hzz)
    (fun f x hx => σL.map_fun f (fun i => ⟨x i, hx i⟩))
    (fun r x hx => σL.map_rel r (fun i => ⟨x i, hx i⟩))
    (by
      rintro _ ⟨t, rfl⟩
      rw [show tkFun L .exp (tx t) = tx (.expV t) from rfl, hσ₀, hσ₀]
      rfl)
    (by
      rintro _ ⟨t, rfl⟩
      rw [show tkFun L .log (tx t) = tx (.logV t) from rfl, hσ₀, hσ₀]
      rfl)
  have hρ : KElem DN DV ρ := by
    refine ⟨hρK, ?_⟩
    intro n φ x hx
    have e : Prod.snd ∘ x = ρ ∘ (Prod.fst ∘ x) := funext fun i => (hx i).2
    rw [e]
    exact hρpe φ _ (fun i => (hx i).1)
  -- stage 2: the graph of `σ` is good
  let G := graphOf σL
  have hGc : Closed2 (L := L) G := closed2_graphOf hT.qe σL
  have hDomG : Dom G = A := Dom_graphOf σL
  have hmemG : ∀ t, (tx t, ty t) ∈ G := fun t => by
    rw [mem_graphOf_iff]
    exact ⟨⟨t, rfl⟩, hσ₀ t⟩
  have hGt : ∀ p ∈ G, ∃ t, p = (tx t, ty t) := by
    rintro ⟨a, b⟩ hp
    obtain ⟨⟨t, rfl⟩, hb⟩ := (mem_graphOf_iff σL).mp hp
    refine ⟨t, ?_⟩
    rw [← hb]
    exact Prod.ext rfl (hσ₀ t)
  have hvvN : ∀ t, tx (.ac (.pi (.vv t))) = DN.vv (tx t) := fun t =>
    DN.toSignedValuedData.ac_π_vv (tx t)
  have hvvV : ∀ t, ty (.ac (.pi (.vv t))) = DV.vv (ty t) := fun t =>
    DV.toSignedValuedData.ac_π_vv (ty t)
  have hG : Good DN DV ρ G := by
    refine ⟨hGc, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨t, rfl⟩ := hGt p hp
      have h1 : (DN.vv (tx t), DV.vv (ty t)) ∈ G := by
        rw [← hvvN, ← hvvV]; exact hmemG _
      have h2 := hGc.abs_mem hFN hFV h1
      exact hGc.le_iff hFN hFV h2 (hGc.one_mem hFN hFV)
    · intro c hc hcK
      rw [hDomG] at hc
      rw [mem_graphOf_iff]
      exact ⟨hc, (hρσ c hc hcK).symm⟩
    · intro c hcK hc0 hπ
      rw [hDomG] at hπ
      obtain ⟨t, ht⟩ := hπ
      have hc : c = DN.vv (tx t) := by
        rw [ht]; exact (DN.vv_π c hcK hc0.ne').symm
      have hcA : c ∈ A := ⟨.ac (.pi (.vv t)), by rw [hvvN, hc]⟩
      have hρc : ρ c = DV.vv (ty t) := by
        rw [hρσ c hcA hcK, ← hvvV, ← hσ₀, hvvN, hc]
      have ht' : tx (.pi (.vv t)) = tx t := by
        show DN.π (DN.vv (tx t)) = tx t
        rw [← hc, ht]
      have hy : ty (.pi (.vv t)) = ty t := (hwd _ _).mp ht'
      rw [hρc]
      have : DV.π (DV.vv (ty t)) = ty t := hy
      rw [this, ← ht]
      exact hmemG t
    · intro y hy hy1
      have hy0 : y ≠ 0 := by
        rintro rfl
        rw [DN.vv_zero, abs_zero] at hy1
        exact zero_ne_one hy1
      rw [hDomG] at hy
      obtain ⟨t, rfl⟩ := hy
      refine ⟨DN.ac (tx t), ?_, DN.ac_mem _ hy0, DN.close_symm (DN.ac_res _ hy1)⟩
      rw [hDomG]
      exact ⟨.ac t, rfl⟩
    · intro y hy hy0
      rw [hDomG] at hy ⊢
      obtain ⟨t, rfl⟩ := hy
      have habs : |tx t| ∈ A := by
        rw [← hDomG]; exact mem_Dom (hGc.abs_mem hFN hFV (hmemG t))
      obtain ⟨t₁, ht₁⟩ := habs
      refine ⟨.pi (.vv t₁), ?_⟩
      show DN.π (DN.vv (tx t₁)) = DN.π |DN.vv (tx t)|
      rw [ht₁, DN.vv_abs]
  -- (★) and the final stage
  obtain ⟨R, hGR, hR, hKR, hπR⟩ := star_construction hres hval gN gV hρ hG
  obtain ⟨hKR', hπR', hexpR, hlogR⟩ := hR.finalStage hρ hKR hπR hρexp hρlog
  obtain ⟨τ, hτ⟩ := extension_of_partial hT hexp hTc hFN hFV hN hV hsat hR.closed2 hR.O hKR' hπR'
    hexpR hlogR
  refine ⟨τ, fun i => hτ _ _ (hGR (hmemG (.varV i))), fun j => ?_⟩
  have hx : tx (.ac (.pi (.varG j))) = xg j := DN.toSignedValuedData.ac_π_of_mem (hxg j)
  have hy : ty (.ac (.pi (.varG j))) = yg j := DV.toSignedValuedData.ac_π_of_mem (hyg j)
  have := hτ _ _ (hGR (hmemG (.ac (.pi (.varG j)))))
  rwa [hx, hy] at this

/-! ### Theorem 2.5 -/

theorem nonempty_of_models_TKVF (hT : Hypogenous T E) {M : Type u} [(LTK L).Structure M]
    (hM : M ⊨ TKVF hT Texp) : Nonempty M := by
  let _ : L.Structure M := (LHom.sumInl : L →ᴸ LTK L).reduct M
  obtain ⟨_, _, _, _⟩ := hasOrderedFieldStructure_of_models_TKVF hT hM
  exact ⟨0⟩

/-- Tuples with the same quantifier-free `L_TΓ^♭`-type satisfy the same `L_TΓ^♭`-formulas.
Assumes the cited hypotheses of Theorem 2.13. -/
theorem realize_iff_of_sameFQF (hT : Hypogenous T E) (hexp : Epigenous T Texp hT.terms)
    {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    {M N : Type u} [(LTK L).Structure M] [(LTK L).Structure N]
    (hM : M ⊨ TKVF hT Texp) (hN : N ⊨ TKVF hT Texp)
    {nv ng : ℕ} (xv : Fin nv → M) (xg : Fin ng → M) (yv : Fin nv → N) (yg : Fin ng → N)
    (hxg : ∀ j, tkK L (xg j)) (hyg : ∀ j, tkK L (yg j))
    (h : ∀ θ : FForm L nv ng, θ.IsQF → (θ.Realize xv xg ↔ θ.Realize yv yg))
    (φ : FForm L nv ng) : φ.Realize xv xg ↔ φ.Realize yv yg := by
  have : Nonempty M := nonempty_of_models_TKVF hT hM
  have : Nonempty N := nonempty_of_models_TKVF hT hN
  obtain ⟨V, _, e, hV, _, hsat⟩ := exists_saturated_extension_TKVF (M := M) hT hN
  have hcomp : (e ∘ Sum.elim yv yg) = Sum.elim (e ∘ yv) (e ∘ yg) := Sum.comp_elim _ _ _
  have hsame : ∀ θ : FForm L nv ng, θ.IsQF →
      (θ.Realize xv xg ↔ θ.Realize (e ∘ yv) (e ∘ yg)) := by
    intro θ hθ
    rw [h θ hθ, ← FForm.realize_toTK, ← FForm.realize_toTK, ← hcomp, e.map_formula]
  obtain ⟨τ, hτv, hτg⟩ := exists_embedding_of_sameFQF hT hexp hTc hres hval hM hV hsat xv xg
    (e ∘ yv) (e ∘ yg) hxg (fun j => (tkK_elementary e _).mpr (hyg j)) hsame
  have : M ⊨ TKVF hT Texp := hM
  have : V ⊨ TKVF hT Texp := hV
  let τe := elementaryEmbeddingOfQE (eliminatesQuantifiers_TKVF hT hexp hTc hres hval) τ
  have h1 : (τe ∘ Sum.elim xv xg) = (e ∘ Sum.elim yv yg) := by
    funext z
    rcases z with i | j
    · exact hτv i
    · exact hτg j
  rw [← FForm.realize_toTK, ← FForm.realize_toTK, ← τe.map_formula, ← e.map_formula, h1]

/-- **Theorem 2.5**: `TCVF^♭` eliminates quantifiers. Every formula of `L_TΓ^♭` is equivalent to a
quantifier-free one in every model `M^♭` (`M ⊨ TKVF`, `Γ = K`), for all values of the variables,
those of sort `Γ` in `K`. Assumes the cited hypotheses of Theorem 2.13 (`TConvexQE`,
`ResidualStep`, `ValuationalStep`). -/
theorem theorem_2_5 (hT : Hypogenous T E) (hexp : Epigenous T Texp hT.terms)
    {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp) {nv ng : ℕ}
    (φ : FForm L nv ng) :
    ∃ ψ : FForm L nv ng, ψ.IsQF ∧ ∀ (M : Type u) [(LTK L).Structure M], M ⊨ TKVF hT Texp →
      ∀ (xv : Fin nv → M) (xg : Fin ng → M), (∀ j, tkK L (xg j)) →
        (φ.Realize xv xg ↔ ψ.Realize xv xg) := by
  classical
  let Q : (LTK L).Formula (Fin nv ⊕ Fin ng) → Prop :=
    fun ψ => ∃ θ : FForm L nv ng, θ.IsQF ∧ θ.toTK = ψ
  let G : Set ((LTK L).Formula (Fin nv ⊕ Fin ng)) :=
    Set.range fun j => Relations.formula₁ (kSym L) (Term.var (Sum.inr j))
  have hG : ∀ {M : Type u} [(LTK L).Structure M] (v : Fin nv ⊕ Fin ng → M),
      (∀ g ∈ G, g.Realize v) ↔ ∀ j, tkK L (v (Sum.inr j)) := by
    intro M _ v
    constructor
    · intro hv j
      exact Formula.realize_rel₁.mp (hv _ ⟨j, rfl⟩)
    · rintro hv _ ⟨j, rfl⟩
      exact Formula.realize_rel₁.mpr (hv j)
  have hQnot : ∀ ψ, Q ψ → Q ψ.not := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨θ.neg, hθ.neg, rfl⟩
  have hQall : ∀ l : List ((LTK L).Formula (Fin nv ⊕ Fin ng)), (∀ ψ ∈ l, Q ψ) →
      Q (allOfV l) := by
    intro l hl
    induction l with
    | nil => exact ⟨FForm.verum, FForm.IsQF.falsum.neg, rfl⟩
    | cons ψ l ih =>
      obtain ⟨θ, hθ, rfl⟩ := hl ψ List.mem_cons_self
      obtain ⟨θ', hθ', hθ'eq⟩ := ih (fun χ hχ => hl χ (List.mem_cons_of_mem _ hχ))
      refine ⟨θ.conj θ', hθ.conj hθ', ?_⟩
      show (θ.toTK.imp (θ'.toTK.imp ⊥)).imp ⊥ = θ.toTK ⊓ allOfV l
      rw [hθ'eq]
      rfl
  have hQany : ∀ l : List ((LTK L).Formula (Fin nv ⊕ Fin ng)), (∀ ψ ∈ l, Q ψ) →
      Q (anyOfV l) := by
    intro l hl
    induction l with
    | nil => exact ⟨FForm.falsum, FForm.IsQF.falsum, rfl⟩
    | cons ψ l ih =>
      obtain ⟨θ, hθ, rfl⟩ := hl ψ List.mem_cons_self
      obtain ⟨θ', hθ', hθ'eq⟩ := ih (fun χ hχ => hl χ (List.mem_cons_of_mem _ hχ))
      refine ⟨θ.disj θ', hθ.disj hθ', ?_⟩
      show (θ.toTK.imp ⊥).imp θ'.toTK = θ.toTK ⊔ anyOfV l
      rw [hθ'eq]
      rfl
  obtain ⟨_, ⟨θ, hθ, rfl⟩, hequiv⟩ := exists_equiv_of_determinedQ (T := TKVF hT Texp) Q hQnot
    hQall hQany G φ.toTK (by
      intro M N v w hv hw hvw
      have hv' := (hG v).mp hv
      have hw' := (hG w).mp hw
      rw [← Sum.elim_comp_inl_inr v, ← Sum.elim_comp_inl_inr w, FForm.realize_toTK,
        FForm.realize_toTK]
      refine realize_iff_of_sameFQF hT hexp hTc hres hval M.is_model N.is_model (v ∘ Sum.inl)
        (v ∘ Sum.inr) (w ∘ Sum.inl) (w ∘ Sum.inr) hv' hw' (fun θ hθ => ?_) φ
      rw [← FForm.realize_toTK, ← FForm.realize_toTK, Sum.elim_comp_inl_inr,
        Sum.elim_comp_inl_inr]
      exact hvw _ ⟨θ, hθ, rfl⟩)
  refine ⟨θ, hθ, fun M _ hM xv xg hxg => ?_⟩
  have : Nonempty M := nonempty_of_models_TKVF hT hM
  have : M ⊨ TKVF hT Texp := hM
  have := hequiv (Theory.ModelType.of (TKVF hT Texp) M) (Sum.elim xv xg) ((hG _).mpr hxg)
  exact (FForm.realize_toTK φ xv xg).symm.trans (this.trans (FForm.realize_toTK θ xv xg))

/-! ### Corollary 2.6 -/

/-- **Corollary 2.6**, completeness: any two models of `TCVF^♭` satisfy the same sentences of
`L_TΓ^♭`. Assumes the cited hypotheses of Theorem 2.13. -/
theorem corollary_2_6_complete (hT : Hypogenous T E) (hexp : Epigenous T Texp hT.terms)
    {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    {M N : Type u} [(LTK L).Structure M] [(LTK L).Structure N]
    (hM : M ⊨ TKVF hT Texp) (hN : N ⊨ TKVF hT Texp) (φ : FForm L 0 0) :
    φ.Realize (M := M) Fin.elim0 Fin.elim0 ↔ φ.Realize (M := N) Fin.elim0 Fin.elim0 := by
  have : Nonempty M := nonempty_of_models_TKVF hT hM
  have : Nonempty N := nonempty_of_models_TKVF hT hN
  have hMN := elementarilyEquivalent_TKVF hT hexp hTc hres hval hM hN
  let g : Fin 0 ⊕ Fin 0 → Empty := Sum.elim Fin.elim0 Fin.elim0
  have key : ∀ (P : Type u) [(LTK L).Structure P],
      φ.Realize (M := P) Fin.elim0 Fin.elim0 ↔ P ⊨ (φ.toTK.relabel g) := by
    intro P _
    show _ ↔ Formula.Realize (φ.toTK.relabel g) default
    rw [Formula.realize_relabel, ← FForm.realize_toTK,
      Subsingleton.elim (default ∘ g) (Sum.elim Fin.elim0 Fin.elim0)]
  rw [key M, key N]
  exact hMN.realize_sentence _

/-- **Corollary 2.6**, prime model: the `TKVF`-substructure generated by `∅` in a model is a
model, and its `TCVF^♭`-structure embeds into every model of `TCVF^♭`, preserving all formulas of
`L_TΓ^♭` (with the `Γ`-variables in `K`, which the embedding preserves). Assumes the cited
hypotheses of Theorem 2.13. -/
theorem corollary_2_6_prime (hT : Hypogenous T E) (hexp : Epigenous T Texp hT.terms)
    {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    {M N : Type u} [(LTK L).Structure M] [(LTK L).Structure N]
    (hM : M ⊨ TKVF hT Texp) (hN : N ⊨ TKVF hT Texp) :
    (⊥ : (LTK L).Substructure M) ⊨ TKVF hT Texp ∧
      ∃ e : (⊥ : (LTK L).Substructure M) ↪[LTK L] N, (∀ x, tkK L (e x) ↔ tkK L x) ∧
        ∀ {nv ng : ℕ} (φ : FForm L nv ng) (xv : Fin nv → (⊥ : (LTK L).Substructure M))
          (xg : Fin ng → (⊥ : (LTK L).Substructure M)),
          φ.Realize (e ∘ xv) (e ∘ xg) ↔ φ.Realize xv xg := by
  have : Nonempty M := nonempty_of_models_TKVF hT hM
  have : Nonempty N := nonempty_of_models_TKVF hT hN
  obtain ⟨hP, ⟨f⟩⟩ := prime_TKVF hT hexp hTc hres hval hM hN
  refine ⟨hP, f.toEmbedding, fun x => tkK_elementary f x, fun φ xv xg => ?_⟩
  rw [← FForm.realize_toTK, ← FForm.realize_toTK, ← Sum.comp_elim]
  exact f.map_formula _ _

end PseudoExp.Section2
