module

public import PseudoExpSection2.FinalStage
public import PseudoExpSection2.ConvexTranslation
public import PseudoExpSection2.Substructures
import all Section2.ConvexLanguage

/-!
# The final stage of the quantifier-elimination proof

The last paragraph of the proof of Theorem 2.5, in `TKVF`: once the substructure `𝕊` contains all
of `K(𝕄)`, every embedding of `𝕊` into a saturated model extends to `𝕄`
(`extension_of_K_subset`). The proof uses quantifier elimination in `T_convex`
(van den Dries–Lewenberg 1995, Theorem 3.10), taken as the cited hypothesis `TConvexQE`.

1. `σ` is an embedding of `T_convex`-structures. It preserves the valuation ring because
   `|vv x| ≤ 1` is quantifier free.
2. By QE in `T_convex` (`hasExtensionProperty_of_eliminatesQuantifiers`), and saturation of the
   `T_convex`-reduct (`isSat_convex_of_isSat`), it extends to `τ : 𝕄 ↪ 𝕌` as `T_convex`-structures.
3. By `preserves_of_finalStageMap`, `τ` commutes with `vv`, `ac`, `π`, `exp`, `log` and preserves
   and reflects `K`, so it is an embedding of `L_TK`-structures.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 Cardinal

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E]

/-- The cited input: quantifier elimination for `T_convex` (van den Dries–Lewenberg 1995,
Theorem 3.10), for a theory `Tconvex` in `convexLanguage L` of which every proper T-convex pair is
a model. The theory of all proper T-convex pairs is such a theory. -/
structure TConvexQE (hT : Hypogenous T E) (Tconvex : (convexLanguage L).Theory) : Prop where
  qe : EliminatesQuantifiers Tconvex
  models : ∀ (M : Type u) [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
    [OrderTopology M] [L.Structure M] [M ⊨ T], InterpretsOrderedFieldTerms (A := M) hT.terms →
    ∀ O : ValuationSubring M, IsTConvex L O → O ≠ ⊤ →
      @Theory.Model (convexLanguage L) M (convexStructure O L) Tconvex

/-- An embedding of structures with ordered-field terms is a ring map. -/
@[expose] def ringHomOfTerms {A B : Type*} [Field A] [Field B] [LinearOrder A] [LinearOrder B]
    [L.Structure A] [L.Structure B] {F : OrderedFieldTerms L}
    (hA : InterpretsOrderedFieldTerms (A := A) F) (hB : InterpretsOrderedFieldTerms (A := B) F)
    (f : A → B) (hf : ∀ {β : Type} (t : L.Term β) (w : β → A), f (t.realize w) = t.realize (f ∘ w)) :
    A →+* B where
  toFun := f
  map_one' := by
    have := hf F.one (Empty.elim : Empty → A)
    rw [hA.one] at this
    rw [this, show (f ∘ (Empty.elim : Empty → A)) = Empty.elim from funext (fun e => e.elim),
      hB.one]
  map_mul' x y := by
    have := hf F.mul ![x, y]
    rw [hA.mul] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [this, hB.mul]
    rfl
  map_zero' := by
    have := hf F.zero (Empty.elim : Empty → A)
    rw [hA.zero] at this
    rw [this, show (f ∘ (Empty.elim : Empty → A)) = Empty.elim from funext (fun e => e.elim),
      hB.zero]
  map_add' x y := by
    have hsub : ∀ a b : A, f (a - b) = f a - f b := by
      intro a b
      have := hf F.sub ![a, b]
      rw [hA.sub] at this
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      rw [this, hB.sub]
      rfl
    have h0 : f 0 = 0 := by
      have := hf F.zero (Empty.elim : Empty → A)
      rw [hA.zero] at this
      rw [this, show (f ∘ (Empty.elim : Empty → A)) = Empty.elim from funext (fun e => e.elim),
        hB.zero]
    have : x + y = x - (0 - y) := by ring
    rw [this, hsub, hsub, h0]
    ring

variable {Texp : (Lexp L).Theory}

omit [Field E] in
theorem fin_one_eq_vec {α : Type*} (x : Fin 1 → α) : x = ![x 0] := by
  funext i
  fin_cases i
  rfl

/-- The final stage of the proof of Theorem 2.5, in `TKVF`: if a substructure `S` of a model `N`
contains `K(N)`, every embedding of `S` into a sufficiently saturated model extends to `N`.
Assumes the cited quantifier elimination for `T_convex`. -/
theorem extension_of_K_subset (hT : Hypogenous T E) (hexp : Epigenous T Texp hT.terms)
    {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    {N V : Type u} [(LTK L).Structure N] [(LTK L).Structure V] [Nonempty N] [Nonempty V]
    (hN : N ⊨ TKVF hT Texp) (hV : V ⊨ TKVF hT Texp)
    (hsat : SaturatedExtension.IsSat (L := LTK L) V (Order.succ (max ℵ₀ (Cardinal.mk N))))
    (S : (LTK L).Substructure N) (hKS : ∀ x : N, tkK L x → x ∈ S) (σ : S ↪[LTK L] V) :
    ∃ τ : N ↪[LTK L] V, ∀ s : S, τ s = σ s := by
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
  let _ := convexStructure DN.valuationSubring L
  let _ := convexStructure DV.valuationSubring L
  have hNc : N ⊨ Tconvex := hTc.models N hFN _ DN.tconvex DN.valuationSubring_ne_top
  have hVc : V ⊨ Tconvex := hTc.models V hFV _ DV.tconvex DV.valuationSubring_ne_top
  have hsatc := isSat_convex_of_isSat hFV DV.valuationSubring (fun x => Iff.rfl) hsat
  -- `σ` preserves `|vv x| ≤ 1`
  let θ : (LTK L).Formula (Fin 1) := absLeOneF hT.terms (appT .vv (Term.var 0))
  have hθN : ∀ x : N, θ.Realize ![x] ↔ |tkFun L .vv x| ≤ 1 := fun x => by
    simp only [θ, realize_absLeOneF hFN, realize_appT, Term.realize_var, Matrix.cons_val_zero]
  have hθV : ∀ x : V, θ.Realize ![x] ↔ |tkFun L .vv x| ≤ 1 := fun x => by
    simp only [θ, realize_absLeOneF hFV, realize_appT, Term.realize_var, Matrix.cons_val_zero]
  have hσO : ∀ s : S, |tkFun L .vv (σ s)| ≤ 1 ↔ |tkFun L .vv (s : N)| ≤ 1 := by
    intro s
    rw [← hθV, ← hθN]
    have h1 := (isQF_absLeOneF hT.terms (appT .vv (Term.var 0) : (LTK L).Term (Fin 1))).realize_embedding
      σ (v := ![s]) (xs := (default : Fin 0 → S))
    have h2 := (isQF_absLeOneF hT.terms (appT .vv (Term.var 0) : (LTK L).Term (Fin 1))).realize_embedding
      S.subtype (v := ![s]) (xs := (default : Fin 0 → S))
    rw [Unique.eq_default (σ ∘ (default : Fin 0 → S))] at h1
    rw [Unique.eq_default (S.subtype ∘ (default : Fin 0 → S))] at h2
    rw [show (σ ∘ ![s]) = ![σ s] from fin_one_eq_vec _] at h1
    rw [show (S.subtype ∘ ![s]) = ![(s : N)] from fin_one_eq_vec _] at h2
    exact h1.trans h2.symm
  -- `σ` commutes with the new function symbols, and `S` is closed under them
  have hσfun : ∀ (s' : TKFunctions 1) (x : S),
      σ ⟨tkFun L s' (x : N), S.fun_mem (tkSym L s') ![(x : N)] (fun i => by fin_cases i; exact x.2)⟩
        = tkFun L s' (σ x) := by
    intro s' x
    have := σ.map_fun (tkSym L s') ![x]
    rw [show (σ ∘ ![x]) = ![σ x] from fin_one_eq_vec _] at this
    show σ _ = funMap (tkSym L s') ![σ x]
    rw [← this]
    congr 1
    apply Subtype.ext
    show tkFun L s' (x : N) = funMap (tkSym L s') (fun i => ((![x] i : S) : N))
    rw [show (fun i => ((![x] i : S) : N)) = ![(x : N)] from fin_one_eq_vec _]
    rfl
  have hσK : ∀ x : S, tkK L (σ x) ↔ tkK L (x : N) := by
    intro x
    have := σ.map_rel (kSym L) ![x]
    rw [show (σ ∘ ![x]) = ![σ x] from fin_one_eq_vec _] at this
    rw [show tkK L (σ x) = RelMap (kSym L) ![σ x] from rfl, this]
    show RelMap (kSym L) (fun i => ((![x] i : S) : N)) ↔ _
    rw [show (fun i => ((![x] i : S) : N)) = ![(x : N)] from fin_one_eq_vec _]
    rfl
  -- `S` as a `T_convex`-substructure, and `σ` as a `T_convex`-embedding
  let Sc : (convexLanguage L).Substructure N :=
    { carrier := (S : Set N)
      fun_mem := fun {n} f x hx => by
        rcases f with f | f
        · exact S.fun_mem ((LHom.sumInl : L →ᴸ LTK L).onFunction f) x hx
        · exact Empty.elim f }
  let σc : Sc ↪[convexLanguage L] V :=
    { toFun := fun x => σ ⟨x, x.2⟩
      inj' := fun a b h => Subtype.ext (congrArg Subtype.val (σ.injective h))
      map_fun' := by
        intro n f x
        rcases f with f | f
        · exact σ.map_fun ((LHom.sumInl : L →ᴸ LTK L).onFunction f) (fun i => ⟨x i, (x i).2⟩)
        · exact Empty.elim f
      map_rel' := by
        intro n r x
        rcases r with r | r
        · exact σ.map_rel ((LHom.sumInl : L →ᴸ LTK L).onRelation r) (fun i => ⟨x i, (x i).2⟩)
        · cases r
          exact hσO ⟨x 0, (x 0).2⟩ }
  obtain ⟨τc, hτc⟩ := hasExtensionProperty_of_eliminatesQuantifiers hTc.qe N V hsatc Sc σc
  have hτS : ∀ x : S, τc x = σ x := fun x => hτc ⟨x, x.2⟩
  -- `τc` preserves the terms of `L_T`
  have : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn N := convexStructure_expansion _
  have : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn V := convexStructure_expansion _
  have hterm : ∀ {β : Type} (t : L.Term β) (w : β → N), τc (t.realize w) = t.realize (τc ∘ w) := by
    intro β t w
    rw [← LHom.realize_onTerm (LHom.sumInl : L →ᴸ convexLanguage L) t w,
      ← HomClass.realize_term τc, LHom.realize_onTerm]
  let f : N →+* V := ringHomOfTerms hFN hFV τc hterm
  have hle : ∀ x y : N, τc x ≤ τc y ↔ x ≤ y := by
    intro x y
    have := τc.map_rel (Sum.inl hT.terms.le : (convexLanguage L).Relations 2) ![x, y]
    rw [show (τc ∘ ![x, y]) = ![τc x, τc y] by funext i; fin_cases i <;> rfl] at this
    have hx := hFN.le ![x, y]
    have hy := hFV.le ![τc x, τc y]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
    exact hy.symm.trans (this.trans hx)
  have hfin : SignedValuedData.FinalStageMap DN.toSignedValuedData DV.toSignedValuedData f := by
    refine ⟨fun x y hxy => lt_of_le_of_ne ((hle x y).mpr hxy.le)
      (fun h => hxy.ne (τc.injective h)), ?_, ?_, ?_⟩
    · intro x
      have := τc.map_rel (Sum.inr RingPredicate.mem : (convexLanguage L).Relations 1) ![x]
      rw [show (τc ∘ ![x]) = ![τc x] from fin_one_eq_vec _] at this
      exact this
    · intro c hc
      have hcS := hKS c hc
      show tkK L (τc c)
      rw [show τc c = σ ⟨c, hcS⟩ from hτS ⟨c, hcS⟩, hσK]
      exact hc
    · intro c hc
      have hcS := hKS c hc
      show τc (tkFun L .π c) = tkFun L .π (τc c)
      have hmem : tkFun L .π c ∈ S :=
        S.fun_mem (tkSym L .π) ![c] (fun i => by fin_cases i; exact hcS)
      rw [show τc (tkFun L .π c) = σ ⟨_, hmem⟩ from hτS ⟨_, hmem⟩,
        show τc c = σ ⟨c, hcS⟩ from hτS ⟨c, hcS⟩]
      exact hσfun .π ⟨c, hcS⟩
  have hP := SignedValuedData.preserves_of_finalStageMap hfin
  have hfunK : ∀ (s' : TKFunctions 1) (c : N), tkK L c → τc (tkFun L s' c) = tkFun L s' (τc c) := by
    intro s' c hc
    have hcS := hKS c hc
    have hmem : tkFun L s' c ∈ S :=
      S.fun_mem (tkSym L s') ![c] (fun i => by fin_cases i; exact hcS)
    rw [show τc (tkFun L s' c) = σ ⟨_, hmem⟩ from hτS ⟨_, hmem⟩,
      show τc c = σ ⟨c, hcS⟩ from hτS ⟨c, hcS⟩]
    exact hσfun s' ⟨c, hcS⟩
  have hexpAll := SignedValuedData.map_of_vanishing_off_K hfin (tkFun L .exp) (tkFun L .exp)
    DN.exp_of_not_mem DV.exp_of_not_mem (fun c hc => hfunK .exp c hc)
  have hlogAll := SignedValuedData.map_of_vanishing_off_K hfin (tkFun L .log) (tkFun L .log)
    DN.log_of_not_mem DV.log_of_not_mem (fun c hc => hfunK .log c hc)
  refine ⟨{ toFun := τc, inj' := τc.injective, map_fun' := ?_, map_rel' := ?_ }, ?_⟩
  · intro n g x
    rcases g with g | g
    · exact τc.map_fun (Sum.inl g : (convexLanguage L).Functions n) x
    · cases g <;>
      · rw [fin_one_eq_vec x, show (τc ∘ ![x 0]) = ![τc (x 0)] from fin_one_eq_vec _]
        first
          | exact hP.map_vv (x 0)
          | exact hP.map_ac (x 0)
          | exact hP.map_π (x 0)
          | exact hexpAll (x 0)
          | exact hlogAll (x 0)
  · intro n r x
    rcases r with r | r
    · exact τc.map_rel (Sum.inl r : (convexLanguage L).Relations n) x
    · cases r
      rw [fin_one_eq_vec x, show (τc ∘ ![x 0]) = ![τc (x 0)] from fin_one_eq_vec _]
      exact hP.mem_K_iff (x 0)
  · intro x
    exact hτS x

end PseudoExp.Section2
