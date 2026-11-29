module

public import PseudoExpSection2.Star
public import PseudoExpSection2.KEmbedding
import all Section2.ConvexLanguage

/-!
# Quantifier elimination for `TKVF` (Theorem 2.5, in the one-sorted form)

The proof of Theorem 2.5 passes the Shoenfield test. Let `σ : 𝕊 ↪ 𝕌` be an embedding of an
`L_TK`-substructure of a model `N` into a sufficiently saturated model `V`.

1. `σ` restricted to `K(𝕊)` extends to an `L_exp`-embedding `ρ` of `K(N)` (`exists_rho`, by
   quantifier elimination in `T_exp`).
2. The graph of `σ` extends to a closed partial elementary relation `R` that agrees with `ρ` on
   `K(N)`, with `π ∘ ρ` along `π`, and preserves the valuation ring (`star_construction`, the construction (★),
   with the cited residual and valuational steps of van den Dries–Lewenberg and van den Dries).
3. `R` is an embedding of `T_convex`-structures. By the cited quantifier elimination for
   `T_convex` it extends to `τ : N ↪ V` as `T_convex`-structures, and `τ` is an `L_TK`-embedding
   by the algebra of the final stage (`extension_of_partial`).

Consequently `TKVF` eliminates quantifiers (`eliminatesQuantifiers_TKVF`), under the cited
hypotheses `TConvexQE`, `ResidualStep` and `ValuationalStep`.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 Cardinal

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {Texp : (Lexp L).Theory}

section Final

variable {N V : Type u} [L.Structure N] [(LTK L).Structure N]
  [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn N] [L.Structure V] [(LTK L).Structure V]
  [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn V]
  [Field N] [LinearOrder N] [IsStrictOrderedRing N] [Field V] [LinearOrder V]
  [IsStrictOrderedRing V]

/-- The final stage of the proof of Theorem 2.5, for a closed partial elementary relation `R`
that preserves the valuation ring, contains `K(N)` in its domain and respects `π`, `exp`, `log`
on `K(N)`: the embedding `σ`, whose graph is contained in `R`, extends to `N`. Assumes the cited
quantifier elimination for `T_convex`. -/
theorem extension_of_partial (hT : Hypogenous T E) (hexp : Epigenous T Texp hT.terms)
    {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex) [Nonempty N] [Nonempty V]
    (hFN : InterpretsOrderedFieldTerms (A := N) hT.terms)
    (hFV : InterpretsOrderedFieldTerms (A := V) hT.terms)
    (hN : N ⊨ TKVF hT Texp) (hV : V ⊨ TKVF hT Texp)
    (hsat : SaturatedExtension.IsSat (L := LTK L) V (Order.succ (max ℵ₀ (Cardinal.mk N))))
    {R : Set (N × V)} (hR : Closed2 (L := L) R)
    (hO : ∀ p ∈ R, |tkFun L .vv p.2| ≤ 1 ↔ |tkFun L .vv p.1| ≤ 1)
    (hKR : ∀ c, tkK L c → ∃ c', (c, c') ∈ R ∧ tkK L c')
    (hπR : ∀ c c', tkK L c → (c, c') ∈ R → (tkFun L .π c, tkFun L .π c') ∈ R)
    (hexpR : ∀ c c', tkK L c → (c, c') ∈ R → (tkFun L .exp c, tkFun L .exp c') ∈ R)
    (hlogR : ∀ c c', tkK L c → (c, c') ∈ R → (tkFun L .log c, tkFun L .log c') ∈ R)
    (S : (LTK L).Substructure N) (σ : S ↪[LTK L] V) (hσR : ∀ s : S, ((s : N), σ s) ∈ R) :
    ∃ τ : N ↪[LTK L] V, ∀ s : S, τ s = σ s := by
  classical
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
  -- `R` as a `T_convex`-embedding
  let f := domEmb hR
  let Dc : (convexLanguage L).Substructure N :=
    { carrier := Dom R
      fun_mem := fun {n} g x hx => by
        rcases g with g | g
        · exact hR.closed g x hx
        · exact Empty.elim g }
  let fc : Dc ↪[convexLanguage L] V :=
    { toFun := fun x => f ⟨x, x.2⟩
      inj' := fun a b h => Subtype.ext (congrArg Subtype.val (f.injective h))
      map_fun' := by
        intro n g x
        rcases g with g | g
        · exact f.map_fun g (fun i => ⟨x i, (x i).2⟩)
        · exact Empty.elim g
      map_rel' := by
        intro n r x
        rcases r with r | r
        · exact f.map_rel r (fun i => ⟨x i, (x i).2⟩)
        · cases r
          exact hO _ (domEmb_mem hR ⟨x 0, (x 0).2⟩) }
  obtain ⟨τc, hτc⟩ := hasExtensionProperty_of_eliminatesQuantifiers hTc.qe N V hsatc Dc fc
  have hτR : ∀ x y, (x, y) ∈ R → τc x = y := by
    intro x y hxy
    have h1 : τc x = fc ⟨x, mem_Dom hxy⟩ := hτc ⟨x, mem_Dom hxy⟩
    rw [h1]
    exact domEmb_eq hR (x := ⟨x, mem_Dom hxy⟩) hxy
  -- `τc` is an order-preserving ring map
  have : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn N := convexStructure_expansion _
  have : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn V := convexStructure_expansion _
  have hterm : ∀ {β : Type} (t : L.Term β) (w : β → N), τc (t.realize w) = t.realize (τc ∘ w) := by
    intro β t w
    rw [← LHom.realize_onTerm (LHom.sumInl : L →ᴸ convexLanguage L) t w,
      ← HomClass.realize_term τc, LHom.realize_onTerm]
  let fr : N →+* V := ringHomOfTerms hFN hFV τc hterm
  have hle : ∀ x y : N, τc x ≤ τc y ↔ x ≤ y := by
    intro x y
    have := τc.map_rel (Sum.inl hT.terms.le : (convexLanguage L).Relations 2) ![x, y]
    rw [show (τc ∘ ![x, y]) = ![τc x, τc y] by funext i; fin_cases i <;> rfl] at this
    have hx := hFN.le ![x, y]
    have hy := hFV.le ![τc x, τc y]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
    exact hy.symm.trans (this.trans hx)
  have hfin : SignedValuedData.FinalStageMap DN.toSignedValuedData DV.toSignedValuedData fr := by
    refine ⟨fun x y hxy => lt_of_le_of_ne ((hle x y).mpr hxy.le)
      (fun h => hxy.ne (τc.injective h)), ?_, ?_, ?_⟩
    · intro x
      have := τc.map_rel (Sum.inr RingPredicate.mem : (convexLanguage L).Relations 1) ![x]
      rw [show (τc ∘ ![x]) = ![τc x] from fin_one_eq_vec _] at this
      exact this
    · intro c hc
      obtain ⟨c', hcc', hc'⟩ := hKR c hc
      show tkK L (τc c)
      rw [hτR c c' hcc']
      exact hc'
    · intro c hc
      obtain ⟨c', hcc', -⟩ := hKR c hc
      show τc (tkFun L .π c) = tkFun L .π (τc c)
      rw [hτR _ _ (hπR c c' hc hcc'), hτR c c' hcc']
  have hP := SignedValuedData.preserves_of_finalStageMap hfin
  have hexpK : ∀ c ∈ DN.K, fr (tkFun L .exp c) = tkFun L .exp (fr c) := by
    intro c hc
    obtain ⟨c', hcc', -⟩ := hKR c hc
    show τc (tkFun L .exp c) = tkFun L .exp (τc c)
    rw [hτR _ _ (hexpR c c' hc hcc'), hτR c c' hcc']
  have hlogK : ∀ c ∈ DN.K, fr (tkFun L .log c) = tkFun L .log (fr c) := by
    intro c hc
    obtain ⟨c', hcc', -⟩ := hKR c hc
    show τc (tkFun L .log c) = tkFun L .log (τc c)
    rw [hτR _ _ (hlogR c c' hc hcc'), hτR c c' hcc']
  have hexpAll := SignedValuedData.map_of_vanishing_off_K hfin (tkFun L .exp) (tkFun L .exp)
    DN.exp_of_not_mem DV.exp_of_not_mem hexpK
  have hlogAll := SignedValuedData.map_of_vanishing_off_K hfin (tkFun L .log) (tkFun L .log)
    DN.log_of_not_mem DV.log_of_not_mem hlogK
  refine ⟨{ toFun := τc, inj' := τc.injective, map_fun' := ?_, map_rel' := ?_ }, ?_⟩
  · intro n g x
    rcases g with g | g
    · have h1 : τc (funMap g x) = funMap g (τc ∘ x) :=
        τc.map_fun (Sum.inl g : (convexLanguage L).Functions n) x
      show τc (funMap ((LHom.sumInl : L →ᴸ LTK L).onFunction g) x) =
        funMap ((LHom.sumInl : L →ᴸ LTK L).onFunction g) (τc ∘ x)
      rw [(LHom.sumInl : L →ᴸ LTK L).map_onFunction (M := N),
        (LHom.sumInl : L →ᴸ LTK L).map_onFunction (M := V)]
      exact h1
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
    · have h1 : RelMap r (τc ∘ x) ↔ RelMap r x :=
        τc.map_rel (Sum.inl r : (convexLanguage L).Relations n) x
      show RelMap ((LHom.sumInl : L →ᴸ LTK L).onRelation r) (τc ∘ x) ↔
        RelMap ((LHom.sumInl : L →ᴸ LTK L).onRelation r) x
      rw [(LHom.sumInl : L →ᴸ LTK L).map_onRelation (M := N),
        (LHom.sumInl : L →ᴸ LTK L).map_onRelation (M := V)]
      exact h1
    · cases r
      rw [fin_one_eq_vec x, show (τc ∘ ![x 0]) = ![τc (x 0)] from fin_one_eq_vec _]
      exact hP.mem_K_iff (x 0)
  · intro s
    exact hτR _ _ (hσR s)

end Final

/-- The extension property for `TKVF` (the Shoenfield test in the proof of Theorem 2.5), under
the cited quantifier elimination for `T_convex` and the cited one-generator steps. -/
theorem hasExtensionProperty_TKVF (hT : Hypogenous T E) (hexp : Epigenous T Texp hT.terms)
    {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp) :
    HasExtensionProperty (TKVF hT Texp) := by
  intro N V _ _ hN hV _ _ hsat S σ
  classical
  let _ : L.Structure N := (LHom.sumInl : L →ᴸ LTK L).reduct N
  let _ : L.Structure V := (LHom.sumInl : L →ᴸ LTK L).reduct V
  obtain ⟨_, _, _, hFN⟩ := hasOrderedFieldStructure_of_models_TKVF hT hN
  obtain ⟨_, _, _, hFV⟩ := hasOrderedFieldStructure_of_models_TKVF hT hV
  -- stage 1: `ρ` on `K(N)`
  obtain ⟨ρ, hρK, hρpe, hρσ, hρexp, hρlog⟩ := exists_rho hT hexp hFN hFV hN hV hsat S σ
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
  have hρ : KElem DN DV ρ := by
    refine ⟨hρK, ?_⟩
    intro n φ x hx
    have e : Prod.snd ∘ x = ρ ∘ (Prod.fst ∘ x) := funext fun i => (hx i).2
    rw [e]
    exact hρpe φ _ (fun i => (hx i).1)
  have hρ0 : ρ 0 = 0 :=
    (hρ.closed2.zero_mem DN.interprets_terms DV.interprets_terms).2.symm
  -- stage 2: the graph of `σ` is good, and (★)
  let σL := toLEmb σ
  let G := graphOf σL
  have hGc : Closed2 (L := L) G := closed2_graphOf hT.qe σL
  have hDomG : Dom G = (S : Set N) := Dom_graphOf σL
  have hG : Good DN DV ρ G := by
    refine ⟨hGc, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨z, rfl⟩
      have hv : tkFun L .vv (z : N) ∈ S := tkFun_mem .vv z.2
      have h1 : (tkFun L .vv (z : N), tkFun L .vv (σL z)) ∈ G := by
        rw [mem_graphOf_iff]
        exact ⟨hv, tkFun_embedding σ .vv ⟨z, z.2⟩⟩
      have h2 := hGc.abs_mem hFN hFV h1
      exact hGc.le_iff hFN hFV h2 (hGc.one_mem hFN hFV)
    · intro c hc hcK
      rw [hDomG] at hc
      rw [mem_graphOf_iff]
      exact ⟨hc, (hρσ ⟨c, hc⟩ hcK).symm⟩
    · intro c hcK hc0 hπ
      rw [hDomG] at hπ
      have hcS : c ∈ S := by
        have := tkFun_mem (S := S) .vv hπ
        rwa [show tkFun L .vv (DN.π c) = c from DN.vv_π c hcK hc0.ne'] at this
      rw [mem_graphOf_iff]
      refine ⟨hπ, ?_⟩
      show σ ⟨tkFun L .π c, _⟩ = tkFun L .π (ρ c)
      rw [hρσ ⟨c, hcS⟩ hcK]
      exact tkFun_embedding σ .π ⟨c, hcS⟩
    · intro y hy hy1
      have hy0 : y ≠ 0 := by
        rintro rfl
        rw [DN.vv_zero, abs_zero] at hy1
        exact zero_ne_one hy1
      rw [hDomG] at hy
      refine ⟨DN.ac y, ?_, DN.ac_mem y hy0, DN.close_symm (DN.ac_res y hy1)⟩
      rw [hDomG]
      exact tkFun_mem .ac hy
    · intro y hy hy0
      rw [hDomG] at hy ⊢
      have h1 : (tkFun L .vv y, tkFun L .vv (σL ⟨y, hy⟩)) ∈ G := by
        rw [mem_graphOf_iff]
        exact ⟨tkFun_mem .vv hy, tkFun_embedding σ .vv ⟨y, hy⟩⟩
      have h2 : |tkFun L .vv y| ∈ (S : Set N) := by
        rw [← hDomG]; exact mem_Dom (hGc.abs_mem hFN hFV h1)
      exact tkFun_mem .π h2
  obtain ⟨R, hGR, hR, hKR, hπR⟩ := star_construction hres hval gN gV hρ hG
  have hRρ : ∀ c c', tkK L c → (c, c') ∈ R → c' = ρ c := fun c c' hc hcc' =>
    PE2.functional hR.closed2.pe hcc' (hR.K c (hKR c hc) hc)
  -- stage 3: the final stage
  refine extension_of_partial hT hexp hTc hFN hFV hN hV hsat hR.closed2 hR.O ?_ ?_ ?_ ?_ S σ ?_
  · intro c hc
    exact ⟨ρ c, hR.K c (hKR c hc) hc, hρK c hc⟩
  · intro c c' hc hcc'
    rw [hRρ c c' hc hcc']
    rcases lt_trichotomy c 0 with hneg | rfl | hpos
    · have hnK : -c ∈ DN.K := DN.K.neg_mem hc
      have hn0 : 0 < -c := neg_pos.mpr hneg
      have h1 := hR.closed2.neg_mem hFN hFV (hR.π (-c) hnK hn0 (hπR _ hnK hn0))
      have hρneg : ρ (-c) = -ρ c :=
        (hρ.closed2.neg_mem hFN hFV (mem_graphK (ρ := ρ) hc)).2.symm
      have hρc0 : ρ c ≠ 0 := by
        intro h
        have := (hρ.closed2.eq_iff (mem_graphK (ρ := ρ) hc)
          (hρ.closed2.zero_mem DN.interprets_terms DV.interprets_terms)).mp h
        exact hneg.ne this
      have e1 : -DN.π (-c) = DN.π c := by rw [DN.π_neg hc hneg.ne, neg_neg]
      have e2 : -DV.π (ρ (-c)) = DV.π (ρ c) := by
        rw [hρneg, DV.π_neg (hρK c hc) hρc0, neg_neg]
      rw [e1, e2] at h1
      exact h1
    · show (DN.π 0, DV.π (ρ 0)) ∈ R
      rw [hρ0, DN.π_zero, DV.π_zero]
      exact hR.zero_mem
    · exact hR.π c hc hpos (hπR c hc hpos)
  · intro c c' hc hcc'
    rw [hRρ c c' hc hcc', ← hρexp c hc]
    have he : tkFun L .exp c ∈ DN.K := DN.exp_mem c hc
    exact hR.K _ (hKR _ he) he
  · intro c c' hc hcc'
    rw [hRρ c c' hc hcc', ← hρlog c hc]
    have he : tkFun L .log c ∈ DN.K := DN.log_mem c hc
    exact hR.K _ (hKR _ he) he
  · intro s
    exact hGR (mem_graphOf σL ⟨s, s.2⟩)

/-- Theorem 2.5, one-sorted form: `TKVF` eliminates quantifiers, under the cited quantifier
elimination for `T_convex` and the cited one-generator steps. -/
theorem eliminatesQuantifiers_TKVF (hT : Hypogenous T E) (hexp : Epigenous T Texp hT.terms)
    {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp) :
    EliminatesQuantifiers (TKVF hT Texp) :=
  eliminatesQuantifiers_of_extension (hasExtensionProperty_TKVF hT hexp hTc hres hval)

end PseudoExp.Section2
