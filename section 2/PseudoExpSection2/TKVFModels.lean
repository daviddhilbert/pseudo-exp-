module

public import PseudoExpSection2.TKVFTheory
import all Section2.ConvexLanguage

/-!
# The models of `TKVF` are the `TKVFModel`s

This file proves that an `L_TK`-structure is a model of the first-order theory `TKVF` exactly when
its data form a `TKVFModel`:

* `models_TKVF_iff`: for an `L_TK`-structure whose `L_T`-reduct is an ordered field through the
  terms of `T`, `M ⊨ TKVF` holds if and only if there is a `TKVFModel` whose `K`, `vv`, `ac`, `π`,
  `exp`, `log` are those of the structure;
* `TKVFModel.models_TKVF`: the `L_TK`-structure built from a `TKVFModel` is a model of `TKVF`;
* `hasOrderedFieldStructure_of_models_TKVF`: the `L_T`-reduct of every model of `TKVF` is an
  ordered field through the terms of `T`, so the first item applies to every model.

The T-convexity scheme of `TKVF` is stated with `ε`-`δ` continuity. `isTConvex_iff` identifies it
with generalized Euler's `IsTConvex`, which uses the order topology.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 Topology Filter

universe u v w

variable {L : Language.{u, v}}

/-! ### Continuity in an ordered field -/

theorem continuous_iff_eps_delta {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    [TopologicalSpace M] [OrderTopology M] (g : M → M) :
    Continuous g ↔ ∀ x ε : M, 0 < ε → ∃ δ : M, 0 < δ ∧ ∀ x', |x' - x| < δ → |g x' - g x| < ε := by
  rw [continuous_iff_continuousAt]
  refine forall_congr' fun x => ?_
  rw [ContinuousAt, (nhds_basis_abs_sub_lt x).tendsto_iff (nhds_basis_abs_sub_lt (g x))]
  simp only [Set.mem_ofPred_eq]

/-- Continuity in the order topology, through open intervals. -/
theorem continuous_iff_order {M : Type*} [LinearOrder M] [TopologicalSpace M] [OrderTopology M]
    [NoMaxOrder M] [NoMinOrder M] (g : M → M) :
    Continuous g ↔ ∀ x a b : M, a < g x → g x < b → ∃ c d : M, (c < x ∧ x < d) ∧
      ∀ x', c < x' → x' < d → a < g x' ∧ g x' < b := by
  rw [continuous_iff_continuousAt]
  refine forall_congr' fun x => ?_
  rw [ContinuousAt, (nhds_basis_Ioo x).tendsto_iff (nhds_basis_Ioo (g x))]
  simp only [Prod.forall, Prod.exists, Set.mem_Ioo, and_imp]

/-! ### T-convexity -/

section TConvex

variable {M : Type w} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

omit [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M] [OrderTopology M] in
theorem graphRel_iff_of_defines {φ : L.Formula (Option (Fin 1))} {f : (Fin 1 → M) → M}
    (hdef : DefinesTotalFunction φ f) (x y : M) : GraphRel φ x y ↔ f (fun _ => x) = y :=
  hdef (fun o => o.elim y fun _ => x)

omit [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M] [OrderTopology M] in
theorem totalGraph_of_defines {φ : L.Formula (Option (Fin 1))} {f : (Fin 1 → M) → M}
    (hdef : DefinesTotalFunction φ f) : TotalGraph (M := M) φ := by
  refine ⟨fun x => ⟨f (fun _ => x), (graphRel_iff_of_defines hdef x _).mpr rfl⟩, ?_⟩
  intro x y y' hy hy'
  rw [graphRel_iff_of_defines hdef] at hy hy'
  rw [← hy, ← hy']

theorem continuousGraph_of_defines {φ : L.Formula (Option (Fin 1))} {f : (Fin 1 → M) → M}
    (hdef : DefinesTotalFunction φ f) (hc : Continuous fun x : M => f fun _ => x) :
    ContinuousGraph (M := M) φ := by
  intro x y a b hxy hay hyb
  rw [graphRel_iff_of_defines hdef] at hxy
  subst hxy
  obtain ⟨c, d, hcd, h⟩ := (continuous_iff_order _).mp hc x a b hay hyb
  refine ⟨c, d, hcd, fun x' y' hcx hxd hy' => ?_⟩
  rw [graphRel_iff_of_defines hdef] at hy'
  rw [← hy']
  exact h x' hcx hxd

/-- The function defined by a total graph. -/
noncomputable def graphFun {φ : L.Formula (Option (Fin 1))} (h : TotalGraph (M := M) φ)
    (a : Fin 1 → M) : M :=
  Classical.choose (h.1 (a 0))

omit [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M] [OrderTopology M] in
theorem graphRel_graphFun {φ : L.Formula (Option (Fin 1))} (h : TotalGraph (M := M) φ) (x : M) :
    GraphRel φ x (graphFun h fun _ => x) :=
  Classical.choose_spec (h.1 x)

omit [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M] [OrderTopology M] in
theorem defines_graphFun {φ : L.Formula (Option (Fin 1))} (h : TotalGraph (M := M) φ) :
    DefinesTotalFunction φ (graphFun h) := by
  intro a
  have ha : a = fun o => o.elim (a none) fun _ => a (some 0) := by
    funext o
    rcases o with _ | i
    · rfl
    · rw [Subsingleton.elim i 0]; rfl
  have hrel : φ.Realize a ↔ GraphRel φ (a (some 0)) (a none) := by
    rw [GraphRel, ← ha]
  rw [hrel]
  have hspec := Classical.choose_spec (h.1 (a (some 0)))
  constructor
  · intro hg
    exact h.2 _ _ _ hspec hg
  · intro heq
    rw [← heq]
    exact hspec

theorem continuous_graphFun {φ : L.Formula (Option (Fin 1))} (h : TotalGraph (M := M) φ)
    (hc : ContinuousGraph (M := M) φ) : Continuous fun x : M => graphFun h fun _ => x := by
  rw [continuous_iff_order]
  intro x a b hay hyb
  obtain ⟨c, d, hcd, h'⟩ := hc x _ a b (graphRel_graphFun h x) hay hyb
  exact ⟨c, d, hcd, fun x' hcx hxd => h' x' _ hcx hxd (graphRel_graphFun h x')⟩

/-- T-convexity in the form of the scheme of `TKVF`. -/
theorem isTConvex_iff (O : ValuationSubring M) (hO : Set.OrdConnected (O : Set M)) :
    IsTConvex L O ↔ ∀ φ : L.Formula (Option (Fin 1)), TotalGraph (M := M) φ →
      ContinuousGraph (M := M) φ → ∀ x y : M, x ∈ O → GraphRel φ x y → y ∈ O := by
  constructor
  · intro hT φ htot hcont x y hx hxy
    have hdef := defines_graphFun htot
    have hy : graphFun htot (fun _ => x) = y := (graphRel_iff_of_defines hdef x y).mp hxy
    rw [← hy]
    exact hT.2 φ _ hdef (continuous_graphFun htot hcont) x hx
  · intro h
    refine ⟨hO, fun φ f hdef hc x hx => ?_⟩
    exact h φ (totalGraph_of_defines hdef) (continuousGraph_of_defines hdef hc) x _ hx
      ((graphRel_iff_of_defines hdef x _).mpr rfl)

end TConvex

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] (D : SignedValuedData M)

/-- The valuation ring is order convex. -/
theorem ordConnected_valuationSubring : Set.OrdConnected (D.valuationSubring : Set M) := by
  refine ⟨fun x hx y hy z hz => ?_⟩
  have hx' : |D.vv x| ≤ 1 := (D.mem_valuationSubring_iff x).mp hx
  have hy' : |D.vv y| ≤ 1 := (D.mem_valuationSubring_iff y).mp hy
  refine (D.mem_valuationSubring_iff z).mpr ?_
  have h1 := D.vv_mono hz.1
  have h2 := D.vv_mono hz.2
  rw [abs_le] at hx' hy' ⊢
  constructor <;> linarith [hx'.1, hy'.2]

end SignedValuedData

/-! ### From the axioms to a `TKVFModel` and back -/

variable {T : L.Theory} {E : Type w} [Field E] (hT : Hypogenous T E) {Texp : (Lexp L).Theory}
  (hexp : Epigenous T Texp hT.terms)

section Construction

variable {M : Type w} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M] [(LTK L).Structure M]
  [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn M]

omit [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M] [OrderTopology M]
  [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn M] in
theorem tkK_realize_of_closed
    (hcl : ∀ {n} (f : L.Functions n) (x : Fin n → M), (∀ i, tkK L (x i)) → tkK L (funMap f x))
    {α : Type*} (t : L.Term α) (w : α → M) (hw : ∀ a, tkK L (w a)) : tkK L (t.realize w) := by
  induction t with
  | var a => exact hw a
  | func f ts ih => exact hcl f _ ih

variable {hT} in
/-- The subfield `K` of a structure satisfying the closure axioms of `TKVF`. -/
@[expose] def kSubfield (hF : InterpretsOrderedFieldTerms (A := M) hT.terms)
    (hcl : ∀ {n} (f : L.Functions n) (x : Fin n → M), (∀ i, tkK L (x i)) → tkK L (funMap f x)) :
    Subfield M :=
  have hsub : ∀ x y : M, tkK L x → tkK L y → tkK L (x - y) := by
    intro x y hx hy
    have := tkK_realize_of_closed hcl hT.terms.sub ![x, y] (fun i => by fin_cases i <;> assumption)
    rwa [hF.sub] at this
  have hzero : tkK L (0 : M) := by
    have := tkK_realize_of_closed hcl hT.terms.zero (Empty.elim : Empty → M) (fun e => e.elim)
    rwa [hF.zero] at this
  { carrier := {x | tkK L x}
    zero_mem' := hzero
    one_mem' := by
      have := tkK_realize_of_closed hcl hT.terms.one (Empty.elim : Empty → M) (fun e => e.elim)
      rwa [hF.one] at this
    add_mem' := by
      intro x y hx hy
      have := hsub x (0 - y) hx (hsub 0 y hzero hy)
      rwa [zero_sub, sub_neg_eq_add] at this
    neg_mem' := by
      intro x hx
      have := hsub 0 x hzero hx
      rwa [zero_sub] at this
    mul_mem' := by
      intro x y hx hy
      have := tkK_realize_of_closed hcl hT.terms.mul ![x, y]
        (fun i => by fin_cases i <;> assumption)
      rwa [hF.mul] at this
    inv_mem' := by
      intro x hx
      have := tkK_realize_of_closed hcl hT.terms.inv ![x] (fun i => by fin_cases i; exact hx)
      rwa [hF.inv] at this }

omit [IsStrictOrderedRing M] [TopologicalSpace M] [OrderTopology M]
  [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn M] in
theorem mem_kSubfield_iff {hF : InterpretsOrderedFieldTerms (A := M) hT.terms}
    {hcl : ∀ {n} (f : L.Functions n) (x : Fin n → M), (∀ i, tkK L (x i)) → tkK L (funMap f x)}
    (x : M) : x ∈ kSubfield hF hcl ↔ tkK L x := Iff.rfl

/-- The data of a `TKVFModel` read from an `L_TK`-structure. -/
structure TKVFModel.Matches (D : TKVFModel hT hexp M) : Prop where
  K_iff : ∀ x, x ∈ D.K ↔ tkK L x
  vv_eq : D.vv = tkFun L .vv
  ac_eq : D.ac = tkFun L .ac
  π_eq : D.π = tkFun L .π
  exp_eq : D.exp = tkFun L .exp
  log_eq : D.log = tkFun L .log

omit [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M] [OrderTopology M] in
/-- The compatibility of the structure on `K` with the `L_TK`-structure, in the form needed for
relativization. -/
theorem expStructureOn_compat (S : Set M)
    (hS : ∀ {n} (f : L.Functions n) (x : Fin n → M), (∀ i, x i ∈ S) → funMap f x ∈ S)
    (hex : ∀ x ∈ S, tkFun L .exp x ∈ S) (hlo : ∀ x ∈ S, tkFun L .log x ∈ S) :
    let _ := expStructureOn S hS (tkFun L .exp) (tkFun L .log) hex hlo
    (∀ {n} (f : (Lexp L).Functions n) (x : Fin n → S),
      ((funMap f x : S) : M) = funMap ((expToTK L).onFunction f) (fun i => (x i : M))) ∧
    (∀ {n} (r : (Lexp L).Relations n) (x : Fin n → S),
      RelMap r x ↔ RelMap ((expToTK L).onRelation r) (fun i => (x i : M))) := by
  let _ := expStructureOn S hS (tkFun L .exp) (tkFun L .log) hex hlo
  refine ⟨fun {n} f x => ?_, fun {n} r x => ?_⟩
  · rcases f with f | f
    · exact ((LHom.sumInl : L →ᴸ LTK L).map_onFunction (M := M) f _).symm
    · cases f <;>
      · show tkFun L _ (x 0 : M) = _
        simp only [tkFun, tkSym]
        congr 1
        funext i
        fin_cases i
        rfl
  · rcases r with r | r
    · show RelMap r (fun i => (x i : M)) ↔ _
      rw [← LHom.map_onRelation (LHom.sumInl : L →ᴸ LTK L) r]
      rfl
    · exact r.elim

omit [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M] [OrderTopology M] in
/-- The relativized sentences of `T_exp` make `K` a model of `T_exp`. -/
theorem models_K_of_relTexp (S : Set M)
    (hS : ∀ {n} (f : L.Functions n) (x : Fin n → M), (∀ i, x i ∈ S) → funMap f x ∈ S)
    (hex : ∀ x ∈ S, tkFun L .exp x ∈ S) (hlo : ∀ x ∈ S, tkFun L .log x ∈ S)
    (hP : ∀ x : M, RelMap (kSym L) ![x] ↔ x ∈ S) (hrel : ∀ φ ∈ Texp, M ⊨ relTexpAx L φ) :
    @Theory.Model (Lexp L) S (expStructureOn S hS (tkFun L .exp) (tkFun L .log) hex hlo) Texp := by
  let _ := expStructureOn S hS (tkFun L .exp) (tkFun L .log) hex hlo
  obtain ⟨hfun, hrel'⟩ := expStructureOn_compat S hS hex hlo
  exact ⟨fun φ hφ => (model_relativizeMap_iff (expToTK L) (kSym L) hP hfun hrel' φ).mp (hrel φ hφ)⟩

omit [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M] [OrderTopology M] in
/-- Conversely, if `K` is a model of `T_exp`, the relativized sentences hold. -/
theorem relTexp_of_models_K (S : Set M)
    (hS : ∀ {n} (f : L.Functions n) (x : Fin n → M), (∀ i, x i ∈ S) → funMap f x ∈ S)
    (ex lo : M → M) (hex : ∀ x ∈ S, ex x ∈ S) (hlo : ∀ x ∈ S, lo x ∈ S)
    (hex' : ex = tkFun L .exp) (hlo' : lo = tkFun L .log)
    (hP : ∀ x : M, RelMap (kSym L) ![x] ↔ x ∈ S)
    (hmod : @Theory.Model (Lexp L) S (expStructureOn S hS ex lo hex hlo) Texp) :
    ∀ φ ∈ Texp, M ⊨ relTexpAx L φ := by
  subst hex' hlo'
  let _ := expStructureOn S hS (tkFun L .exp) (tkFun L .log) hex hlo
  obtain ⟨hfun, hrel'⟩ := expStructureOn_compat S hS hex hlo
  exact fun φ hφ => (model_relativizeMap_iff (expToTK L) (kSym L) hP hfun hrel' φ).mpr
    (Theory.realize_sentence_of_mem Texp hφ)

/-- A structure satisfying the axioms of `TKVF` gives a `TKVFModel`. -/
@[expose] noncomputable def TKVFModel.ofProps (hF : InterpretsOrderedFieldTerms (A := M) hT.terms)
    (h : TKProps hT Texp M) : TKVFModel hT hexp M where
  K := kSubfield hF h.closed
  vv := tkFun L .vv
  ac := tkFun L .ac
  π := tkFun L .π
  vv_zero := h.single .vvZero
  vv_mem := fun x hx => (h.single .vvMem x hx).1
  vv_ne_zero := fun x hx => (h.single .vvMem x hx).2
  vv_mul := h.single .vvMul
  vv_mono := fun x y hxy => h.single .vvMono x y hxy
  abs_vv_le_one_of_mem := h.single .vvK
  ac_zero := h.single .acZero
  ac_mem := fun x hx => (h.single .acMem x hx).1
  ac_ne_zero := fun x hx => (h.single .acMem x hx).2
  ac_mul := h.single .acMul
  ac_res := h.single .acRes
  ac_of_mem := h.single .acOfMem
  ac_congr := h.single .acCongr
  π_of_not_mem := h.single .πOff
  π_zero := h.single .πZero
  π_mul := fun x hx y hy => h.single .πMul x y hx hy
  vv_π := h.single .vvπ
  ac_π := h.single .acπ
  models_T := h.models_T
  interprets_terms := hF
  K_closed := h.closed
  exp := tkFun L .exp
  log := tkFun L .log
  exp_of_not_mem := h.single .expOff
  log_of_not_mem := h.single .logOff
  exp_mem := h.single .expMem
  log_mem := h.single .logMem
  K_models := models_K_of_relTexp _ h.closed _ _ (fun _ => Iff.rfl) h.relTexp
  tconvex := by
    let D : SignedValuedData M :=
      { K := kSubfield hF h.closed, vv := tkFun L .vv, ac := tkFun L .ac, π := tkFun L .π
        vv_zero := h.single .vvZero, vv_mem := fun x hx => (h.single .vvMem x hx).1
        vv_ne_zero := fun x hx => (h.single .vvMem x hx).2, vv_mul := h.single .vvMul
        vv_mono := fun x y hxy => h.single .vvMono x y hxy
        abs_vv_le_one_of_mem := h.single .vvK, ac_zero := h.single .acZero
        ac_mem := fun x hx => (h.single .acMem x hx).1
        ac_ne_zero := fun x hx => (h.single .acMem x hx).2, ac_mul := h.single .acMul
        ac_res := h.single .acRes, ac_of_mem := h.single .acOfMem
        ac_congr := h.single .acCongr, π_of_not_mem := h.single .πOff
        π_zero := h.single .πZero, π_mul := fun x hx y hy => h.single .πMul x y hx hy
        vv_π := h.single .vvπ
        ac_π := h.single .acπ }
    exact (isTConvex_iff D.valuationSubring D.ordConnected_valuationSubring).mpr
      (fun φ htot hcont x y hx hxy => h.tconvex φ htot hcont x y hx hxy)
  power_scheme := h.power

theorem TKVFModel.ofProps_matches (hF : InterpretsOrderedFieldTerms (A := M) hT.terms)
    (h : TKProps hT Texp M) : (TKVFModel.ofProps hT hexp hF h).Matches :=
  ⟨fun _ => Iff.rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A `TKVFModel` whose data are those of the structure satisfies the axioms of `TKVF`. -/
theorem TKVFModel.props_of_matches (D : TKVFModel hT hexp M) (hD : D.Matches) :
    TKProps hT Texp M := by
  obtain ⟨hK, hvv, hac, hπ, hexp', hlog⟩ := hD
  refine ⟨D.models_T, fun f x hx => (hK _).mp (D.K_closed f x fun i => (hK _).mpr (hx i)),
    ?_, ?_, ?_, ?_⟩
  · intro a
    cases a <;> simp only [singleProp, ← hK, ← hvv, ← hac, ← hπ, ← hexp', ← hlog]
    · exact D.exp_of_not_mem
    · exact D.log_of_not_mem
    · exact D.exp_mem
    · exact D.log_mem
    · exact D.vv_zero
    · exact fun x hx => ⟨D.vv_mem x hx, D.vv_ne_zero x hx⟩
    · exact D.vv_mul
    · exact fun x y hxy => D.vv_mono hxy
    · exact D.abs_vv_le_one_of_mem
    · exact D.ac_zero
    · exact fun x hx => ⟨D.ac_mem x hx, D.ac_ne_zero x hx⟩
    · exact D.ac_mul
    · exact D.ac_res
    · exact D.ac_of_mem
    · exact D.ac_congr
    · exact D.π_of_not_mem
    · exact D.π_zero
    · exact fun x y hx hy => D.π_mul x hx y hy
    · exact D.vv_π
    · exact D.ac_π
  · exact relTexp_of_models_K (D.K : Set M) D.K_closed D.exp D.log D.exp_mem D.log_mem hexp' hlog
      (fun x => (hK x).symm) D.K_models
  · intro φ htot hcont x y hx hxy
    rw [← hvv] at hx ⊢
    exact (isTConvex_iff _ D.ordConnected_valuationSubring).mp D.tconvex φ htot hcont x y hx hxy
  · intro e c y z hc hc0 hy hz
    rw [← hπ] at hz ⊢
    exact D.power_scheme e c y z ((hK c).mpr hc) hc0 hy hz

/-- Definition 2.11: an `L_TK`-structure whose `L_T`-reduct is an ordered field through the terms
of `T` is a model of `TKVF` if and only if its data form a `TKVFModel`. -/
theorem models_TKVF_iff (hF : InterpretsOrderedFieldTerms (A := M) hT.terms) :
    M ⊨ TKVF hT Texp ↔ ∃ D : TKVFModel hT hexp M, D.Matches := by
  rw [models_TKVF_iff_props hT Texp hF]
  constructor
  · intro h
    exact ⟨TKVFModel.ofProps hT hexp hF h, TKVFModel.ofProps_matches hT hexp hF h⟩
  · rintro ⟨D, hD⟩
    exact D.props_of_matches hT hexp hD

end Construction

section OfModel

variable {M : Type w} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

/-- The `L_TK`-structure carried by a `TKVFModel`. -/
@[instance_reducible, expose]
def TKVFModel.toLTKStructure (D : TKVFModel hT hexp M) : (LTK L).Structure M :=
  @Language.sumStructure L tkExtra M _ (tkExtraStructure (D.K : Set M) D.vv D.ac D.π D.exp D.log)

/-- Definition 2.11: the `L_TK`-structure of a `TKVFModel` is a model of `TKVF`. -/
theorem TKVFModel.models_TKVF (D : TKVFModel hT hexp M) :
    @Theory.Model (LTK L) M D.toLTKStructure (TKVF hT Texp) := by
  let _ : tkExtra.Structure M := tkExtraStructure (D.K : Set M) D.vv D.ac D.π D.exp D.log
  refine (models_TKVF_iff hT hexp D.interprets_terms).mpr ⟨D, ?_⟩
  exact ⟨fun _ => Iff.rfl, funext fun _ => rfl, funext fun _ => rfl, funext fun _ => rfl,
    funext fun _ => rfl, funext fun _ => rfl⟩

end OfModel

/-- Every model of `TKVF` is an ordered field through the terms of `T`, so `models_TKVF_iff`
applies to it with the `L_T`-reduct. -/
theorem hasOrderedFieldStructure_of_models_TKVF {M : Type w} [(LTK L).Structure M]
    (h : M ⊨ TKVF hT Texp) :
    letI : L.Structure M := (LHom.sumInl : L →ᴸ LTK L).reduct M
    HasOrderedFieldStructure hT.terms M := by
  let _ : L.Structure M := (LHom.sumInl : L →ᴸ LTK L).reduct M
  have hsub : (LHom.sumInl : L →ᴸ LTK L).onTheory T ⊆ TKVF hT Texp :=
    fun φ hφ => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hφ))))
  have : M ⊨ T := (LHom.onTheory_model _ T).mp (h.mono hsub)
  exact hT.orderedField M

end PseudoExp.Section2
