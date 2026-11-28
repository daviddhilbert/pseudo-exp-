module

public import PseudoExpSection2.KTraces
public import PseudoExpSection2.Substructures

/-!
# Lemma 2.8: traces on `K` of quantifier-free formulas without `vv, ac, π`

Lemma 2.8 of the paper: let `φ(X, a)` be quantifier-free, with `VF`-variables `X` and parameters
`a`, and suppose none of `vv, ac, π` occurs in it. Then `A = {x ∈ K^m | φ(x, a)}` is
`L_exp(K)`-definable in `K`.

Here `φ` is a quantifier-free formula of `L_T + K + exp + log` (`LKE L`). `K` carries its
`L_exp`-structure (`kExpLogStructure`): the `L_T`-structure induced from `VF`, and `exp`, `log`
restricted to `K`.

The paper argues by induction on the nesting depth of `exp` and `log`. The Lean proof is an
induction on terms instead, with the same idea: replace `exp(t(X))` and `log(t(X))` by new
`K`-valued variables.

* On `K^m`, every term of `L_T + K + exp + log` is given piecewise by an `L_T`-term evaluated at
  `(x, g(x))`, where `g : K^m → K^k` has an `L_exp(K)`-definable graph (`TermDecomp`).
* The key step (`definable_eval`): a quantifier-free `L_T + K`-condition on `(x, g(x))` defines an
  `L_exp(K)`-definable set of `x`. This uses Lemma 2.7 on `K^(m+k)` and projects along the graph
  of `g`.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u v w

variable {L : Language.{u, v}}

/-! ### The language `L_T + K + exp + log` -/

/-- `K`, `exp` and `log`. -/
@[expose] def kExpLang : Language.{0, 0} := ⟨ExpLogFunctions, KOnlyRel⟩

/-- `L_T + K + exp + log`: the symbols of `L_TK` other than `vv, ac, π`. -/
abbrev LKE (L : Language.{u, v}) : Language := L.sum kExpLang

/-- The interpretation of `K`, `exp`, `log` by given data. -/
@[instance_reducible, expose]
def kExpStructure {M : Type*} (K : Set M) (ex lo : M → M) : kExpLang.Structure M where
  funMap {n} f x := match n, f, x with
    | _, ExpLogFunctions.exp, x => ex (x 0)
    | _, ExpLogFunctions.log, x => lo (x 0)
  RelMap {n} r x := match n, r, x with
    | _, KOnlyRel.K, x => x 0 ∈ K

/-- A formula with parameters defines a definable set. -/
theorem definable_formula_params {L' : Language} {N : Type*} [L'.Structure N] {n q : ℕ}
    (b : Fin q → N) (θ : L'.Formula (Fin n ⊕ Fin q)) :
    (Set.univ : Set N).Definable L' {z | θ.Realize (Sum.elim z b)} := by
  rw [Set.definable_iff_exists_formula_sum]
  refine ⟨θ.relabel (Sum.elim Sum.inr (fun j => Sum.inl ⟨b j, Set.mem_univ _⟩)), ?_⟩
  ext z
  simp only [Set.mem_ofPred_eq, Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext w
  rcases w with i | j <;> rfl

/-- A parameter-free formula defines a definable set. -/
theorem definable_formula_noparams {L' : Language} {N : Type*} [L'.Structure N] {n : ℕ}
    (θ : L'.Formula (Fin n)) : (Set.univ : Set N).Definable L' {z | θ.Realize z} := by
  have := definable_formula_params (L' := L') (N := N) (Fin.elim0 : Fin 0 → N)
    (θ.relabel (Sum.inl : Fin n → Fin n ⊕ Fin 0))
  convert this using 1
  ext z
  simp only [Set.mem_ofPred_eq, Formula.realize_relabel]
  rfl

variable (L) in
/-- The predicate symbol `K` of `L_T + K`. -/
@[expose] def kSymLK : (LK L).Relations 1 := Sum.inr KOnlyRel.K

variable (L) in
/-- The function symbol `exp` or `log` of `L_exp`. -/
@[expose] def expLogSym (f : ExpLogFunctions 1) : (Lexp L).Functions 1 := Sum.inr f

variable {T : L.Theory} {E : Type w} [Field E] {hT : Hypogenous T E} {Texp : (Lexp L).Theory}
  {hexp : Epigenous T Texp hT.terms}

namespace TKVFModel

variable {M : Type w} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M] (D : TKVFModel hT hexp M)

/-- `exp` and `log` on `K`. -/
@[instance_reducible, expose]
def kExpLogStructure : expLogLanguage.Structure D.kSubstructure where
  funMap {n} f x := match n, f, x with
    | _, ExpLogFunctions.exp, x => ⟨D.exp (x 0), D.exp_mem _ (x 0).2⟩
    | _, ExpLogFunctions.log, x => ⟨D.log (x 0), D.log_mem _ (x 0).2⟩
  RelMap {_n} r := Empty.elim r

/-- The graph of a function `K^m → K^k`, as a subset of `K^(m+k)`. -/
@[expose] def graphOf {m k : ℕ} (g : (Fin m → D.kSubstructure) → Fin k → D.kSubstructure) :
    Set (Fin (m + k) → D.kSubstructure) :=
  {z | g (fun i => z (Fin.castAdd k i)) = fun j => z (Fin.natAdd m j)}

/-- A function `K^m → K^k` with an `L_exp(K)`-definable graph. -/
@[expose] def DefFun {m k : ℕ} (g : (Fin m → D.kSubstructure) → Fin k → D.kSubstructure) : Prop :=
  letI := D.kExpLogStructure
  (Set.univ : Set D.kSubstructure).Definable (Lexp L) (D.graphOf g)

/-- The key step: a quantifier-free `L_T + K`-condition on `(x, g(x))` defines an
`L_exp(K)`-definable set of `x`. -/
theorem definable_eval (hMS : MarkerSteinhornTame.{u, v, w} T hT.terms) {m k p : ℕ}
    (a : Fin p → M) (g : (Fin m → D.kSubstructure) → Fin k → D.kSubstructure) (hg : D.DefFun g)
    (θ : (LK L).Formula (Fin (m + k) ⊕ Fin p)) (hθ : θ.IsQF) :
    letI := kOnlyStructure (D.K : Set M)
    letI := D.kExpLogStructure
    (Set.univ : Set D.kSubstructure).Definable (Lexp L)
      {x | θ.Realize (Sum.elim (fun i => ((Fin.append x (g x) i : D.kSubstructure) : M)) a)} := by
  let _ := kOnlyStructure (D.K : Set M)
  let _ := D.kExpLogStructure
  have hC := (D.lemma_2_7 hMS a θ hθ).map_expansion (LHom.sumInl : L →ᴸ Lexp L)
  have himg := (hC.inter hg).image_comp (Fin.castAdd k : Fin m → Fin (m + k))
  convert himg using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_inter_iff, kTrace, graphOf]
  constructor
  · intro hx
    refine ⟨Fin.append x (g x), ⟨hx, ?_⟩, ?_⟩
    · simp only [Fin.append_left, Fin.append_right]
    · funext i
      simp only [Function.comp_apply, Fin.append_left]
  · rintro ⟨z, ⟨hz, hzg⟩, rfl⟩
    have hz' : Fin.append (fun i => z (Fin.castAdd k i)) (g fun i => z (Fin.castAdd k i)) = z := by
      rw [hzg]
      exact Fin.append_castAdd_natAdd
    have hz'' : (fun i => ((Fin.append (z ∘ Fin.castAdd k) (g (z ∘ Fin.castAdd k)) i :
        D.kSubstructure) : M)) = fun i => (z i : M) := by
      funext i
      exact congrArg Subtype.val (congrFun hz' i)
    rw [hz'']
    exact hz

theorem exp_mem_K (v : M) : D.exp v ∈ D.K := by
  by_cases hv : v ∈ D.K
  · exact D.exp_mem v hv
  · rw [D.exp_of_not_mem v hv]; exact D.K.zero_mem

theorem log_mem_K (v : M) : D.log v ∈ D.K := by
  by_cases hv : v ∈ D.K
  · exact D.log_mem v hv
  · rw [D.log_of_not_mem v hv]; exact D.K.zero_mem

/-! ### Appending coordinates -/

/-- The inclusion of the first block `x, y₁` into `x, y₁, y₂`. -/
@[expose] def emb₁ (m k₁ k₂ : ℕ) : Fin (m + k₁) → Fin (m + (k₁ + k₂)) :=
  Fin.append (Fin.castAdd (k₁ + k₂)) (fun j => Fin.natAdd m (Fin.castAdd k₂ j))

/-- The inclusion of `x, y₂` into `x, y₁, y₂`. -/
@[expose] def emb₂ (m k₁ k₂ : ℕ) : Fin (m + k₂) → Fin (m + (k₁ + k₂)) :=
  Fin.append (Fin.castAdd (k₁ + k₂)) (fun j => Fin.natAdd m (Fin.natAdd k₁ j))

omit [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M] [OrderTopology M]
  [L.Structure M] in
theorem append_comp_emb₁ {α : Type*} {m k₁ k₂ : ℕ} (x : Fin m → α) (y₁ : Fin k₁ → α)
    (y₂ : Fin k₂ → α) : Fin.append x (Fin.append y₁ y₂) ∘ emb₁ m k₁ k₂ = Fin.append x y₁ := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [emb₁]

omit [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M] [OrderTopology M]
  [L.Structure M] in
theorem append_comp_emb₂ {α : Type*} {m k₁ k₂ : ℕ} (x : Fin m → α) (y₁ : Fin k₁ → α)
    (y₂ : Fin k₂ → α) : Fin.append x (Fin.append y₁ y₂) ∘ emb₂ m k₁ k₂ = Fin.append x y₂ := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [emb₂]

omit [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M] [OrderTopology M]
  [L.Structure M] in
theorem append_eq_iff {α : Type*} {k₁ k₂ : ℕ} (y₁ : Fin k₁ → α) (y₂ : Fin k₂ → α)
    (w : Fin (k₁ + k₂) → α) :
    Fin.append y₁ y₂ = w ↔ y₁ = (fun j => w (Fin.castAdd k₂ j)) ∧ y₂ = fun j => w (Fin.natAdd k₁ j) := by
  constructor
  · rintro rfl
    exact ⟨by funext j; simp, by funext j; simp⟩
  · rintro ⟨rfl, rfl⟩
    exact Fin.append_castAdd_natAdd

theorem defFun_append {m k₁ k₂ : ℕ} {g₁ : (Fin m → D.kSubstructure) → Fin k₁ → D.kSubstructure}
    {g₂ : (Fin m → D.kSubstructure) → Fin k₂ → D.kSubstructure} (h₁ : D.DefFun g₁)
    (h₂ : D.DefFun g₂) : D.DefFun (fun x => Fin.append (g₁ x) (g₂ x)) := by
  let _ := D.kExpLogStructure
  have h := (h₁.preimage_comp (emb₁ m k₁ k₂)).inter (h₂.preimage_comp (emb₂ m k₁ k₂))
  unfold DefFun
  convert h using 1
  ext z
  simp only [graphOf, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply,
    emb₁, emb₂, Fin.append_left, Fin.append_right]
  exact append_eq_iff _ _ _

/-! ### Terms as `L_T`-terms along a definable function -/

/-- On `K^m`, the family of terms `s` is given by `L_T`-terms `u` evaluated at `(x, g(x))`,
where `g : K^m → K^k` has an `L_exp(K)`-definable graph. -/
structure TermDecomp {m p n : ℕ} (a : Fin p → M) (s : Fin n → (LKE L).Term (Fin m ⊕ Fin p)) where
  k : ℕ
  g : (Fin m → D.kSubstructure) → Fin k → D.kSubstructure
  hg : D.DefFun g
  u : Fin n → L.Term (Fin (m + k) ⊕ Fin p)
  spec : ∀ (x : Fin m → D.kSubstructure) (j : Fin n),
    letI := kExpStructure (D.K : Set M) D.exp D.log
    (s j).realize (Sum.elim (fun i => (x i : M)) a) =
      (u j).realize (Sum.elim (fun i => ((Fin.append x (g x) i : D.kSubstructure) : M)) a)

theorem defFun_zero {m : ℕ} : D.DefFun (fun _ : Fin m → D.kSubstructure => (Fin.elim0 : Fin 0 → _)) := by
  let _ := D.kExpLogStructure
  unfold DefFun
  convert (Set.definable_univ : (Set.univ : Set D.kSubstructure).Definable (Lexp L) _) using 1
  ext z
  simp only [graphOf, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  funext j
  exact j.elim0

/-- A relabeled term along a reindexing that preserves the evaluation tuple. -/
theorem realize_relabel_emb {m k k' p : ℕ} (a : Fin p → M) (t : L.Term (Fin (m + k) ⊕ Fin p))
    (e : Fin (m + k) → Fin (m + k')) (z : Fin (m + k') → D.kSubstructure)
    (z₀ : Fin (m + k) → D.kSubstructure) (hz : z ∘ e = z₀) :
    (t.relabel (Sum.map e id)).realize (Sum.elim (fun i => (z i : M)) a) =
      t.realize (Sum.elim (fun i => (z₀ i : M)) a) := by
  rw [Term.realize_relabel]
  congr 1
  funext w
  rcases w with i | j
  · simp only [Function.comp_apply, Sum.map_inl, Sum.elim_inl]
    rw [← hz]
    rfl
  · rfl

/-- The decomposition of the empty family. -/
noncomputable def termDecompNil {m p : ℕ} (a : Fin p → M) :
    D.TermDecomp a (Fin.elim0 : Fin 0 → (LKE L).Term (Fin m ⊕ Fin p)) where
  k := 0
  g := fun _ => Fin.elim0
  hg := D.defFun_zero
  u := Fin.elim0
  spec := fun _ j => j.elim0

/-- Decompositions of a term and of a family combine. -/
noncomputable def termDecompCons {m p n : ℕ} (a : Fin p → M)
    {s₀ : (LKE L).Term (Fin m ⊕ Fin p)} {ts : Fin n → (LKE L).Term (Fin m ⊕ Fin p)}
    (D₀ : D.TermDecomp a ![s₀]) (Dt : D.TermDecomp a ts) :
    D.TermDecomp a (Fin.cons s₀ ts) where
  k := D₀.k + Dt.k
  g := fun x => Fin.append (D₀.g x) (Dt.g x)
  hg := D.defFun_append D₀.hg Dt.hg
  u := Fin.cons ((D₀.u 0).relabel (Sum.map (emb₁ m D₀.k Dt.k) id))
    (fun j => (Dt.u j).relabel (Sum.map (emb₂ m D₀.k Dt.k) id))
  spec := by
    intro x j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.cons_zero]
      rw [D.realize_relabel_emb a _ _ _ _ (append_comp_emb₁ x _ _)]
      exact D₀.spec x 0
    · simp only [Fin.cons_succ]
      rw [D.realize_relabel_emb a _ _ _ _ (append_comp_emb₂ x _ _)]
      exact Dt.spec x j

theorem nonempty_termDecomp_of_forall {m p n : ℕ} (a : Fin p → M)
    (ts : Fin n → (LKE L).Term (Fin m ⊕ Fin p))
    (h : ∀ j, Nonempty (D.TermDecomp a ![ts j])) : Nonempty (D.TermDecomp a ts) := by
  induction n with
  | zero =>
    have : ts = Fin.elim0 := funext fun j => j.elim0
    subst this
    exact ⟨D.termDecompNil a⟩
  | succ n ih =>
    obtain ⟨D₀⟩ := h 0
    obtain ⟨Dt⟩ := ih (Fin.tail ts) (fun j => h j.succ)
    rw [← Fin.cons_self_tail ts]
    exact ⟨D.termDecompCons a D₀ Dt⟩

/-! ### The step for `exp` and `log` -/

/-- `exp` or `log` on `VF`. -/
@[expose] def kFun : ExpLogFunctions 1 → M → M
  | .exp => D.exp
  | .log => D.log

theorem kFun_mem (f : ExpLogFunctions 1) (v : M) : D.kFun f v ∈ D.K := by
  cases f
  · exact D.exp_mem_K v
  · exact D.log_mem_K v

theorem kFun_of_not_mem (f : ExpLogFunctions 1) {v : M} (hv : v ∉ D.K) : D.kFun f v = 0 := by
  cases f
  · exact D.exp_of_not_mem v hv
  · exact D.log_of_not_mem v hv

omit [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M] [OrderTopology M]
  [L.Structure M] in
theorem snoc_eq_iff {α : Type*} {k : ℕ} (y : Fin k → α) (e : α) (w : Fin (k + 1) → α) :
    Fin.snoc y e = w ↔ y = (fun j => w (Fin.castSucc j)) ∧ e = w (Fin.last k) := by
  constructor
  · rintro rfl
    exact ⟨by funext j; simp, by simp⟩
  · rintro ⟨rfl, rfl⟩
    exact Fin.snoc_init_self w

/-- The inclusion of `x, y` into `x, y, e`. -/
@[expose] def embSnoc (m k : ℕ) : Fin (m + k) → Fin (m + (k + 1)) :=
  Fin.append (Fin.castAdd (k + 1)) (fun j => Fin.natAdd m (Fin.castSucc j))

omit [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M] [OrderTopology M]
  [L.Structure M] in
theorem append_snoc_comp_embSnoc {α : Type*} {m k : ℕ} (x : Fin m → α) (y : Fin k → α) (e : α) :
    Fin.append x (Fin.snoc y e) ∘ embSnoc m k = Fin.append x y := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [embSnoc]

/-- The step for `exp` and `log`: a new `K`-valued coordinate `kFun f (u(x, g(x)))`. -/
theorem defFun_snoc (hMS : MarkerSteinhornTame.{u, v, w} T hT.terms) {m p k : ℕ} (a : Fin p → M)
    (g : (Fin m → D.kSubstructure) → Fin k → D.kSubstructure) (hg : D.DefFun g)
    (U : L.Term (Fin (m + k) ⊕ Fin p)) (f : ExpLogFunctions 1) :
    D.DefFun (fun x => Fin.snoc (g x) (⟨D.kFun f
      (U.realize (Sum.elim (fun i => ((Fin.append x (g x) i : D.kSubstructure) : M)) a)),
      D.kFun_mem f _⟩ : D.kSubstructure)) := by
  let _ := kOnlyStructure (D.K : Set M)
  let _ := D.kExpLogStructure
  -- the value `U` read off a point of `K^(m + (k + 1))`
  let V : L.Term (Fin (m + (k + 1)) ⊕ Fin p) := U.relabel (Sum.map (embSnoc m k) id)
  have hV : ∀ z : Fin (m + (k + 1)) → D.kSubstructure,
      V.realize (Sum.elim (fun i => (z i : M)) a) =
        U.realize (Sum.elim (fun i => (((z ∘ embSnoc m k) i : D.kSubstructure) : M)) a) :=
    fun z => D.realize_relabel_emb a U _ z _ rfl
  let last : Fin (m + (k + 1)) := Fin.natAdd m (Fin.last k)
  -- `C`: the new coordinate is `kFun f` of the value
  let C : Set (Fin (m + (k + 1)) → D.kSubstructure) :=
    {z | D.kFun f (V.realize (Sum.elim (fun i => (z i : M)) a)) = (z last : M)}
  have hgraph : D.graphOf (fun x => Fin.snoc (g x) (⟨D.kFun f
      (U.realize (Sum.elim (fun i => ((Fin.append x (g x) i : D.kSubstructure) : M)) a)),
      D.kFun_mem f _⟩ : D.kSubstructure)) =
      (fun z => z ∘ embSnoc m k) ⁻¹' D.graphOf g ∩ C := by
    ext z
    simp only [graphOf, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, C]
    rw [snoc_eq_iff]
    have hpre : (g (fun i => (z ∘ embSnoc m k) (Fin.castAdd k i)) =
        fun j => (z ∘ embSnoc m k) (Fin.natAdd m j)) ↔
        g (fun i => z (Fin.castAdd (k + 1) i)) = fun j => z (Fin.natAdd m (Fin.castSucc j)) := by
      simp [embSnoc]
    rw [hpre]
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨h₁, ?_⟩
      have hz : Fin.append (fun i => z (Fin.castAdd (k + 1) i)) (g fun i => z (Fin.castAdd (k + 1) i))
          = z ∘ embSnoc m k := by
        rw [h₁]
        funext i
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [embSnoc]
      rw [hV, ← hz]
      exact congrArg Subtype.val h₂
    · rintro ⟨h₁, h₂⟩
      refine ⟨h₁, ?_⟩
      have hz : Fin.append (fun i => z (Fin.castAdd (k + 1) i)) (g fun i => z (Fin.castAdd (k + 1) i))
          = z ∘ embSnoc m k := by
        rw [h₁]
        funext i
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [embSnoc]
      apply Subtype.ext
      rw [hV, ← hz] at h₂
      exact h₂
  -- `C` is the union of the case `V ∈ K` and the case `V ∉ K`
  let zeroL : L.Term (Fin (m + (k + 1)) ⊕ Fin p) := hT.terms.zero.relabel Empty.elim
  let θout : (LK L).Formula (Fin (m + (k + 1)) ⊕ Fin p) :=
    (Relations.formula₁ (kSymLK L) ((LHom.sumInl : L →ᴸ LK L).onTerm V)).not ⊓
      Term.equal (Term.var (Sum.inl last)) ((LHom.sumInl : L →ᴸ LK L).onTerm zeroL)
  have hout := (D.lemma_2_7 hMS a θout
    (((isQF_formula₁ _ _).not).inf (isQF_equal _ _))).map_expansion (LHom.sumInl : L →ᴸ Lexp L)
  let θin₁ : L.Formula (Fin (m + (k + 1) + 1) ⊕ Fin p) :=
    Term.equal (V.relabel (Sum.map Fin.castSucc id)) (Term.var (Sum.inl (Fin.last _)))
  have hin₁ := (D.definable_kTrace hMS (definable_of_formula a θin₁)).map_expansion
    (LHom.sumInl : L →ᴸ Lexp L)
  let θin₂ : (Lexp L).Formula (Fin (m + (k + 1) + 1)) :=
    Term.equal (Term.var (Fin.castSucc last))
      (Functions.apply₁ (expLogSym L f) (Term.var (Fin.last _)))
  have hin₂ := definable_formula_noparams (N := D.kSubstructure) θin₂
  have hin := (hin₁.inter hin₂).image_comp (Fin.castSucc : Fin (m + (k + 1)) → _)
  have hKiff : ∀ w : Fin (m + (k + 1)) ⊕ Fin p → M,
      (Relations.formula₁ (kSymLK L) ((LHom.sumInl : L →ᴸ LK L).onTerm V)).Realize w ↔
        V.realize w ∈ (D.K : Set M) := by
    intro w
    rw [Formula.realize_rel₁, LHom.realize_onTerm]
    exact Iff.rfl
  have hzero : ∀ w : Fin (m + (k + 1)) ⊕ Fin p → M,
      ((LHom.sumInl : L →ᴸ LK L).onTerm zeroL).realize w = 0 := by
    intro w
    rw [LHom.realize_onTerm, Term.realize_relabel]
    have := D.interprets_terms.zero
    convert this using 2
  have happ : ∀ x : Fin (m + (k + 1) + 1) → D.kSubstructure,
      Term.realize x (Functions.apply₁ (expLogSym L f) (Term.var (Fin.last _))) =
        ⟨D.kFun f (x (Fin.last _)), D.kFun_mem f _⟩ := by
    intro x
    cases f <;> rfl
  have hcomp : ∀ x : Fin (m + (k + 1) + 1) → D.kSubstructure,
      (Sum.elim (fun i => (x i : M)) a ∘ Sum.map Fin.castSucc id) =
        Sum.elim (fun i => (((x ∘ Fin.castSucc) i : D.kSubstructure) : M)) a := by
    intro x
    funext w
    rcases w with i | j <;> rfl
  have hC : (Set.univ : Set D.kSubstructure).Definable (Lexp L) C := by
    convert hin.union hout using 1
    ext z
    simp only [C, Set.mem_union, Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, kTrace,
      θin₁, θin₂, θout, Formula.realize_equal, Formula.realize_inf, Formula.realize_not,
      Term.realize_var, Term.realize_relabel, Sum.elim_inl]
    rw [hKiff, hzero]
    simp only [hcomp, happ]
    by_cases hv : V.realize (Sum.elim (fun i => (z i : M)) a) ∈ (D.K : Set M)
    · constructor
      · intro h
        refine Or.inl ⟨Fin.snoc z ⟨_, hv⟩, ⟨?_, ?_⟩, ?_⟩
        · rw [Fin.snoc_comp_castSucc, Fin.snoc_last]
        · rw [Fin.snoc_castSucc, Fin.snoc_last]
          exact Subtype.ext h.symm
        · exact Fin.snoc_comp_castSucc
      · rintro (⟨x, ⟨h₁, h₂⟩, rfl⟩ | ⟨h₁, -⟩)
        · rw [h₁]
          exact (congrArg Subtype.val h₂).symm
        · exact absurd hv h₁
    · rw [D.kFun_of_not_mem f hv]
      constructor
      · intro h
        exact Or.inr ⟨hv, h.symm⟩
      · rintro (⟨x, ⟨h₁, -⟩, rfl⟩ | ⟨-, h₂⟩)
        · exact absurd (h₁ ▸ (x (Fin.last _)).2) hv
        · exact h₂.symm
  unfold DefFun
  rw [hgraph]
  exact (hg.preimage_comp (embSnoc m k)).inter hC

/-! ### Every term decomposes -/

/-- On `K^m`, every term of `L_T + K + exp + log` is an `L_T`-term evaluated at `(x, g(x))`
for some `g` with `L_exp(K)`-definable graph. -/
theorem nonempty_termDecomp (hMS : MarkerSteinhornTame.{u, v, w} T hT.terms) {m p : ℕ}
    (a : Fin p → M) (s : (LKE L).Term (Fin m ⊕ Fin p)) : Nonempty (D.TermDecomp a ![s]) := by
  induction s with
  | var z =>
    rcases z with i | j
    · refine ⟨⟨0, fun _ => Fin.elim0, D.defFun_zero, ![Term.var (Sum.inl (Fin.castAdd 0 i))], ?_⟩⟩
      intro x j
      fin_cases j
      simp
    · refine ⟨⟨0, fun _ => Fin.elim0, D.defFun_zero, ![Term.var (Sum.inr j)], ?_⟩⟩
      intro x j'
      fin_cases j'
      simp
  | func f ts ih =>
    rcases f with f | f
    · obtain ⟨Dts⟩ := D.nonempty_termDecomp_of_forall a ts ih
      refine ⟨⟨Dts.k, Dts.g, Dts.hg, ![Term.func f Dts.u], ?_⟩⟩
      intro x j
      fin_cases j
      let _ := kExpStructure (D.K : Set M) D.exp D.log
      show funMap ((LHom.sumInl : L →ᴸ LKE L).onFunction f) (fun i => (ts i).realize _) =
        funMap f (fun i => (Dts.u i).realize _)
      rw [LHom.map_onFunction]
      congr 1
      funext i
      exact Dts.spec x i
    · cases f with
      | exp =>
        obtain ⟨D₀⟩ := ih 0
        refine ⟨⟨D₀.k + 1, _, D.defFun_snoc hMS a D₀.g D₀.hg (D₀.u 0) .exp,
          ![Term.var (Sum.inl (Fin.natAdd m (Fin.last D₀.k)))], ?_⟩⟩
        intro x j
        fin_cases j
        let _ := kExpStructure (D.K : Set M) D.exp D.log
        show D.exp ((ts 0).realize _) = _
        have h0 := D₀.spec x 0
        simp only [Matrix.cons_val_zero] at h0
        rw [h0]
        show _ = ((Fin.append x (Fin.snoc (D₀.g x) _) (Fin.natAdd m (Fin.last D₀.k)) :
          D.kSubstructure) : M)
        rw [Fin.append_right, Fin.snoc_last]
        rfl
      | log =>
        obtain ⟨D₀⟩ := ih 0
        refine ⟨⟨D₀.k + 1, _, D.defFun_snoc hMS a D₀.g D₀.hg (D₀.u 0) .log,
          ![Term.var (Sum.inl (Fin.natAdd m (Fin.last D₀.k)))], ?_⟩⟩
        intro x j
        fin_cases j
        let _ := kExpStructure (D.K : Set M) D.exp D.log
        show D.log ((ts 0).realize _) = _
        have h0 := D₀.spec x 0
        simp only [Matrix.cons_val_zero] at h0
        rw [h0]
        show _ = ((Fin.append x (Fin.snoc (D₀.g x) _) (Fin.natAdd m (Fin.last D₀.k)) :
          D.kSubstructure) : M)
        rw [Fin.append_right, Fin.snoc_last]
        rfl

/-- Lemma 2.8: the trace on `K^m` of a quantifier-free formula of `L_T + K + exp + log`, with
parameters from `VF`, is `L_exp`-definable in `K`, with parameters from `K`. -/
theorem lemma_2_8 (hMS : MarkerSteinhornTame.{u, v, w} T hT.terms) {m p : ℕ} (a : Fin p → M)
    (φ : (LKE L).Formula (Fin m ⊕ Fin p)) (hφ : φ.IsQF) :
    letI := kExpStructure (D.K : Set M) D.exp D.log
    letI := D.kExpLogStructure
    (Set.univ : Set D.kSubstructure).Definable (Lexp L)
      {x | φ.Realize (Sum.elim (fun i => (x i : M)) a)} := by
  let _ := kExpStructure (D.K : Set M) D.exp D.log
  let _ := D.kExpLogStructure
  let _ := kOnlyStructure (D.K : Set M)
  let r : (Fin m ⊕ Fin p) ⊕ Fin 0 → Fin m ⊕ Fin p := Sum.elim id Fin.elim0
  have hr : ∀ (x : Fin m → D.kSubstructure) (t : (LKE L).Term ((Fin m ⊕ Fin p) ⊕ Fin 0)),
      t.realize (Sum.elim (Sum.elim (fun i => (x i : M)) a) default) =
        (t.relabel r).realize (Sum.elim (fun i => (x i : M)) a) := by
    intro x t
    rw [Term.realize_relabel]
    congr 1
    funext z
    rcases z with z | i
    · rfl
    · exact i.elim0
  have hdec : ∀ {n : ℕ} (ts : Fin n → (LKE L).Term ((Fin m ⊕ Fin p) ⊕ Fin 0)),
      Nonempty (D.TermDecomp a (fun i => (ts i).relabel r)) := fun ts =>
    D.nonempty_termDecomp_of_forall a _ (fun j => D.nonempty_termDecomp hMS a _)
  induction hφ with
  | falsum =>
    convert (Set.definable_empty : (Set.univ : Set D.kSubstructure).Definable (Lexp L) _) using 1
    ext x
    simp [Formula.Realize, BoundedFormula.Realize]
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ =>
      obtain ⟨Dd⟩ := hdec ![t₁, t₂]
      let θ : (LK L).Formula (Fin (m + Dd.k) ⊕ Fin p) :=
        Term.equal ((LHom.sumInl : L →ᴸ LK L).onTerm (Dd.u 0))
          ((LHom.sumInl : L →ᴸ LK L).onTerm (Dd.u 1))
      convert D.definable_eval hMS a Dd.g Dd.hg θ (isQF_equal _ _) using 1
      ext x
      simp only [Set.mem_ofPred_eq, θ, Formula.realize_equal, LHom.realize_onTerm]
      show t₁.realize (Sum.elim (Sum.elim (fun i => (x i : M)) a) default) =
        t₂.realize (Sum.elim (Sum.elim (fun i => (x i : M)) a) default) ↔ _
      have h0 := Dd.spec x 0
      have h1 := Dd.spec x 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      rw [hr, hr, h0, h1]
    | rel R ts =>
      obtain ⟨Dd⟩ := hdec ts
      rcases R with R | R
      · let θ : (LK L).Formula (Fin (m + Dd.k) ⊕ Fin p) :=
          Relations.formula ((LHom.sumInl : L →ᴸ LK L).onRelation R)
            (fun i => (LHom.sumInl : L →ᴸ LK L).onTerm (Dd.u i))
        convert D.definable_eval hMS a Dd.g Dd.hg θ (BoundedFormula.IsAtomic.rel _ _).isQF using 1
        ext x
        simp only [Set.mem_ofPred_eq, θ, Formula.realize_rel, LHom.realize_onTerm,
          LHom.map_onRelation]
        show RelMap ((LHom.sumInl : L →ᴸ LKE L).onRelation R)
          (fun i => (ts i).realize (Sum.elim (Sum.elim (fun i => (x i : M)) a) default)) ↔ _
        rw [LHom.map_onRelation]
        simp only [hr, Dd.spec]
      · cases R
        let θ : (LK L).Formula (Fin (m + Dd.k) ⊕ Fin p) :=
          Relations.formula₁ (kSymLK L) ((LHom.sumInl : L →ᴸ LK L).onTerm (Dd.u 0))
        convert D.definable_eval hMS a Dd.g Dd.hg θ (isQF_formula₁ _ _) using 1
        ext x
        simp only [Set.mem_ofPred_eq, θ, Formula.realize_rel₁, LHom.realize_onTerm]
        show (ts 0).realize (Sum.elim (Sum.elim (fun i => (x i : M)) a) default) ∈ (D.K : Set M) ↔ _
        rw [hr, Dd.spec x 0]
        exact Iff.rfl
  | imp h₁ h₂ ih₁ ih₂ =>
    convert ih₁.compl.union ih₂ using 1
    ext x
    simp only [Set.mem_ofPred_eq, Formula.Realize, BoundedFormula.Realize, Set.mem_union,
      Set.mem_compl_iff]
    tauto

end TKVFModel

end PseudoExp.Section2
