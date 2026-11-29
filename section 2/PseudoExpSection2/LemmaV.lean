module

public import PseudoExpSection2.FinitenessClaim
public import PseudoExpSection2.DefinableFunctions
public import PseudoExpSection2.ExpTraces

/-!
# Values and angular components of terms on `K^m`

The inductive step of the proof of Proposition 2.9 rests on the following (`lemmaV`): for an
`L_T`-term `t(X, Z)` and parameters `a` from `VF`, there are finitely many `L_T(K)`-definable sets
covering `K^m` such that on each of them `vv(t(X, a))` is constant and `ac(t(X, a))` is an
`L_T(K)`-definable function of `X` (`GoodPiece`).

The proof is the one in the paper, by induction on `m`:
* on the points with a zero coordinate, and on the exceptional set `V` of Lemma 3.28, which has
  empty interior and so is covered by graphs of definable functions (cell decomposition), given
  piecewise by terms (Corollary 2.15 for `T`), the term reduces to fewer variables;
* off these, `t` is `rv`-contractible (Lemma 3.28), so `|vv t|` is a map from residues to values
  definable in `(VF, 𝒪)`, with finite image by the finiteness claim; its fibers, and the graph of
  `ac t`, are sets of residues definable in `(VF, 𝒪)`, hence `L_T(K)`-definable (Theorem A).
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

/-! ### Good pieces -/

variable (D : TKVFModel hT hexp M) in
/-- On `P`, `vv(t(X, a))` is constant and `ac(t(X, a))` is an `L_T(K)`-definable function; and `P`
is `L_T(K)`-definable. -/
@[expose] def GoodPiece {m p : ℕ} (t : L.Term (Fin m ⊕ Fin p)) (a : Fin p → M)
    (P : Set (Fin m → D.kSubstructure)) : Prop :=
  (Set.univ : Set D.kSubstructure).Definable L P ∧
  (∀ X ∈ P, ∀ X' ∈ P, D.vv (t.realize (Sum.elim (fun i => (X i : M)) a)) =
    D.vv (t.realize (Sum.elim (fun i => (X' i : M)) a))) ∧
  (Set.univ : Set D.kSubstructure).Definable L
    {Z : Fin (m + 1) → D.kSubstructure | Fin.init Z ∈ P ∧
      (Z (Fin.last m) : M) = D.ac (t.realize (Sum.elim (fun i => (Fin.init Z i : M)) a))}

variable {D : TKVFModel hT hexp M}

/-- A good piece is also good after a change of variables that fits the term. -/
theorem GoodPiece.pullback {m m' p p' : ℕ} {t : L.Term (Fin m ⊕ Fin p)} {a : Fin p → M}
    {t' : L.Term (Fin m' ⊕ Fin p')} {b : Fin p' → M} {P' : Set (Fin m' → D.kSubstructure)}
    (hP' : GoodPiece D t' b P') {S : Set (Fin m → D.kSubstructure)}
    (hS : (Set.univ : Set D.kSubstructure).Definable L S) (f : Fin m' → Fin m)
    (hfit : ∀ X ∈ S, t.realize (Sum.elim (fun i => (X i : M)) a) =
      t'.realize (Sum.elim (fun i => (X (f i) : M)) b)) :
    GoodPiece D t a (S ∩ {X | X ∘ f ∈ P'}) := by
  obtain ⟨hdef, hvv, hac⟩ := hP'
  refine ⟨hS.inter (hdef.preimage_comp f), fun X hX X' hX' => ?_, ?_⟩
  · rw [hfit X hX.1, hfit X' hX'.1]
    exact hvv _ hX.2 _ hX'.2
  · let g : Fin (m' + 1) → Fin (m + 1) := Fin.snoc (fun i => (f i).castSucc) (Fin.last m)
    convert (hS.preimage_comp (fun i : Fin m => i.castSucc)).inter
      (hac.preimage_comp g) using 1
    ext Z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    have hZg : Fin.init (Z ∘ g) = Fin.init Z ∘ f := by
      funext i; simp [g, Fin.init, Fin.snoc_castSucc]
    have hZl : (Z ∘ g) (Fin.last m') = Z (Fin.last m) := by simp [g]
    constructor
    · rintro ⟨⟨hS', hP⟩, hlast⟩
      refine ⟨hS', ⟨?_, ?_⟩⟩
      · show Fin.init (Z ∘ g) ∈ P'
        rw [hZg]; exact hP
      · rw [hZl, hlast, hZg]
        exact congrArg D.ac (hfit (Fin.init Z) hS')
    · rintro ⟨hS', hinit, hlast⟩
      refine ⟨⟨hS', ?_⟩, ?_⟩
      · rw [← hZg]; exact hinit
      · show (Z (Fin.last m) : M) = _
        rw [← hZl, hlast, hZg]
        exact (congrArg D.ac (hfit (Fin.init Z) hS')).symm

theorem GoodPiece.inter {m p : ℕ} {t : L.Term (Fin m ⊕ Fin p)} {a : Fin p → M}
    {P : Set (Fin m → D.kSubstructure)} (hP : GoodPiece D t a P)
    {S : Set (Fin m → D.kSubstructure)} (hS : (Set.univ : Set D.kSubstructure).Definable L S) :
    GoodPiece D t a (S ∩ P) := by
  exact hP.pullback hS id (fun X _ => rfl)

/-! ### Substituting a term for a variable -/

/-- Substitute the term `s(Y, c)` for the variable `i` of `t(X, a)`, the other variables becoming
`Y`; the parameters become `(c, a)`. -/
@[expose] def substVar {m p q : ℕ} (t : L.Term (Fin (m + 1) ⊕ Fin p)) (i : Fin (m + 1))
    (s : L.Term (Fin m ⊕ Fin q)) : L.Term (Fin m ⊕ Fin (q + p)) :=
  t.subst (Sum.elim
    (Fin.insertNth i (s.relabel (Sum.map id (Fin.castAdd p))) (fun j => Term.var (Sum.inl j)))
    (fun j => Term.var (Sum.inr (Fin.natAdd q j))))

omit [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M] [OrderTopology M] in
theorem realize_substVar {m p q : ℕ} (t : L.Term (Fin (m + 1) ⊕ Fin p)) (i : Fin (m + 1))
    (s : L.Term (Fin m ⊕ Fin q)) (Y : Fin m → M) (c : Fin q → M) (a : Fin p → M) :
    (substVar t i s).realize (Sum.elim Y (Fin.append c a)) =
      t.realize (Sum.elim (Fin.insertNth i (s.realize (Sum.elim Y c)) Y) a) := by
  rw [substVar, Term.realize_subst]
  congr 1
  funext v
  rcases v with k | j
  · simp only [Sum.elim_inl]
    refine Fin.succAboveCases i ?_ (fun l => ?_) k
    · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same, Term.realize_relabel]
      congr 1
      funext w
      rcases w with w | w <;> simp [Fin.append_left]
    · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      rfl
  · simp [Fin.append_right]

/-! ### Definable functions in a model of `T` are piecewise terms -/

theorem substructuresAreModels_T (hT : Hypogenous T E) : SubstructuresAreModels T :=
  fun _ _ _ S => by
    have : T.IsUniversal := hT.universal
    exact Theory.IsUniversal.models_of_embedding S.subtype

theorem sumElim_comp_finSumFinEquiv_symm {α : Type*} {m q : ℕ} (Y : Fin m → α) (c : Fin q → α) :
    Sum.elim Y c ∘ finSumFinEquiv.symm = Fin.append Y c := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp

/-- Corollary 2.15 for `T`, in one model and with parameters: a function with a definable graph is
given piecewise by finitely many terms with parameters from the model. -/
theorem exists_terms_of_definable (hT : Hypogenous T E) {A : Type u} [L.Structure A] [A ⊨ T]
    [Nonempty A] {m : ℕ} (h : (Fin m → A) → A)
    (hh : (Set.univ : Set A).Definable L {z : Fin (m + 1) → A | z (Fin.last m) = h (Fin.init z)}) :
    ∃ (q : ℕ) (c : Fin q → A) (ts : Finset (L.Term (Fin m ⊕ Fin q))),
      ∀ Y, ∃ t ∈ ts, h Y = t.realize (Sum.elim Y c) := by
  classical
  obtain ⟨A0, -, hA0⟩ := Set.definable_iff_finitely_definable.mp hh
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hA0
  let e := Fintype.equivFin (↑A0 : Set A)
  let q := Fintype.card (↑A0 : Set A)
  let c : Fin q → A := fun j => (e.symm j : A)
  let φ' : L.Formula (Fin (m + 1) ⊕ Fin q) := φ.relabel (Sum.elim (fun x => Sum.inr (e x)) Sum.inl)
  have hφ' : ∀ z : Fin (m + 1) → A, φ'.Realize (Sum.elim z c) ↔ z (Fin.last m) = h (Fin.init z) := by
    intro z
    have hz : z ∈ {z : Fin (m + 1) → A | z (Fin.last m) = h (Fin.init z)} ↔
        φ.Realize (Sum.elim (↑) z) := by rw [hφ]; rfl
    rw [Set.mem_ofPred_eq] at hz
    rw [hz, Formula.realize_relabel]
    apply iff_of_eq
    congr 1
    funext x
    rcases x with x | k
    · simp [c]
    · rfl
  -- the formula with inputs `(Y, c)` and output `y`
  let ψ : L.Formula (Option (Fin (m + q))) := φ'.relabel (Sum.elim
    (fun k : Fin (m + 1) => Fin.lastCases none (fun i => some (Fin.castAdd q i)) k)
    (fun j => some (Fin.natAdd m j)))
  have hψ : ∀ (Y : Fin m → A) (y : A), ψ.Realize (fun o => o.elim y (Fin.append Y c)) ↔
      y = h Y := by
    intro Y y
    rw [Formula.realize_relabel]
    have : ((fun o : Option (Fin (m + q)) => o.elim y (Fin.append Y c)) ∘ Sum.elim
        (fun k : Fin (m + 1) => Fin.lastCases none (fun i => some (Fin.castAdd q i)) k)
        (fun j => some (Fin.natAdd m j))) = Sum.elim (Fin.snoc Y y) c := by
      funext x
      rcases x with k | j
      · refine Fin.lastCases ?_ (fun i => ?_) k
        · simp
        · simp
      · simp
    rw [this, hφ']
    simp
  let c₀ : L.Term Empty := hT.terms.zero
  obtain ⟨ts, hts⟩ := exists_terms_cover (substructuresAreModels_T hT) hT.qe c₀
    (totalize ψ c₀) (fun _ z => totalize_total ψ c₀ z)
  refine ⟨q, c, ts.image (fun t => t.relabel finSumFinEquiv.symm), fun Y => ?_⟩
  obtain ⟨t, ht, htψ⟩ := hts (Theory.ModelType.of T A) (Fin.append Y c)
  refine ⟨t.relabel finSumFinEquiv.symm, Finset.mem_image_of_mem _ ht, ?_⟩
  rw [Term.realize_relabel, sumElim_comp_finSumFinEquiv_symm]
  rcases (realize_totalize ψ c₀ _ _).mp htψ with ⟨htψ', -⟩ | ⟨hno, -⟩
  · exact ((hψ Y _).mp htψ').symm
  · exact absurd ⟨h Y, (hψ Y _).mpr rfl, fun y' hy' => (hψ Y y').mp hy'⟩ hno

/-! ### Helpers -/

namespace TKVFModel

variable (D : TKVFModel hT hexp M)

theorem abs_vv_mem_K' (y : M) : |D.vv y| ∈ D.K := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [D.vv_zero, abs_zero]; exact D.K.zero_mem
  · exact D.abs_vv_mem_K hy

theorem ac_mem_K' (y : M) : D.ac y ∈ D.K := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [D.ac_zero]; exact D.K.zero_mem
  · exact D.ac_mem y hy

/-- On a fixed absolute value `γ`, `ac y` is infinitesimally close to `γ · y / π(γ)`. -/
theorem ac_close {y γ : M} (hγ : γ ∈ D.K) (hγ0 : 0 < γ) (hy : |D.vv y| = γ) :
    |D.vv (D.ac y - γ * y * (D.π γ)⁻¹)| < 1 := by
  have hπ0 := D.π_ne_zero hγ hγ0.ne'
  set u := y * (D.π γ)⁻¹ with hu
  have hu1 : |D.vv u| = 1 := by
    rw [hu, D.vv_mul, D.vv_inv hπ0, D.vv_π γ hγ hγ0.ne', abs_mul, abs_inv, hy,
      abs_of_pos hγ0, mul_inv_cancel₀ hγ0.ne']
  have hyu : y = u * D.π γ := by rw [hu]; field_simp
  have hacy : D.ac y = D.ac u * γ := by rw [hyu, D.ac_mul, D.ac_π γ hγ hγ0.ne']
  have e : D.ac y - γ * y * (D.π γ)⁻¹ = γ * (D.ac u - u) := by
    rw [hacy, hu]; ring
  rw [e]
  exact TKVFModel.abs_vv_lin_lt hγ (D.ac_res u hu1)

/-- `{x | τ ≠ 0 ∧ τ' ≠ 0 ∧ |vv τ| = |vv τ'|}`. -/
theorem cdef_abs_vv_eq' {α : Type*} {p : ℕ} (τ τ' : L.Term (α ⊕ Fin p)) (a : Fin p → M) :
    D.CDef {x : α → M | τ.realize (Sum.elim x a) ≠ 0 ∧ τ'.realize (Sum.elim x a) ≠ 0 ∧
      |D.vv (τ.realize (Sum.elim x a))| = |D.vv (τ'.realize (Sum.elim x a))|} := by
  let ρ := tMul hT τ (tInv hT τ')
  refine ((((D.cdef_eq_zero τ a).compl.inter (D.cdef_eq_zero τ' a).compl).inter
    (D.cdef_mem_O ρ a)).inter (D.cdef_mem_O (tInv hT ρ) a)).congr ?_
  ext x
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, ρ,
    realize_tInv D.interprets_terms, realize_tMul D.interprets_terms]
  set y := τ.realize (Sum.elim x a)
  set y' := τ'.realize (Sum.elim x a)
  constructor
  · rintro ⟨⟨⟨hy0, hy'⟩, h1⟩, h2⟩
    refine ⟨hy0, hy', ?_⟩
    have hp : 0 < |D.vv y| := abs_pos.mpr (D.vv_ne_zero _ hy0)
    have hp' : 0 < |D.vv y'| := abs_pos.mpr (D.vv_ne_zero _ hy')
    have key : |D.vv (y * y'⁻¹)| = |D.vv y| / |D.vv y'| := by
      rw [D.vv_mul, D.vv_inv hy', abs_mul, abs_inv, div_eq_mul_inv]
    rw [key, div_le_one hp'] at h1
    rw [D.vv_inv (mul_ne_zero hy0 (inv_ne_zero hy')), abs_inv, key, inv_div,
      div_le_one hp] at h2
    exact le_antisymm h1 h2
  · rintro ⟨hy0, hy', he⟩
    have hp' : 0 < |D.vv y'| := abs_pos.mpr (D.vv_ne_zero _ hy')
    have key : |D.vv (y * y'⁻¹)| = 1 := by
      rw [D.vv_mul, D.vv_inv hy', abs_mul, abs_inv, he, mul_inv_cancel₀ hp'.ne']
    refine ⟨⟨⟨hy0, hy'⟩, key.le⟩, ?_⟩
    rw [D.vv_inv (mul_ne_zero hy0 (inv_ne_zero hy')), abs_inv, key, inv_one]

variable {D}

/-- Restricting a set of residues and values by a condition that is read off any lift, through a
`CDef` set of lifts, keeps it definable in `(VF, 𝒪)`. -/
theorem SDef.restrict {α : Type*} {σ : α → Bool} {S : Set (α → D.kSubstructure)}
    (hS : D.SDef σ S) {C : Set (α → M)} (hC : D.CDef C) (P : Set (α → D.kSubstructure))
    (hP : ∀ X ∈ S, ∀ z : α → M, (∀ i, D.Near (σ i) (z i) (X i)) → (z ∈ C ↔ X ∈ P)) :
    D.SDef σ (S ∩ P) := by
  refine (CDef.inter hS hC).congr ?_
  ext z
  constructor
  · rintro ⟨⟨X, hX, hnear⟩, hzC⟩
    exact ⟨X, ⟨hX, (hP X hX z hnear).mp hzC⟩, hnear⟩
  · rintro ⟨X, ⟨hX, hXP⟩, hnear⟩
    exact ⟨⟨X, hX, hnear⟩, (hP X hX z hnear).mpr hXP⟩

end TKVFModel

theorem definable_congr {α : Type*} {s s' : Set (α → D.kSubstructure)}
    (h : (Set.univ : Set D.kSubstructure).Definable L s) (e : s = s') :
    (Set.univ : Set D.kSubstructure).Definable L s' := e ▸ h

theorem definable_K_formula {n q : ℕ} (θ : L.Formula (Fin n ⊕ Fin q))
    (c : Fin q → D.kSubstructure) :
    (Set.univ : Set D.kSubstructure).Definable L {X | θ.Realize (Sum.elim X c)} :=
  definable_formula_params c θ

theorem insertNth_coe_eq {m : ℕ} (X : Fin (m + 1) → D.kSubstructure) (i : Fin (m + 1)) {v : M}
    (hX : (X i : M) = v) :
    Fin.insertNth i v (fun j => (X (i.succAbove j) : M)) = fun k => (X k : M) := by
  funext k
  refine Fin.succAboveCases i ?_ (fun j => ?_) k
  · rw [Fin.insertNth_apply_same, hX]
  · rw [Fin.insertNth_apply_succAbove]

theorem realize_K_coe {β : Type*} (s : L.Term β) (w : β → D.kSubstructure) :
    ((s.realize w : D.kSubstructure) : M) = s.realize (fun b => (w b : M)) :=
  (HomClass.realize_term D.kSubstructure.subtype).symm

namespace TKVFModel

variable (D : TKVFModel hT hexp M)

/-- `{x | τ(x, a) ≠ 0 ∧ |vv τ(x, a)| = |vv c|}` for a constant `c ≠ 0`. -/
theorem cdef_abs_vv_eq_const {α : Type*} {p : ℕ} (τ : L.Term (α ⊕ Fin p)) (a : Fin p → M) {c : M}
    (hc : c ≠ 0) : D.CDef {x : α → M | τ.realize (Sum.elim x a) ≠ 0 ∧
      |D.vv (τ.realize (Sum.elim x a))| = |D.vv c|} := by
  have hre : ∀ x : α → M, (τ.relabel (Sum.map id Fin.castSucc)).realize
      (Sum.elim x (Fin.snoc a c)) = τ.realize (Sum.elim x a) := by
    intro x
    rw [Term.realize_relabel]
    congr 1
    funext v
    rcases v with v | j <;> simp
  refine (D.cdef_abs_vv_eq (τ.relabel (Sum.map id Fin.castSucc))
    (Term.var (Sum.inr (Fin.last p))) (Fin.snoc a c) (fun x => by simpa using hc)).congr ?_
  ext x
  simp only [Set.mem_ofPred_eq, hre, Term.realize_var, Sum.elim_inr, Fin.snoc_last]

theorem cdef_pos {α : Type*} {p : ℕ} (τ : L.Term (α ⊕ Fin p)) (a : Fin p → M) :
    D.CDef {x : α → M | 0 < τ.realize (Sum.elim x a)} := by
  have hF := D.interprets_terms
  refine (D.cdef_of_formula (∼(Relations.formula₂ hT.terms.le τ (tZero hT))) a).congr ?_
  ext x
  simp only [Set.mem_ofPred_eq, Formula.realize_not, Formula.realize_rel₂]
  rw [hF.le]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, realize_tZero hF, not_le]

theorem vv_eq_zero_iff (y : M) : D.vv y = 0 ↔ y = 0 :=
  ⟨fun h => by_contra fun hy => D.vv_ne_zero y hy h, fun h => h ▸ D.vv_zero⟩

theorem pos_iff_vv_pos {y : M} (hy : y ≠ 0) : 0 < y ↔ 0 < D.vv y := by
  constructor
  · exact D.vv_pos
  · intro h
    by_contra hle
    rw [not_lt] at hle
    exact absurd (D.vv_neg_of_neg (lt_of_le_of_ne hle hy)) (not_lt.mpr h.le)

/-- A unit of `K` is under exactly the elements of absolute value `1`. -/
theorem unit_iff_of_close {z X : M} (hX : X ∈ D.K) (h : |D.vv (z - X)| < 1) :
    (z ≠ 0 ∧ |D.vv z| = |D.vv 1|) ↔ X ≠ 0 := by
  rw [D.vv_one, abs_one]
  constructor
  · rintro ⟨-, hz1⟩ rfl
    rw [sub_zero] at h
    exact absurd hz1 h.ne
  · intro hX0
    have hX1 := D.abs_vv_of_mem hX hX0
    have h' : |D.vv (z - X)| < |D.vv X| := by rw [hX1]; exact h
    have := D.vv_add_eq_of_lt h'
    rw [sub_add_cancel] at this
    refine ⟨fun hz => ?_, by rw [this, hX1]⟩
    rw [hz, D.vv_zero] at this
    exact D.vv_ne_zero X hX0 this.symm

end TKVFModel

/-- The key lemma of the inductive step of Proposition 2.9: for an `L_T`-term `t(X, a)` with
parameters from `VF`, finitely many `L_T(K)`-definable sets cover `K^m`, on each of which
`vv(t(X, a))` is constant and `ac(t(X, a))` is an `L_T(K)`-definable function. Assumes the cited
`TheoremA`, `Prop58b`, `Lemma328` and `CellCover`. -/
theorem lemmaV (hA : TheoremA hT hexp) (h58 : Prop58b hT hexp) (h328 : Lemma328 hT hexp)
    (hcell : CellCover T hT.terms) (D : TKVFModel hT hexp M) :
    ∀ {m p : ℕ} (t : L.Term (Fin m ⊕ Fin p)) (a : Fin p → M),
      ∃ F : Set (Set (Fin m → D.kSubstructure)), F.Finite ∧ (∀ P ∈ F, GoodPiece D t a P) ∧
        ∀ X, ∃ P ∈ F, X ∈ P := by
  classical
  intro m
  induction m with
  | zero =>
    intro p t a
    refine ⟨{Set.univ}, Set.finite_singleton _, ?_, fun X => ⟨Set.univ, rfl, trivial⟩⟩
    rintro P rfl
    refine ⟨Set.definable_univ, fun X _ X' _ => by rw [Subsingleton.elim X X'], ?_⟩
    let k : D.kSubstructure := ⟨D.ac (t.realize (Sum.elim (fun i =>
      ((default : Fin 0 → D.kSubstructure) i : M)) a)), D.ac_mem_K' _⟩
    convert definable_K_formula (D := D) (n := 1) (q := 1)
      ((Term.var (Sum.inl 0)).equal (Term.var (Sum.inr 0))) ![k] using 1
    ext Z
    simp only [Set.mem_univ, true_and, Set.mem_ofPred_eq, Formula.realize_equal, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
    rw [Subsingleton.elim (Fin.init Z) default]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  | succ m ih =>
    intro p t a
    have : D.kSubstructure ⊨ T := D.models_T_K
    have hFK := D.interprets_terms_K
    obtain ⟨V, hVdef, hVbox, hcontr⟩ := h328 M D t a
    let tX : (Fin (m + 1) → D.kSubstructure) → M := fun X =>
      t.realize (Sum.elim (fun i => (X i : M)) a)
    -- (1) points with a zero coordinate
    let tz : Fin (m + 1) → L.Term (Fin m ⊕ Fin (1 + p)) := fun i =>
      substVar t i (Term.var (Sum.inr 0))
    let az : Fin (1 + p) → M := Fin.append ![(0 : M)] a
    choose Fz hFz using fun i => ih (tz i) az
    let Sz : Fin (m + 1) → Set (Fin (m + 1) → D.kSubstructure) := fun i => {X | X i = 0}
    have hSz : ∀ i, (Set.univ : Set D.kSubstructure).Definable L (Sz i) := fun i =>
      definable_congr (definable_K_formula (D := D) ((Term.var (Sum.inl i)).equal
        (Term.var (Sum.inr 0))) ![(0 : D.kSubstructure)]) (by ext X; simp [Sz])
    have hfitz : ∀ i, ∀ X ∈ Sz i, tX X =
        (tz i).realize (Sum.elim (fun j => (X (i.succAbove j) : M)) az) := by
      intro i X hX
      rw [realize_substVar]
      simp only [Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero]
      rw [insertNth_coe_eq X i (by rw [show X i = 0 from hX]; rfl)]
    let F1 := ⋃ i, (fun P' => Sz i ∩ {X | X ∘ i.succAbove ∈ P'}) '' Fz i
    -- (2) the exceptional set of Lemma 3.28
    have hVK : (Set.univ : Set D.kSubstructure).Definable L V := hA M D V hVdef
    obtain ⟨r, idx, h, hhdef, hcover⟩ := hcell D.kSubstructure hFK V hVK hVbox
    choose q c ts hts using fun j => exists_terms_of_definable hT (A := D.kSubstructure) (h j)
      (hhdef j)
    let av : ∀ j, Fin (q j + p) → M := fun j => Fin.append (fun k => (c j k : M)) a
    choose Fv hFv using fun (js : Σ j, L.Term (Fin m ⊕ Fin (q j))) =>
      ih (substVar t (idx js.1) js.2) (av js.1)
    let Sv : ∀ j, L.Term (Fin m ⊕ Fin (q j)) → Set (Fin (m + 1) → D.kSubstructure) :=
      fun j s => {X | X (idx j) = s.realize (Sum.elim (X ∘ (idx j).succAbove) (c j))}
    have hSv : ∀ j s, (Set.univ : Set D.kSubstructure).Definable L (Sv j s) := by
      intro j s
      refine definable_congr (definable_K_formula (D := D) ((Term.var (Sum.inl (idx j))).equal
        (s.relabel (Sum.map (idx j).succAbove id))) (c j)) ?_
      ext X
      simp only [Set.mem_ofPred_eq, Formula.realize_equal, Term.realize_var, Sum.elim_inl,
        Term.realize_relabel, Sv]
      apply iff_of_eq
      congr 2
      funext v
      rcases v with v | v <;> rfl
    have hfitv : ∀ j s, ∀ X ∈ Sv j s, tX X = (substVar t (idx j) s).realize
        (Sum.elim (fun k => (X ((idx j).succAbove k) : M)) (av j)) := by
      intro j s X hX
      rw [realize_substVar]
      rw [insertNth_coe_eq X (idx j) (by
        rw [show X (idx j) = _ from hX, realize_K_coe]
        congr 1
        funext v
        rcases v with v | v <;> rfl)]
    let F2 := ⋃ j, ⋃ s ∈ ts j,
      (fun P' => Sv j s ∩ {X | X ∘ (idx j).succAbove ∈ P'}) '' Fv ⟨j, s⟩
    -- (3) off `V`, with nonzero coordinates
    let G : Set (Fin (m + 1) → D.kSubstructure) := {X | (∀ i, (X i : M) ≠ 0) ∧ X ∉ V}
    have hunits : D.KDef {X : Fin (m + 1) → D.kSubstructure | ∀ i, (X i : M) ≠ 0} := by
      have hC : D.CDef {x : Fin (m + 1) → M | ∀ i, x i ≠ 0 ∧ |D.vv (x i)| = |D.vv 1|} := by
        have : {x : Fin (m + 1) → M | ∀ i, x i ≠ 0 ∧ |D.vv (x i)| = |D.vv 1|} =
            ⋂ i, {x | x i ≠ 0 ∧ |D.vv (x i)| = |D.vv 1|} := by ext x; simp
        rw [this]
        refine TKVFModel.CDef.iInter fun i => ?_
        refine (D.cdef_abs_vv_eq_const (p := 0) (Term.var (Sum.inl i)) finZeroElim
          one_ne_zero).congr ?_
        ext x; simp
      have := (TKVFModel.sdef_univ (D := D) (fun _ : Fin (m + 1) => false)).restrict hC
        {X | ∀ i, (X i : M) ≠ 0} (fun X _ z hz => by
          simp only [Set.mem_ofPred_eq]
          exact forall_congr' fun i => D.unit_iff_of_close (X i).2 (hz i))
      exact this.congr (Set.univ_inter _)
    have hGK : D.KDef G := (hunits.inter hVdef.compl).congr (by ext X; rfl)
    have hcG : ∀ X ∈ G, ∀ x : Fin (m + 1) → M, (∀ i, |D.vv (x i - X i)| < 1) →
        D.vv (t.realize (Sum.elim x a)) = D.vv (tX X) ∧
          D.ac (t.realize (Sum.elim x a)) = D.ac (tX X) := fun X hX x hx =>
      hcontr X hX.2 hX.1 x (fun i => (X i : M)) hx (fun i => by
        rw [sub_self, D.vv_zero, abs_zero]; exact zero_lt_one)
    -- (3a) where `t` vanishes
    let G0 := G ∩ {X | tX X = 0}
    have hG0K : D.KDef G0 := hGK.restrict (D.cdef_eq_zero t a) _ (fun X hX z hz => by
      simp only [Set.mem_ofPred_eq]
      rw [← D.vv_eq_zero_iff, (hcG X hX z hz).1, D.vv_eq_zero_iff])
    have hG0def := hA M D G0 hG0K
    have hG0good : GoodPiece D t a G0 := by
      refine ⟨hG0def, fun X hX X' hX' => by
        show D.vv (tX X) = D.vv (tX X'); rw [hX.2, hX'.2], ?_⟩
      refine definable_congr ((hG0def.preimage_comp (fun i : Fin (m + 1) => i.castSucc)).inter
        (definable_K_formula (D := D) ((Term.var (Sum.inl (Fin.last (m + 1)))).equal
          (Term.var (Sum.inr 0))) ![(0 : D.kSubstructure)])) ?_
      ext Z
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Formula.realize_equal,
        Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
      constructor
      · rintro ⟨hZ, hZl⟩
        refine ⟨hZ, ?_⟩
        show (Z (Fin.last (m + 1)) : M) = D.ac (tX (Fin.init Z))
        rw [hZl, show tX (Fin.init Z) = 0 from hZ.2, D.ac_zero]
        rfl
      · rintro ⟨hZ, hZl⟩
        refine ⟨hZ, Subtype.ext ?_⟩
        change (Z (Fin.last (m + 1)) : M) = D.ac (tX (Fin.init Z)) at hZl
        rw [hZl, show tX (Fin.init Z) = 0 from hZ.2, D.ac_zero]
        rfl
    -- (3b) where `t` does not vanish: the finiteness claim
    let G1 := G ∩ {X | tX X ≠ 0}
    have hG1K : D.KDef G1 := hGK.restrict (D.cdef_eq_zero t a).compl _ (fun X hX z hz => by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      rw [← D.vv_eq_zero_iff, (hcG X hX z hz).1, D.vv_eq_zero_iff])
    let g : (Fin (m + 1) → D.kSubstructure) → D.kSubstructure := fun X =>
      ⟨|D.vv (tX X)|, D.abs_vv_mem_K' _⟩
    have hgpos : ∀ X ∈ G1, 0 < g X := fun X hX => D.abs_vv_pos hX.2
    have hgraph : D.SDef (σg (m + 1))
        {Z | Z ∘ Sum.inl ∈ G1 ∧ Z (Sum.inr 0) = g (Z ∘ Sum.inl)} := by
      have hS : D.SDef (σg (m + 1)) {Z | Z ∘ Sum.inl ∈ G1} :=
        TKVFModel.SDef.preimage (σ := fun _ => false) (σ' := σg (m + 1)) Sum.inl
          (fun _ => rfl) hG1K
      have hC := D.cdef_abs_vv_eq'
        (Term.var (Sum.inl (Sum.inr 0)) : L.Term ((Fin (m + 1) ⊕ Fin 1) ⊕ Fin p))
        (t.relabel (Sum.map Sum.inl id) : L.Term ((Fin (m + 1) ⊕ Fin 1) ⊕ Fin p)) a
      refine (hS.restrict hC {Z | Z (Sum.inr 0) = g (Z ∘ Sum.inl)} (fun Z hZ z hz => ?_)).congr
        (by ext Z; rfl)
      have hzl : ∀ i, |D.vv (z (Sum.inl i) - Z (Sum.inl i))| < 1 := fun i => hz (Sum.inl i)
      obtain ⟨hzr0, hzr⟩ : z (Sum.inr 0) ≠ 0 ∧ |D.vv (z (Sum.inr 0))| = Z (Sum.inr 0) :=
        hz (Sum.inr 0)
      have hre : (t.relabel (Sum.map Sum.inl id)).realize (Sum.elim z a) =
          t.realize (Sum.elim (z ∘ Sum.inl) a) := by
        rw [Term.realize_relabel]
        congr 1
        funext v
        rcases v with v | v <;> rfl
      have hc := hcG _ hZ.1 (z ∘ Sum.inl) hzl
      simp only [Set.mem_ofPred_eq, Term.realize_var, Sum.elim_inl, hre, hc.1]
      have hne : t.realize (Sum.elim (z ∘ Sum.inl) a) ≠ 0 := fun h0 =>
        hZ.2 ((D.vv_eq_zero_iff _).mp (hc.1 ▸ (D.vv_eq_zero_iff _).mpr h0))
      rw [Subtype.ext_iff]
      show _ ↔ (Z (Sum.inr 0) : M) = |D.vv (tX (Z ∘ Sum.inl))|
      rw [← hzr]
      exact ⟨fun h => h.2.2, fun h => ⟨hzr0, hne, h⟩⟩
    have hfin := finiteness_claim hA h58 G1 g hgpos hgraph
    let Pc : D.kSubstructure → Bool → Set (Fin (m + 1) → D.kSubstructure) := fun γ ε =>
      G1 ∩ {X | g X = γ ∧ (0 < tX X ↔ ε = true)}
    have hPcK : ∀ γ ∈ g '' G1, ∀ ε, D.KDef (Pc γ ε) := by
      rintro γ ⟨X₀, hX₀, rfl⟩ ε
      have hγ0 : (0 : M) < g X₀ := hgpos X₀ hX₀
      have hπ0 : D.π (g X₀ : M) ≠ 0 := D.π_ne_zero (g X₀).2 hγ0.ne'
      have hC1 := D.cdef_abs_vv_eq_const t a hπ0
      have hC : D.CDef ({x : Fin (m + 1) → M | t.realize (Sum.elim x a) ≠ 0 ∧
          |D.vv (t.realize (Sum.elim x a))| = |D.vv (D.π (g X₀ : M))|} ∩
          (if ε then {x | 0 < t.realize (Sum.elim x a)}
            else {x | 0 < t.realize (Sum.elim x a)}ᶜ)) := by
        refine hC1.inter ?_
        cases ε
        · exact (D.cdef_pos t a).compl
        · exact D.cdef_pos t a
      refine hG1K.restrict hC _ (fun X hX z hz => ?_)
      have hc := hcG X hX.1 z hz
      have hne : t.realize (Sum.elim z a) ≠ 0 := fun h0 =>
        hX.2 ((D.vv_eq_zero_iff _).mp (hc.1 ▸ (D.vv_eq_zero_iff _).mpr h0))
      rw [D.abs_vv_π (g X₀).2 hγ0]
      have hsign : (0 < t.realize (Sum.elim z a)) ↔ 0 < tX X := by
        rw [D.pos_iff_vv_pos hne, hc.1, ← D.pos_iff_vv_pos hX.2]
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hc.1]
      rw [Subtype.ext_iff]
      cases ε <;> simp only [Bool.false_eq_true, ite_false, ite_true, Set.mem_compl_iff,
        Set.mem_ofPred_eq, hsign, iff_false, iff_true] <;>
        exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hne, h.1⟩, h.2⟩⟩
    have hPcgood : ∀ γ ∈ g '' G1, ∀ ε, GoodPiece D t a (Pc γ ε) := by
      intro γ hγ ε
      have hdef := hA M D _ (hPcK γ hγ ε)
      refine ⟨hdef, fun X hX X' hX' => ?_, ?_⟩
      · show D.vv (tX X) = D.vv (tX X')
        have h1 : |D.vv (tX X)| = |D.vv (tX X')| := by
          have := hX.2.1.trans hX'.2.1.symm
          exact congrArg Subtype.val this
        have h2 : (0 < D.vv (tX X)) ↔ 0 < D.vv (tX X') := by
          rw [← D.pos_iff_vv_pos hX.1.2, ← D.pos_iff_vv_pos hX'.1.2, hX.2.2, hX'.2.2]
        rcases abs_eq_abs.mp h1 with h | h
        · exact h
        · have hne : D.vv (tX X) ≠ 0 := D.vv_ne_zero _ hX.1.2
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have := h2.not.mp (not_lt.mpr hlt.le)
            rw [h] at hlt; linarith [not_lt.mp this]
          · have := h2.mp hlt
            rw [h] at hlt; linarith
      · -- the graph of `ac t`
        obtain ⟨X₀, hX₀, rfl⟩ := hγ
        have hγ0 : (0 : M) < g X₀ := hgpos X₀ hX₀
        let γ' : M := g X₀
        let a' : Fin (p + 1 + 1) → M := Fin.snoc (Fin.snoc a γ') (D.π γ')⁻¹
        let τ : L.Term (Fin (m + 1 + 1) ⊕ Fin (p + 1 + 1)) :=
          TKVFModel.tSub hT (Term.var (Sum.inl (Fin.last (m + 1))))
            (TKVFModel.tMul hT (TKVFModel.tMul hT (Term.var (Sum.inr (Fin.last p).castSucc))
              (t.relabel (Sum.map Fin.castSucc (fun j => j.castSucc.castSucc))))
              (Term.var (Sum.inr (Fin.last (p + 1)))))
        have hτ : ∀ z : Fin (m + 1 + 1) → M, τ.realize (Sum.elim z a') =
            z (Fin.last (m + 1)) - γ' * t.realize (Sum.elim (Fin.init z) a) * (D.π γ')⁻¹ := by
          intro z
          simp only [τ, TKVFModel.realize_tSub D.interprets_terms, TKVFModel.realize_tMul D.interprets_terms]
          simp only [Term.realize_var, Sum.elim_inl, Sum.elim_inr, Term.realize_relabel]
          have e1 : a' (Fin.last p).castSucc = γ' := by simp [a']
          have e2 : a' (Fin.last (p + 1)) = (D.π γ')⁻¹ := by simp [a']
          have e3 : (Sum.elim z a' ∘ Sum.map Fin.castSucc (fun j => j.castSucc.castSucc)) =
              Sum.elim (Fin.init z) a := by
            funext v; rcases v with v | v <;> simp [a', Fin.init]
          rw [e1, e2, e3]
        have hS : D.KDef {Z : Fin (m + 1 + 1) → D.kSubstructure | Fin.init Z ∈ Pc (g X₀) ε} :=
          TKVFModel.SDef.preimage (σ := fun _ => false) (σ' := fun _ => false)
            (fun i : Fin (m + 1) => i.castSucc) (fun _ => rfl) (hPcK _ ⟨X₀, hX₀, rfl⟩ ε)
        have hS' := hS.restrict ((D.cdef_mem_m τ a').congr (by ext z; rfl))
          {Z | (Z (Fin.last (m + 1)) : M) = D.ac (tX (Fin.init Z))} (fun Z hZ z hz => by
            simp only [Set.mem_ofPred_eq, hτ]
            have hzi : ∀ i, |D.vv (Fin.init z i - Fin.init Z i)| < 1 := fun i => hz i.castSucc
            have hc := hcG _ hZ.1.1 (Fin.init z) hzi
            have hγ : |D.vv (t.realize (Sum.elim (Fin.init z) a))| = γ' := by
              rw [hc.1]; exact congrArg Subtype.val hZ.2.1
            have hac := D.ac_close (g X₀).2 hγ0 hγ
            rw [hc.2] at hac
            have hlast : |D.vv (z (Fin.last (m + 1)) - Z (Fin.last (m + 1)))| < 1 :=
              hz (Fin.last (m + 1))
            have e : z (Fin.last (m + 1)) - γ' * t.realize (Sum.elim (Fin.init z) a) *
                (D.π γ')⁻¹ = ((Z (Fin.last (m + 1)) : M) - D.ac (tX (Fin.init Z))) +
                ((z (Fin.last (m + 1)) - Z (Fin.last (m + 1))) +
                  (D.ac (tX (Fin.init Z)) - γ' * t.realize (Sum.elim (Fin.init z) a) *
                    (D.π γ')⁻¹)) := by ring
            rw [e, TKVFModel.close_zero_iff (D.K.sub_mem (Z _).2 (D.ac_mem_K' _))
              (TKVFModel.abs_vv_add_lt hlast hac), sub_eq_zero])
        refine definable_congr (hA M D _ hS') ?_
        ext Z
        rfl
    -- the family
    let F3 := ⋃ γ ∈ g '' G1, ⋃ ε : Bool, ({Pc γ ε} : Set (Set (Fin (m + 1) → D.kSubstructure)))
    refine ⟨F1 ∪ F2 ∪ {G0} ∪ F3, ?_, ?_, ?_⟩
    · refine (((Set.finite_iUnion fun i => (hFz i).1.image _).union ?_).union
        (Set.finite_singleton _)).union ?_
      · exact Set.finite_iUnion fun j => (ts j).finite_toSet.biUnion fun s _ =>
          (hFv ⟨j, s⟩).1.image _
      · exact hfin.biUnion fun γ _ => Set.finite_iUnion fun ε => Set.finite_singleton _
    · rintro P (((hP | hP) | hP) | hP)
      · obtain ⟨i, P', hP', rfl⟩ : ∃ i, ∃ P' ∈ Fz i, Sz i ∩ {X | X ∘ i.succAbove ∈ P'} = P := by
          simpa [F1] using hP
        exact ((hFz i).2.1 P' hP').pullback (hSz i) i.succAbove (hfitz i)
      · obtain ⟨j, s, hs, P', hP', rfl⟩ : ∃ j, ∃ s ∈ ts j, ∃ P' ∈ Fv ⟨j, s⟩,
            Sv j s ∩ {X | X ∘ (idx j).succAbove ∈ P'} = P := by
          simpa [F2] using hP
        exact ((hFv ⟨j, s⟩).2.1 P' hP').pullback (hSv j s) (idx j).succAbove (hfitv j s)
      · rw [Set.mem_singleton_iff.mp hP]; exact hG0good
      · obtain ⟨X₀, hX₀, hPe⟩ : ∃ X₀ ∈ G1, P = Pc (g X₀) false ∨ P = Pc (g X₀) true := by
          simpa [F3] using hP
        rcases hPe with rfl | rfl
        · exact hPcgood _ ⟨X₀, hX₀, rfl⟩ _
        · exact hPcgood _ ⟨X₀, hX₀, rfl⟩ _
    · intro X
      by_cases hz : ∃ i, X i = 0
      · obtain ⟨i, hi⟩ := hz
        obtain ⟨P', hP', hXP'⟩ := (hFz i).2.2 (X ∘ i.succAbove)
        refine ⟨Sz i ∩ {X | X ∘ i.succAbove ∈ P'}, ?_, hi, hXP'⟩
        exact Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨i, P', hP', rfl⟩)))
      push Not at hz
      have hz' : ∀ i, (X i : M) ≠ 0 := fun i h => hz i (Subtype.ext h)
      by_cases hV : X ∈ V
      · obtain ⟨j, hj⟩ := hcover X hV
        obtain ⟨s, hs, hhs⟩ := hts j (fun k => X ((idx j).succAbove k))
        have hXS : X ∈ Sv j s := hj.trans hhs
        obtain ⟨P', hP', hXP'⟩ := (hFv ⟨j, s⟩).2.2 (X ∘ (idx j).succAbove)
        refine ⟨Sv j s ∩ {X | X ∘ (idx j).succAbove ∈ P'}, ?_, hXS, hXP'⟩
        refine Or.inl (Or.inl (Or.inr ?_))
        simp only [F2, Set.mem_iUnion, Set.mem_image]
        exact ⟨j, s, hs, P', hP', rfl⟩
      · have hXG : X ∈ G := ⟨hz', hV⟩
        by_cases ht : tX X = 0
        · exact ⟨G0, Or.inl (Or.inr rfl), hXG, ht⟩
        · refine ⟨Pc (g X) (decide (0 < tX X)), Or.inr ?_, ⟨hXG, ht⟩, rfl, by simp⟩
          simp only [F3, Set.mem_iUnion, Set.mem_singleton_iff]
          exact ⟨g X, ⟨X, ⟨hXG, ht⟩, rfl⟩, decide (0 < tX X), rfl⟩

end PseudoExp.Section2
