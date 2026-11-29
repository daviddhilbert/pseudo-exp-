module

public import PseudoExpSection2.KModel
public import PseudoExpSection2.Star
public import PseudoExpSection2.ConvexTranslation
public import PseudoExpSection2.KTraces
import all Section2.ConvexLanguage

/-!
# Residue and value coordinates, and definability in `T_convex`

The proof of Proposition 2.9 uses results about the `T_convex`-reduct `(VF, 𝒪)`: Theorem A and
Proposition 5.8 of van den Dries 1997, and Lemma 3.28 of Yin I. They speak of sets of residues and
values definable in `(VF, 𝒪)`. In a model of `TKVF`, residues are identified with points of `K`
(the residue map restricted to `K` is an isomorphism, Remark 2.3) and values with positive points
of `K` (through `|vv|`).

* `st x`: the standard part of `x ∈ 𝒪`, the point of `K` infinitesimally close to `x`.
* `CDef S`: `S ⊆ VF^α` is definable in the `T_convex`-reduct with parameters from `VF`.
* `liftS σ S`: for a set `S` of `K`-tuples, with coordinates labelled by `σ` as residue (`false`)
  or value (`true`) coordinates, the set of `VF`-tuples `z` such that each residue coordinate of
  `z` is infinitesimally close to, and each value coordinate has absolute value `|vv|` equal to,
  the corresponding coordinate of a point of `S`.
* `SDef σ S`: `liftS σ S` is `CDef`. This is "`S` is definable in `(VF, 𝒪)`" for sets of residues
  and values.

`SDef` is closed under the Boolean operations, coordinate maps, projections, and contains the
basic relations of the ordered field `K` on residue coordinates (`SDef.inter`, `SDef.compl`,
`SDef.preimage`, `SDef.proj`, `sdef_res_le`, `sdef_res_affine`, …).
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}

namespace TKVFModel

variable {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M] (D : TKVFModel hT hexp M)

/-! ### Standard part -/

/-- The standard part of `x ∈ 𝒪`: the point of `K` infinitesimally close to `x`. It is `0` off
`𝒪`. -/
noncomputable def st (x : M) : M :=
  if h : |D.vv x| ≤ 1 then Classical.choose (D.exists_mem_K_abs_vv_sub_lt h) else 0

theorem st_spec {x : M} (hx : |D.vv x| ≤ 1) : D.st x ∈ D.K ∧ |D.vv (x - D.st x)| < 1 := by
  rw [st, dite_eq_left hx]
  exact Classical.choose_spec (D.exists_mem_K_abs_vv_sub_lt hx)

theorem st_mem_K (x : M) : D.st x ∈ D.K := by
  by_cases hx : |D.vv x| ≤ 1
  · exact (D.st_spec hx).1
  · rw [st, dite_eq_right hx]; exact D.K.zero_mem

theorem st_eq_of_close {x k : M} (hk : k ∈ D.K) (h : |D.vv (x - k)| < 1) : D.st x = k := by
  have hx : |D.vv x| ≤ 1 := by
    have : x = (x - k) + k := by ring
    rw [this]
    exact (D.abs_vv_add_le _ _).trans (max_le h.le (D.abs_vv_le_one_of_mem k hk))
  exact D.eq_of_close_K (D.st_spec hx).1 hk
    (D.close_trans (D.close_symm (D.st_spec hx).2) h)

theorem abs_vv_le_one_of_close {x k : M} (hk : k ∈ D.K) (h : |D.vv (x - k)| < 1) :
    |D.vv x| ≤ 1 := by
  have : x = (x - k) + k := by ring
  rw [this]
  exact (D.abs_vv_add_le _ _).trans (max_le h.le (D.abs_vv_le_one_of_mem k hk))

/-- The positive point of `K` that represents the value of `y ≠ 0`. -/
theorem abs_vv_mem_K_pos {y : M} (hy : y ≠ 0) : |D.vv y| ∈ D.K ∧ 0 < |D.vv y| :=
  ⟨D.abs_vv_mem_K hy, D.abs_vv_pos hy⟩

/-! ### Definability in the `T_convex`-reduct -/

/-- `S ⊆ VF^α` is definable in the `T_convex`-reduct `(VF, 𝒪)` with parameters from `VF`. -/
@[expose] def CDef {α : Type*} (S : Set (α → M)) : Prop :=
  letI := convexStructure D.valuationSubring L
  (Set.univ : Set M).Definable (convexLanguage L) S

variable {D}

theorem CDef.inter {α : Type*} {S S' : Set (α → M)} (h : D.CDef S) (h' : D.CDef S') :
    D.CDef (S ∩ S') := by
  let _ := convexStructure D.valuationSubring L
  exact Set.Definable.inter h h'

theorem CDef.union {α : Type*} {S S' : Set (α → M)} (h : D.CDef S) (h' : D.CDef S') :
    D.CDef (S ∪ S') := by
  let _ := convexStructure D.valuationSubring L
  exact Set.Definable.union h h'

theorem CDef.compl {α : Type*} {S : Set (α → M)} (h : D.CDef S) : D.CDef Sᶜ := by
  let _ := convexStructure D.valuationSubring L
  exact Set.Definable.compl h

theorem CDef.preimage {α β : Type*} (f : α → β) {S : Set (α → M)} (h : D.CDef S) :
    D.CDef ((fun z : β → M => z ∘ f) ⁻¹' S) := by
  let _ := convexStructure D.valuationSubring L
  exact Set.Definable.preimage_comp f h

theorem CDef.image {α β : Type*} [Finite α] [Finite β] (f : α → β) {S : Set (β → M)}
    (h : D.CDef S) : D.CDef ((fun z : β → M => z ∘ f) '' S) := by
  let _ := convexStructure D.valuationSubring L
  exact Set.Definable.image_comp h f

theorem CDef.iInter {α ι : Type*} [Finite ι] {S : ι → Set (α → M)} (h : ∀ i, D.CDef (S i)) :
    D.CDef (⋂ i, S i) := by
  let _ := convexStructure D.valuationSubring L
  exact Set.definable_iInter_of_finite h

theorem cdef_univ {α : Type*} : D.CDef (Set.univ : Set (α → M)) := by
  let _ := convexStructure D.valuationSubring L
  exact Set.definable_univ

theorem cdef_empty {α : Type*} : D.CDef (∅ : Set (α → M)) := by
  let _ := convexStructure D.valuationSubring L
  exact Set.definable_empty

theorem CDef.congr {α : Type*} {S S' : Set (α → M)} (h : D.CDef S) (e : S = S') : D.CDef S' :=
  e ▸ h

variable (D)

/-- Sets defined by `L_T`-formulas with parameters are `CDef`. -/
theorem cdef_of_formula {α : Type*} {p : ℕ} (φ : L.Formula (α ⊕ Fin p)) (a : Fin p → M) :
    D.CDef {x : α → M | φ.Realize (Sum.elim x a)} := by
  let _ := convexStructure D.valuationSubring L
  have : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn M := convexStructure_expansion _
  have h : (Set.univ : Set M).Definable L {x : α → M | φ.Realize (Sum.elim x a)} := by
    rw [Set.definable_iff_exists_formula_sum]
    refine ⟨φ.relabel (Sum.elim Sum.inr (fun j => Sum.inl ⟨a j, Set.mem_univ _⟩)), ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, Formula.realize_relabel]
    apply iff_of_eq
    congr 1
    funext z
    rcases z with z | j <;> rfl
  exact h.map_expansion (LHom.sumInl : L →ᴸ convexLanguage L)

/-- `{x | τ(x, a) ∈ 𝒪}` is `CDef`. -/
theorem cdef_mem_O {α : Type*} {p : ℕ} (τ : L.Term (α ⊕ Fin p)) (a : Fin p → M) :
    D.CDef {x : α → M | |D.vv (τ.realize (Sum.elim x a))| ≤ 1} := by
  let _ := convexStructure D.valuationSubring L
  have : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn M := convexStructure_expansion _
  show (Set.univ : Set M).Definable (convexLanguage L) _
  rw [Set.definable_iff_exists_formula_sum]
  let τ' : L.Term ((Set.univ : Set M) ⊕ α) :=
    τ.relabel (Sum.elim Sum.inr (fun j => Sum.inl ⟨a j, Set.mem_univ _⟩))
  refine ⟨Relations.formula₁ (Sum.inr RingPredicate.mem : (convexLanguage L).Relations 1)
    ((LHom.sumInl : L →ᴸ convexLanguage L).onTerm τ'), ?_⟩
  ext x
  have e : τ'.realize (Sum.elim (Subtype.val) x) = τ.realize (Sum.elim x a) := by
    simp only [τ', Term.realize_relabel]
    congr 1
    funext z
    rcases z with z | j <;> rfl
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  refine Iff.trans ?_ (convexStructure_mem D.valuationSubring _).symm
  simp only [Matrix.cons_val_zero, Term.realize_relabel, Sum.elim_comp_inl,
    LHom.realize_onTerm, e]
  exact Iff.rfl

/-! ### Terms for the field operations -/

variable (hT) in
/-- `τ₁ - τ₂`. -/
@[expose] def tSub {β : Type*} (τ₁ τ₂ : L.Term β) : L.Term β := hT.terms.sub.subst ![τ₁, τ₂]

variable (hT) in
/-- `τ₁ * τ₂`. -/
@[expose] def tMul {β : Type*} (τ₁ τ₂ : L.Term β) : L.Term β := hT.terms.mul.subst ![τ₁, τ₂]

variable (hT) in
/-- `τ⁻¹`. -/
@[expose] def tInv {β : Type*} (τ : L.Term β) : L.Term β := hT.terms.inv.subst ![τ]

variable (hT) in
/-- `0`. -/
@[expose] def tZero {β : Type*} : L.Term β := hT.terms.zero.relabel Empty.elim

omit [IsStrictOrderedRing M] [TopologicalSpace M] [OrderTopology M] in
theorem realize_tSub (hF : InterpretsOrderedFieldTerms (A := M) hT.terms) {β : Type*} (τ₁ τ₂ : L.Term β) (w : β → M) :
    (tSub hT τ₁ τ₂).realize w = τ₁.realize w - τ₂.realize w := by
  rw [tSub, Term.realize_subst]
  have := hF.sub ![τ₁.realize w, τ₂.realize w]
  rw [show (fun i => (![τ₁, τ₂] i).realize w) = ![τ₁.realize w, τ₂.realize w] by
    funext i; fin_cases i <;> rfl]
  exact this

omit [IsStrictOrderedRing M] [TopologicalSpace M] [OrderTopology M] in
theorem realize_tMul (hF : InterpretsOrderedFieldTerms (A := M) hT.terms) {β : Type*} (τ₁ τ₂ : L.Term β) (w : β → M) :
    (tMul hT τ₁ τ₂).realize w = τ₁.realize w * τ₂.realize w := by
  rw [tMul, Term.realize_subst]
  have := hF.mul ![τ₁.realize w, τ₂.realize w]
  rw [show (fun i => (![τ₁, τ₂] i).realize w) = ![τ₁.realize w, τ₂.realize w] by
    funext i; fin_cases i <;> rfl]
  exact this

omit [IsStrictOrderedRing M] [TopologicalSpace M] [OrderTopology M] in
theorem realize_tInv (hF : InterpretsOrderedFieldTerms (A := M) hT.terms) {β : Type*} (τ : L.Term β) (w : β → M) :
    (tInv hT τ).realize w = (τ.realize w)⁻¹ := by
  rw [tInv, Term.realize_subst]
  have := hF.inv ![τ.realize w]
  rw [show (fun i => (![τ] i).realize w) = ![τ.realize w] by funext i; fin_cases i; rfl]
  exact this

omit [IsStrictOrderedRing M] [TopologicalSpace M] [OrderTopology M] in
theorem realize_tZero (hF : InterpretsOrderedFieldTerms (A := M) hT.terms) {β : Type*} (w : β → M) : (tZero hT (β := β)).realize w = 0 := by
  rw [tZero, Term.realize_relabel]
  have := hF.zero
  rw [show (w ∘ Empty.elim) = (Empty.elim : Empty → M) from funext fun e => e.elim]
  exact this

/-! ### Basic `CDef` sets -/

theorem cdef_eq_zero {α : Type*} {p : ℕ} (τ : L.Term (α ⊕ Fin p)) (a : Fin p → M) :
    D.CDef {x : α → M | τ.realize (Sum.elim x a) = 0} := by
  refine (D.cdef_of_formula (τ.equal (tZero hT)) a).congr ?_
  ext x
  simp only [Set.mem_ofPred_eq, Formula.realize_equal, realize_tZero D.interprets_terms]

/-- `{x | τ(x, a) ∈ 𝔪}`. -/
theorem cdef_mem_m {α : Type*} {p : ℕ} (τ : L.Term (α ⊕ Fin p)) (a : Fin p → M) :
    D.CDef {x : α → M | |D.vv (τ.realize (Sum.elim x a))| < 1} := by
  refine ((D.cdef_mem_O τ a).inter ((D.cdef_eq_zero τ a).union
    (D.cdef_mem_O (tInv hT τ) a).compl)).congr ?_
  ext x
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq,
    realize_tInv D.interprets_terms]
  set y := τ.realize (Sum.elim x a)
  constructor
  · rintro ⟨h1, h0 | h2⟩
    · rw [h0, D.vv_zero, abs_zero]; exact zero_lt_one
    · have hy0 : y ≠ 0 := by rintro h; rw [h, inv_zero, D.vv_zero, abs_zero] at h2; exact h2 zero_le_one
      rw [D.vv_inv hy0, abs_inv] at h2
      have hpos : 0 < |D.vv y| := abs_pos.mpr (D.vv_ne_zero _ hy0)
      rw [inv_le_one₀ hpos, not_le] at h2
      exact h2
  · intro h
    refine ⟨h.le, ?_⟩
    by_cases hy0 : y = 0
    · exact Or.inl hy0
    · right
      rw [D.vv_inv hy0, abs_inv]
      have hpos : 0 < |D.vv y| := abs_pos.mpr (D.vv_ne_zero _ hy0)
      rw [inv_le_one₀ hpos, not_le]
      exact h

/-- `{x | τ(x, a) ≠ 0 ∧ |vv τ(x, a)| = |vv τ'(x, a)|}`, for `τ'` nonvanishing. -/
theorem cdef_abs_vv_eq {α : Type*} {p : ℕ} (τ τ' : L.Term (α ⊕ Fin p)) (a : Fin p → M)
    (hτ' : ∀ x : α → M, τ'.realize (Sum.elim x a) ≠ 0) :
    D.CDef {x : α → M | τ.realize (Sum.elim x a) ≠ 0 ∧
      |D.vv (τ.realize (Sum.elim x a))| = |D.vv (τ'.realize (Sum.elim x a))|} := by
  let ρ := tMul hT τ (tInv hT τ')
  refine (((D.cdef_eq_zero τ a).compl.inter (D.cdef_mem_O ρ a)).inter
    (D.cdef_mem_O (tInv hT ρ) a)).congr ?_
  ext x
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, ρ, realize_tInv D.interprets_terms,
    realize_tMul D.interprets_terms]
  set y := τ.realize (Sum.elim x a)
  set y' := τ'.realize (Sum.elim x a)
  have hy' : y' ≠ 0 := hτ' x
  have hp' : 0 < |D.vv y'| := abs_pos.mpr (D.vv_ne_zero _ hy')
  have key : |D.vv (y * y'⁻¹)| = |D.vv y| / |D.vv y'| := by
    rw [D.vv_mul, D.vv_inv hy', abs_mul, abs_inv, div_eq_mul_inv]
  constructor
  · rintro ⟨⟨hy0, h1⟩, h2⟩
    refine ⟨hy0, ?_⟩
    have hp : 0 < |D.vv y| := abs_pos.mpr (D.vv_ne_zero _ hy0)
    have key' : |D.vv (y * y'⁻¹)⁻¹| = (|D.vv y| / |D.vv y'|)⁻¹ := by
      rw [D.vv_inv (mul_ne_zero hy0 (inv_ne_zero hy')), abs_inv, key]
    rw [key, div_le_one hp'] at h1
    rw [key', inv_div, div_le_one hp] at h2
    exact le_antisymm h1 h2
  · rintro ⟨hy0, he⟩
    have hp : 0 < |D.vv y| := abs_pos.mpr (D.vv_ne_zero _ hy0)
    refine ⟨⟨hy0, ?_⟩, ?_⟩
    · rw [key, he, div_self hp'.ne']
    · rw [D.vv_inv (mul_ne_zero hy0 (inv_ne_zero hy')), abs_inv, key, he, div_self hp'.ne',
        inv_one]

/-! ### Residue and value coordinates -/

/-- `z` lies over the residue (`false`) or value (`true`) coordinate `X`. -/
@[expose] def Near (b : Bool) (z X : M) : Prop :=
  match b with
  | false => |D.vv (z - X)| < 1
  | true => z ≠ 0 ∧ |D.vv z| = X

/-- The admissible `VF`-coordinates: in `𝒪` for residues, nonzero for values. -/
@[expose] def InDom (b : Bool) (z : M) : Prop :=
  match b with
  | false => |D.vv z| ≤ 1
  | true => z ≠ 0

/-- The coordinate of `K` under an admissible `z`. -/
noncomputable def canon (b : Bool) (z : M) : M :=
  match b with
  | false => D.st z
  | true => |D.vv z|

/-- The lift of a set of `K`-tuples, with coordinates labelled by `σ`. -/
@[expose] def liftS {α : Type*} (σ : α → Bool) (S : Set (α → D.kSubstructure)) : Set (α → M) :=
  {z | ∃ X ∈ S, ∀ i, D.Near (σ i) (z i) (X i)}

/-- The admissible tuples. -/
@[expose] def domS {α : Type*} (σ : α → Bool) : Set (α → M) := {z | ∀ i, D.InDom (σ i) (z i)}

/-- A set of residues and values is definable in the `T_convex`-reduct. -/
@[expose] def SDef {α : Type*} (σ : α → Bool) (S : Set (α → D.kSubstructure)) : Prop :=
  D.CDef (D.liftS σ S)

/-- Value coordinates are positive. -/
@[expose] def PosS {α : Type*} (σ : α → Bool) : Set (α → D.kSubstructure) :=
  {X | ∀ i, σ i = true → 0 < X i}

theorem near_inDom {b : Bool} {z X : M} (hX : X ∈ D.K) (h : D.Near b z X) : D.InDom b z := by
  cases b
  · exact D.abs_vv_le_one_of_close hX h
  · exact h.1

theorem near_pos {z X : M} (h : D.Near true z X) : 0 < X := by
  obtain ⟨hz, rfl⟩ := h
  exact D.abs_vv_pos hz

theorem canon_mem_K (b : Bool) (z : M) : D.canon b z ∈ D.K := by
  cases b
  · exact D.st_mem_K z
  · by_cases hz : z = 0
    · simp only [canon, hz, D.vv_zero, abs_zero]; exact D.K.zero_mem
    · exact D.abs_vv_mem_K hz

theorem near_canon {b : Bool} {z : M} (h : D.InDom b z) : D.Near b z (D.canon b z) := by
  cases b
  · exact (D.st_spec h).2
  · exact ⟨h, rfl⟩

theorem near_unique {b : Bool} {z X X' : M} (hX : X ∈ D.K) (hX' : X' ∈ D.K) (h : D.Near b z X)
    (h' : D.Near b z X') : X = X' := by
  cases b
  · exact D.eq_of_close_K hX hX' (D.close_trans (D.close_symm h) h')
  · exact h.2.symm.trans h'.2

/-- The canonical `K`-tuple under an admissible tuple. -/
noncomputable def canonS {α : Type*} (σ : α → Bool) (z : α → M) : α → D.kSubstructure :=
  fun i => ⟨D.canon (σ i) (z i), D.canon_mem_K _ _⟩

theorem mem_liftS_iff {α : Type*} {σ : α → Bool} {S : Set (α → D.kSubstructure)} {z : α → M}
    (hz : z ∈ D.domS σ) : z ∈ D.liftS σ S ↔ D.canonS σ z ∈ S := by
  constructor
  · rintro ⟨X, hX, hnear⟩
    convert hX using 1
    funext i
    exact Subtype.ext (D.near_unique (D.canon_mem_K _ _) (X i).2 (D.near_canon (hz i)) (hnear i))
  · intro h
    exact ⟨_, h, fun i => D.near_canon (hz i)⟩

theorem liftS_subset_domS {α : Type*} (σ : α → Bool) (S : Set (α → D.kSubstructure)) :
    D.liftS σ S ⊆ D.domS σ := by
  rintro z ⟨X, -, hnear⟩ i
  exact D.near_inDom (X i).2 (hnear i)

theorem canonS_pos {α : Type*} {σ : α → Bool} {z : α → M} (hz : z ∈ D.domS σ) :
    D.canonS σ z ∈ D.PosS σ := by
  intro i hi
  have h := D.near_canon (hz i)
  show 0 < D.canon (σ i) (z i)
  revert h
  rw [hi]
  exact D.near_pos

theorem liftS_eq {α : Type*} (σ : α → Bool) (S : Set (α → D.kSubstructure)) :
    D.liftS σ S = {z | z ∈ D.domS σ ∧ D.canonS σ z ∈ S} := by
  ext z
  exact ⟨fun h => ⟨D.liftS_subset_domS σ S h, (D.mem_liftS_iff (D.liftS_subset_domS σ S h)).mp h⟩,
    fun ⟨hz, h⟩ => (D.mem_liftS_iff hz).mpr h⟩

theorem cdef_domS {α : Type*} [Finite α] (σ : α → Bool) : D.CDef (D.domS σ) := by
  have : D.domS σ = ⋂ i, {z : α → M | D.InDom (σ i) (z i)} := by
    ext z; simp [domS]
  rw [this]
  refine CDef.iInter fun i => ?_
  cases h : σ i
  · refine (D.cdef_mem_O (p := 0) (Term.var (Sum.inl i)) finZeroElim).congr ?_
    ext z; simp [InDom]
  · refine (D.cdef_eq_zero (p := 0) (Term.var (Sum.inl i)) finZeroElim).compl.congr ?_
    ext z; simp [InDom]

/-- A representative of a coordinate of `K`: itself for residues, `π` of it for values. -/
noncomputable def rep (b : Bool) (X : M) : M :=
  match b with
  | false => X
  | true => D.π X

theorem near_rep {b : Bool} {X : M} (hX : X ∈ D.K) (hpos : b = true → 0 < X) :
    D.Near b (D.rep b X) X := by
  cases b
  · show |D.vv (X - X)| < 1
    rw [sub_self, D.vv_zero, abs_zero]; exact zero_lt_one
  · have h0 := hpos rfl
    exact ⟨D.π_ne_zero hX h0.ne', D.abs_vv_π hX h0⟩

/-! ### Closure properties of `SDef` -/

variable {D}

theorem SDef.inter {α : Type*} {σ : α → Bool} {S S' : Set (α → D.kSubstructure)}
    (h : D.SDef σ S) (h' : D.SDef σ S') : D.SDef σ (S ∩ S') := by
  refine (CDef.inter h h').congr ?_
  rw [D.liftS_eq, D.liftS_eq, D.liftS_eq]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto

theorem SDef.union {α : Type*} {σ : α → Bool} {S S' : Set (α → D.kSubstructure)}
    (h : D.SDef σ S) (h' : D.SDef σ S') : D.SDef σ (S ∪ S') := by
  refine (CDef.union h h').congr ?_
  rw [D.liftS_eq, D.liftS_eq, D.liftS_eq]
  ext z
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  tauto

theorem SDef.compl {α : Type*} [Finite α] {σ : α → Bool} {S : Set (α → D.kSubstructure)}
    (h : D.SDef σ S) : D.SDef σ Sᶜ := by
  refine ((D.cdef_domS σ).inter (CDef.compl h)).congr ?_
  rw [D.liftS_eq, D.liftS_eq]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
  tauto

theorem SDef.congr {α : Type*} {σ : α → Bool} {S S' : Set (α → D.kSubstructure)}
    (h : D.SDef σ S) (e : S = S') : D.SDef σ S' := e ▸ h

theorem SDef.preimage {α β : Type*} [Finite β] {σ : α → Bool} {σ' : β → Bool} (f : α → β)
    (hf : ∀ i, σ' (f i) = σ i) {S : Set (α → D.kSubstructure)} (h : D.SDef σ S) :
    D.SDef σ' {Y | Y ∘ f ∈ S} := by
  refine ((D.cdef_domS σ').inter (CDef.preimage f h)).congr ?_
  rw [D.liftS_eq, D.liftS_eq]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hz, -, hS⟩
    refine ⟨hz, ?_⟩
    convert hS using 1
    funext i
    apply Subtype.ext
    show D.canon (σ' (f i)) (z (f i)) = D.canon (σ i) (z (f i))
    rw [hf]
  · rintro ⟨hz, hS⟩
    have hz' : z ∘ f ∈ D.domS σ := fun i => by
      have := hz (f i); rw [hf] at this; exact this
    refine ⟨hz, hz', ?_⟩
    convert hS using 1
    funext i
    apply Subtype.ext
    show D.canon (σ i) (z (f i)) = D.canon (σ' (f i)) (z (f i))
    rw [hf]

theorem SDef.proj {α β : Type*} [Finite α] [Finite β] {σ' : β → Bool} (f : α → β)
    (hf : Function.Injective f) {S : Set (β → D.kSubstructure)} (h : D.SDef σ' S) :
    D.SDef (σ' ∘ f) ((fun Y => Y ∘ f) '' (S ∩ D.PosS σ')) := by
  classical
  refine (CDef.image f h).congr ?_
  ext z
  constructor
  · rintro ⟨z', hz', rfl⟩
    have hd := D.liftS_subset_domS σ' S hz'
    refine (D.mem_liftS_iff (σ := σ' ∘ f) (fun i => hd (f i))).mpr ⟨D.canonS σ' z',
      ⟨(D.mem_liftS_iff hd).mp hz', D.canonS_pos hd⟩, ?_⟩
    rfl
  · intro hz
    have hd := D.liftS_subset_domS _ _ hz
    obtain ⟨Y, ⟨hYS, hYpos⟩, hY⟩ := (D.mem_liftS_iff hd).mp hz
    let z' : β → M := fun b =>
      if hb : ∃ a, f a = b then z (Classical.choose hb) else D.rep (σ' b) (Y b)
    have hz'f : z' ∘ f = z := by
      funext a
      have hb : ∃ a', f a' = f a := ⟨a, rfl⟩
      simp only [Function.comp_apply, z', dite_eq_left hb]
      rw [hf (Classical.choose_spec hb)]
    refine ⟨z', ⟨Y, hYS, fun b => ?_⟩, hz'f⟩
    by_cases hb : ∃ a, f a = b
    · obtain ⟨a, rfl⟩ := hb
      have := congrFun hY a
      have hza : z' (f a) = z a := congrFun hz'f a
      rw [hza]
      have hn := D.near_canon (hd a)
      have e : D.canon ((σ' ∘ f) a) (z a) = Y (f a) := congrArg Subtype.val this.symm
      rw [e] at hn
      exact hn
    · simp only [z', dite_eq_right hb]
      exact D.near_rep (Y b).2 (hYpos b)

theorem sdef_univ {α : Type*} [Finite α] (σ : α → Bool) : D.SDef σ Set.univ := by
  refine (D.cdef_domS σ).congr ?_
  rw [D.liftS_eq]
  ext z
  simp

variable (D) in
theorem near_iff_canon {b : Bool} {z : M} (hz : D.InDom b z) {X : M} (hX : X ∈ D.K) :
    D.Near b z X ↔ D.canon b z = X :=
  ⟨fun h => D.near_unique (D.canon_mem_K _ _) hX (D.near_canon hz) h,
    fun h => h ▸ D.near_canon hz⟩

theorem sdef_res_const {α : Type*} [Finite α] {σ : α → Bool} (i : α) (hi : σ i = false)
    (c : D.kSubstructure) : D.SDef σ {X | X i = c} := by
  refine ((D.cdef_domS σ).inter (D.cdef_mem_m (p := 1)
    (tSub hT (Term.var (Sum.inl i)) (Term.var (Sum.inr 0))) ![(c : M)])).congr ?_
  rw [D.liftS_eq]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, realize_tSub D.interprets_terms,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
  refine and_congr_right fun hz => ?_
  have h := D.near_iff_canon (hz i) c.2
  rw [Subtype.ext_iff]
  show _ ↔ D.canon (σ i) (z i) = c
  revert h
  rw [hi]
  exact id

theorem sdef_val_const {α : Type*} [Finite α] {σ : α → Bool} (i : α) (hi : σ i = true)
    (c : D.kSubstructure) (hc : 0 < c) : D.SDef σ {X | X i = c} := by
  have hc0 : (0 : M) < c := hc
  refine ((D.cdef_domS σ).inter (D.cdef_abs_vv_eq (p := 1) (Term.var (Sum.inl i))
    (Term.var (Sum.inr 0)) ![D.π (c : M)] (fun _ => D.π_ne_zero c.2 hc0.ne'))).congr ?_
  rw [D.liftS_eq]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr, Matrix.cons_val_zero, D.abs_vv_π c.2 hc0]
  refine and_congr_right fun hz => ?_
  have h := D.near_iff_canon (hz i) c.2
  rw [Subtype.ext_iff]
  show _ ↔ D.canon (σ i) (z i) = c
  revert h
  rw [hi]
  exact id

/-- Infinitesimals are closed under `K`-linear combinations. -/
theorem abs_vv_lin_lt {D : TKVFModel hT hexp M} {c e : M} (hc : c ∈ D.K) (he : |D.vv e| < 1) :
    |D.vv (c * e)| < 1 := by
  rw [D.vv_mul, abs_mul]
  calc |D.vv c| * |D.vv e| ≤ 1 * |D.vv e| :=
        mul_le_mul_of_nonneg_right (D.abs_vv_le_one_of_mem c hc) (abs_nonneg _)
    _ < 1 := by rw [one_mul]; exact he

theorem abs_vv_add_lt {D : TKVFModel hT hexp M} {e e' : M} (he : |D.vv e| < 1)
    (he' : |D.vv e'| < 1) : |D.vv (e + e')| < 1 :=
  (D.abs_vv_add_le _ _).trans_lt (max_lt he he')

/-- An infinitesimal perturbation of a point of `K` is infinitesimal only if the point is `0`. -/
theorem close_zero_iff {D : TKVFModel hT hexp M} {d e : M} (hd : d ∈ D.K) (he : |D.vv e| < 1) :
    |D.vv (d + e)| < 1 ↔ d = 0 := by
  constructor
  · intro h
    have : d = (d + e) - e := by ring
    refine D.eq_zero_of_mem_of_abs_vv_lt hd ?_
    rw [this, sub_eq_add_neg]
    exact abs_vv_add_lt h (by rw [D.vv_neg, abs_neg]; exact he)
  · rintro rfl
    rw [zero_add]; exact he

theorem sdef_res_affine {α : Type*} [Finite α] {σ : α → Bool} (i j k : α) (hi : σ i = false)
    (hj : σ j = false) (hk : σ k = false) (c₁ c₂ c₀ : D.kSubstructure) :
    D.SDef σ {X | X k = c₁ * X i + c₂ * X j + c₀} := by
  let τ : L.Term (α ⊕ Fin 3) :=
    tSub hT (tSub hT (tSub hT (Term.var (Sum.inl k))
      (tMul hT (Term.var (Sum.inr 0)) (Term.var (Sum.inl i))))
      (tMul hT (Term.var (Sum.inr 1)) (Term.var (Sum.inl j)))) (Term.var (Sum.inr 2))
  refine ((D.cdef_domS σ).inter (D.cdef_mem_m τ ![(c₁ : M), c₂, c₀])).congr ?_
  rw [D.liftS_eq]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, τ, realize_tSub D.interprets_terms,
    realize_tMul D.interprets_terms, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  refine and_congr_right fun hz => ?_
  show |D.vv (z k - (c₁ : M) * z i - c₂ * z j - c₀)| < 1 ↔ _
  have hzi := D.st_spec (show |D.vv (z i)| ≤ 1 by have := hz i; rw [hi] at this; exact this)
  have hzj := D.st_spec (show |D.vv (z j)| ≤ 1 by have := hz j; rw [hj] at this; exact this)
  have hzk := D.st_spec (show |D.vv (z k)| ≤ 1 by have := hz k; rw [hk] at this; exact this)
  have ei : ((D.canonS σ z i : D.kSubstructure) : M) = D.st (z i) := by
    show D.canon (σ i) (z i) = _; rw [hi]; rfl
  have ej : ((D.canonS σ z j : D.kSubstructure) : M) = D.st (z j) := by
    show D.canon (σ j) (z j) = _; rw [hj]; rfl
  have ek : ((D.canonS σ z k : D.kSubstructure) : M) = D.st (z k) := by
    show D.canon (σ k) (z k) = _; rw [hk]; rfl
  rw [Subtype.ext_iff]
  simp only [k_coe_add, k_coe_mul, ek, ei, ej]
  set Δ : M := D.st (z k) - ((c₁ : M) * D.st (z i) + c₂ * D.st (z j) + c₀)
  have hΔ : Δ ∈ D.K := D.K.sub_mem hzk.1 (D.K.add_mem (D.K.add_mem (D.K.mul_mem c₁.2 hzi.1)
    (D.K.mul_mem c₂.2 hzj.1)) c₀.2)
  have he : |D.vv ((z k - D.st (z k)) - (c₁ : M) * (z i - D.st (z i)) -
      (c₂ : M) * (z j - D.st (z j)))| < 1 := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    refine abs_vv_add_lt (abs_vv_add_lt hzk.2 ?_) ?_
    · rw [D.vv_neg, abs_neg]; exact abs_vv_lin_lt c₁.2 hzi.2
    · rw [D.vv_neg, abs_neg]; exact abs_vv_lin_lt c₂.2 hzj.2
  have e : z k - (c₁ : M) * z i - c₂ * z j - c₀ = Δ + ((z k - D.st (z k)) -
      (c₁ : M) * (z i - D.st (z i)) - (c₂ : M) * (z j - D.st (z j))) := by
    simp only [Δ]; ring
  rw [e, close_zero_iff hΔ he, sub_eq_zero]

theorem sdef_res_le {α : Type*} [Finite α] {σ : α → Bool} (i j : α) (hi : σ i = false)
    (hj : σ j = false) : D.SDef σ {X | X i ≤ X j} := by
  have hF := D.interprets_terms
  refine ((D.cdef_domS σ).inter ((D.cdef_of_formula (p := 0)
    (Relations.formula₂ hT.terms.le (Term.var (Sum.inl i)) (Term.var (Sum.inl j)) :
      L.Formula (α ⊕ Fin 0)) finZeroElim).union (D.cdef_mem_m (p := 0)
      (tSub hT (Term.var (Sum.inl i)) (Term.var (Sum.inl j))) finZeroElim))).congr ?_
  rw [D.liftS_eq]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, Formula.realize_rel₂,
    realize_tSub hF, Term.realize_var, Sum.elim_inl]
  refine and_congr_right fun hz => ?_
  rw [hF.le]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hzi := D.st_spec (show |D.vv (z i)| ≤ 1 by have := hz i; rw [hi] at this; exact this)
  have hzj := D.st_spec (show |D.vv (z j)| ≤ 1 by have := hz j; rw [hj] at this; exact this)
  have ei : ((D.canonS σ z i : D.kSubstructure) : M) = D.st (z i) := by
    show D.canon (σ i) (z i) = _; rw [hi]; rfl
  have ej : ((D.canonS σ z j : D.kSubstructure) : M) = D.st (z j) := by
    show D.canon (σ j) (z j) = _; rw [hj]; rfl
  rw [k_le_iff, ei, ej]
  -- `z i - z j = (st z i - st z j) + infinitesimal`
  have he : |D.vv ((z i - D.st (z i)) - (z j - D.st (z j)))| < 1 := by
    rw [sub_eq_add_neg]
    exact abs_vv_add_lt hzi.2 (by rw [D.vv_neg, abs_neg]; exact hzj.2)
  have e : z i - z j = (D.st (z i) - D.st (z j)) + ((z i - D.st (z i)) - (z j - D.st (z j))) := by
    ring
  have hd : D.st (z i) - D.st (z j) ∈ D.K := D.K.sub_mem hzi.1 hzj.1
  constructor
  · rintro (h | h)
    · by_contra hlt
      rw [not_le] at hlt
      have hpos : 0 < D.st (z i) - D.st (z j) := sub_pos.mpr hlt
      have hsmall := D.abs_lt_of_abs_vv_lt_one he hd hpos
      have : 0 < z i - z j := by
        rw [e]
        have := (abs_lt.mp hsmall).1
        linarith
      linarith
    · rw [e, close_zero_iff hd he, sub_eq_zero] at h
      exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · left
      have hpos : 0 < D.st (z j) - D.st (z i) := sub_pos.mpr h
      have hsmall := D.abs_lt_of_abs_vv_lt_one he (D.K.sub_mem hzj.1 hzi.1) hpos
      have : z i - z j < 0 := by
        rw [e]
        have := (abs_lt.mp hsmall).2
        linarith
      linarith
    · right
      rw [e, close_zero_iff hd he, h, sub_self]

theorem sdef_res_lt {α : Type*} [Finite α] {σ : α → Bool} (i j : α) (hi : σ i = false)
    (hj : σ j = false) : D.SDef σ {X | X i < X j} := by
  refine (sdef_res_le j i hj hi).compl.congr ?_
  ext X
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]

variable (D) in
/-- Sets of residues definable in the `T_convex`-reduct. -/
@[expose] def KDef {α : Type*} (S : Set (α → D.kSubstructure)) : Prop :=
  D.SDef (fun _ => false) S

end TKVFModel

end PseudoExp.Section2
