module

public import PseudoExpSection2.GenericPoint
public import PseudoExpSection2.KPartitionImage
public import Section2.Pregeometry

/-!
# The rank toolkit for Remark 2.21 (b) and (c)

For a set `S ⊆ VF`, write `cl_S(X) = dcl_T(K ∪ Δ ∪ S ∪ X)` (`dclKΔ (S ∪ X)`). A sequence `u` in
`VF` is *independent over `S`* (`Indep`) if each `u_j` lies outside `cl_S(u_i : i < j)`. This file
proves the facts about independence that the dimension theory of Remark 2.21 rests on. They use
only the cited `VFDimRankBound`, statement (*) and Lemma 2.18.

* **Rank bound** (`KPartition.indep_le_fiber`, `indep_le_projectionDimension`). If `A` is
  definable over `S` and `x ∈ A` has `d` coordinates independent over `S`, then the fiber through
  `x` of a `K`-partition of `A` with parameters in `cl_S(∅)`, and so `A` itself, has projection
  dimension at least `d`. The fiber is `L_TΓ`-definable over `S` and points of `KΔ ⊆ cl_S(∅)`, so
  this is `VFDimRankBound`.
* **Generic points** (`exists_indep`, from (*)). For any finite `S`, a nonempty `A ⊆ VF^n` has a
  point with `dim_VF(A)` coordinates independent over `S`.
* **Exchange and Steinitz** (`exchange`, `indep_le`). `cl_S` has the exchange property: otherwise a
  point of the graph of an `L_T`-term function would have two independent coordinates, and
  `VFDimRankBound` would give the graph, a subset of `VF^2` with empty interior, projection
  dimension `2`. So `cl_S` is a pregeometry (generalized Euler's `matroidOfExchangeClosure`), and an
  independent sequence inside `cl_S(w_1, …, w_k)` has length at most `k`.
* **Spanning sequences** (`exists_span`). A point of a definable `A` is in `cl_S` of at most
  `dim_VF(A)` of its coordinates (a longest independent sequence).
* **Definable closure** (`mem_dclKΔ_of_unique`). If `G` is definable over a finite `A0` and `y` is
  the only point with `(x, y) ∈ G`, the coordinates of `y` lie in `cl_{A0}(x)`: the singleton has
  projection dimension `0`.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u

/-! ### Parameters of definable sets -/

/-- A set definable over a finite set `A0` is defined by one formula with parameters from `A0`. -/
theorem exists_formula_of_definable_finite {L' : Language} {N : Type*} [L'.Structure N] {k : ℕ}
    {A0 : Set N} (hA0 : A0.Finite) {s : Set (Fin k → N)} (h : A0.Definable L' s) :
    ∃ (q : ℕ) (c : Fin q → N) (θ : L'.Formula (Fin k ⊕ Fin q)),
      Set.range c ⊆ A0 ∧ ∀ z, z ∈ s ↔ θ.Realize (Sum.elim z c) := by
  classical
  have := hA0.fintype
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp h
  let e := Fintype.equivFin A0
  refine ⟨Fintype.card A0, fun j => (e.symm j : N),
    φ.relabel (Sum.elim (fun x => Sum.inr (e x)) Sum.inl), ?_, fun z => ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact (e.symm j).2
  have hz : z ∈ s ↔ φ.Realize (Sum.elim (↑) z) := by rw [hφ]; rfl
  rw [hz, Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext x
  rcases x with x | k
  · simp
  · rfl

/-! ### Topological facts in `VF^n` -/

section Topology

variable {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M]

omit [TopologicalSpace M] [OrderTopology M] in
/-- A box in `M^k` has two points that differ exactly in the coordinate `i`. -/
theorem exists_two_in_box {k : ℕ} (l r : Fin k → M) (hlr : ∀ j, l j < r j) (i : Fin k) :
    ∃ v v' : Fin k → M, (∀ j, l j < v j ∧ v j < r j) ∧ (∀ j, l j < v' j ∧ v' j < r j) ∧
      (∀ j, j ≠ i → v j = v' j) ∧ v i ≠ v' i := by
  classical
  let v : Fin k → M := fun j => (l j + r j) / 2
  let v' : Fin k → M := Function.update v i ((3 * l i + r i) / 4)
  have hv : ∀ j, l j < v j ∧ v j < r j := fun j => by
    have := hlr j
    constructor <;> simp only [v] <;> linarith
  refine ⟨v, v', hv, fun j => ?_, fun j hj => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj
      have := hlr j
      simp only [v', Function.update_self]
      constructor <;> linarith
    · simp only [v', Function.update_of_ne hj]
      exact hv j
  · simp only [v', Function.update_of_ne hj]
  · have := hlr i
    simp only [v', v, Function.update_self]
    intro h
    linarith

/-- A subset of `M^n` with at most one point has projection dimension `0`. -/
theorem projectionDimension_eq_zero_of_subsingleton {n : ℕ} {S : Set (Fin n → M)}
    (hS : S.Subsingleton) : projectionDimension S = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [projectionDimension_le_iff]
  rintro m p hm ⟨u₀, hu₀⟩
  obtain ⟨l, r, hlr, hbox⟩ := TKVFModel.exists_box_subset hu₀
  obtain ⟨v, v', hv, hv', -, hne⟩ := exists_two_in_box l r hlr ⟨0, hm⟩
  obtain ⟨x, hx, hxv⟩ := hbox v hv
  obtain ⟨x', hx', hxv'⟩ := hbox v' hv'
  exact hne (by rw [← hxv, ← hxv', hS hx hx'])

/-- The graph of a function `M → M`, a subset of `M^2`, has projection dimension at most `1`. -/
theorem projectionDimension_graph_le_one (g : M → M) :
    projectionDimension {x : Fin 2 → M | x 1 = g (x 0)} ≤ 1 := by
  rw [projectionDimension_le_iff]
  rintro m p hm ⟨u₀, hu₀⟩
  have hm2 : m.val = 2 := by have := m.isLt; omega
  have hbij : Function.Bijective p :=
    (Fintype.bijective_iff_injective_and_card p).mpr ⟨p.injective, by simp [hm2]⟩
  obtain ⟨i₀, hi₀⟩ := hbij.2 0
  obtain ⟨i₁, hi₁⟩ := hbij.2 1
  have hne : i₀ ≠ i₁ := fun h => by rw [h, hi₁] at hi₀; exact absurd hi₀ (by decide)
  obtain ⟨l, r, hlr, hbox⟩ := TKVFModel.exists_box_subset hu₀
  obtain ⟨v, v', hv, hv', heq, hdiff⟩ := exists_two_in_box l r hlr i₁
  obtain ⟨x, hx, hxv⟩ := hbox v hv
  obtain ⟨x', hx', hxv'⟩ := hbox v' hv'
  have h0 : x 0 = x' 0 := by
    have h1 : v i₀ = x 0 := by rw [← hxv]; simp [coordinateProjection, hi₀]
    have h2 : v' i₀ = x' 0 := by rw [← hxv']; simp [coordinateProjection, hi₀]
    rw [← h1, ← h2, heq i₀ hne]
  apply hdiff
  have h1 : v i₁ = x 1 := by rw [← hxv]; simp [coordinateProjection, hi₁]
  have h2 : v' i₁ = x' 1 := by rw [← hxv']; simp [coordinateProjection, hi₁]
  rw [h1, h2]
  have hx1 : x 1 = g (x 0) := hx
  have hx1' : x' 1 = g (x' 0) := hx'
  rw [hx1, hx1', h0]

end Topology

/-! ### Images of initial segments -/

section Segments

variable {M : Type*}

theorem image_snoc_Iio_castSucc {d : ℕ} (u : Fin d → M) (y : M) (j : Fin d) :
    (Fin.snoc u y : Fin (d + 1) → M) '' Set.Iio (Fin.castSucc j) ⊆ u '' Set.Iio j := by
  rintro _ ⟨i, hi, rfl⟩
  have hi' : i ≠ Fin.last d := fun h => by
    rw [h, Set.mem_Iio] at hi
    exact absurd hi (not_lt.mpr (Fin.le_last _))
  obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi'
  exact ⟨i', Fin.castSucc_lt_castSucc_iff.mp hi, by simp only [Fin.snoc_castSucc]⟩

theorem image_snoc_Iio_last {d : ℕ} (u : Fin d → M) (y : M) :
    (Fin.snoc u y : Fin (d + 1) → M) '' Set.Iio (Fin.last d) ⊆ Set.range u := by
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt (Set.mem_Iio.mp hi))
  exact ⟨i', by simp only [Fin.snoc_castSucc]⟩

theorem image_append_Iio_castAdd {d₁ d₂ : ℕ} (u₁ : Fin d₁ → M) (u₂ : Fin d₂ → M) (j : Fin d₁) :
    Fin.append u₁ u₂ '' Set.Iio (Fin.castAdd d₂ j) ⊆ u₁ '' Set.Iio j := by
  rintro _ ⟨i, hi, rfl⟩
  refine Fin.addCases (fun i hi => ?_) (fun i hi => ?_) i hi
  · refine ⟨i, ?_, by simp only [Fin.append_left]⟩
    rw [Set.mem_Iio, Fin.lt_def] at hi ⊢
    simpa using hi
  · exfalso
    have := Set.mem_Iio.mp hi
    rw [Fin.lt_def] at this
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    exact absurd this (by have := j.isLt; omega)

theorem image_append_Iio_natAdd {d₁ d₂ : ℕ} (u₁ : Fin d₁ → M) (u₂ : Fin d₂ → M) (j : Fin d₂) :
    Fin.append u₁ u₂ '' Set.Iio (Fin.natAdd d₁ j) ⊆ Set.range u₁ ∪ u₂ '' Set.Iio j := by
  rintro _ ⟨i, hi, rfl⟩
  refine Fin.addCases (fun i _ => ?_) (fun i hi => ?_) i hi
  · exact Or.inl ⟨i, by simp only [Fin.append_left]⟩
  · refine Or.inr ⟨i, ?_, by simp only [Fin.append_right]⟩
    rw [Set.mem_Iio, Fin.lt_def] at hi ⊢
    simpa using hi

end Segments

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

variable (D : TKVFModel hT hexp M)

/-! ### Independence -/

theorem dclKΔ_le {S S' : Set M} (h : S ⊆ D.dclKΔ S') : D.dclKΔ S ≤ D.dclKΔ S' := by
  refine Substructure.closure_le.mpr ?_
  rintro y ((hy | ⟨c, hc, rfl⟩) | hy)
  · exact D.K_subset_dclKΔ _ hy
  · exact D.π_mem_dclKΔ _ hc
  · exact h hy

/-- `u` is independent over `S`: each `u_j` lies outside `dcl_T(K ∪ Δ ∪ S ∪ {u_i : i < j})`. -/
@[expose] def Indep (S : Set M) {d : ℕ} (u : Fin d → M) : Prop :=
  ∀ j, u j ∉ D.dclKΔ (S ∪ u '' Set.Iio j)

variable {D}

theorem Indep.mono {S S' : Set M} (h : S ⊆ S') {d : ℕ} {u : Fin d → M} (hu : D.Indep S' u) :
    D.Indep S u :=
  fun j hj => hu j (D.dclKΔ_mono (Set.union_subset_union_left _ h) hj)

theorem Indep.injective {S : Set M} {d : ℕ} {u : Fin d → M} (hu : D.Indep S u) :
    Function.Injective u := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hu j (D.subset_dclKΔ _ (Or.inr ⟨i, h, hij⟩))
  · exact hu i (D.subset_dclKΔ _ (Or.inr ⟨j, h, hij.symm⟩))

theorem Indep.snoc {S : Set M} {d : ℕ} {u : Fin d → M} (hu : D.Indep S u) {y : M}
    (hy : y ∉ D.dclKΔ (S ∪ Set.range u)) : D.Indep S (Fin.snoc u y : Fin (d + 1) → M) := by
  intro j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [Fin.snoc_last]
    exact fun h => hy (D.dclKΔ_mono (Set.union_subset_union_right _ (image_snoc_Iio_last u y)) h)
  · simp only [Fin.snoc_castSucc]
    exact fun h => hu j
      (D.dclKΔ_mono (Set.union_subset_union_right _ (image_snoc_Iio_castSucc u y j)) h)

/-- An independent sequence followed by one independent over `S ∪ R`, where `R` contains the
first, is independent. -/
theorem Indep.append {S R : Set M} {d₁ d₂ : ℕ} {u₁ : Fin d₁ → M} {u₂ : Fin d₂ → M}
    (h₁ : D.Indep S u₁) (h₂ : D.Indep (S ∪ R) u₂) (hR : Set.range u₁ ⊆ R) :
    D.Indep S (Fin.append u₁ u₂) := by
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Fin.append_left]
    exact fun h => h₁ j
      (D.dclKΔ_mono (Set.union_subset_union_right _ (image_append_Iio_castAdd u₁ u₂ j)) h)
  · rw [Fin.append_right]
    refine fun h => h₂ j (D.dclKΔ_mono ?_ h)
    intro z hz
    rcases hz with hz | hz
    · exact Or.inl (Or.inl hz)
    · rcases image_append_Iio_natAdd u₁ u₂ j hz with hz | hz
      · exact Or.inl (Or.inr (hR hz))
      · exact Or.inr hz

variable (D)

/-! ### Exchange and Steinitz -/

/-- `X ↦ dcl_T(K ∪ Δ ∪ S ∪ X)` as a closure operator on `Set M`. -/
@[expose] def clOp (S : Set M) : ClosureOperator (Set M) where
  toFun X := (D.dclKΔ (S ∪ X) : Set M)
  monotone' X Y h := D.dclKΔ_mono (Set.union_subset_union_right _ h)
  le_closure' X := fun _ hx => D.subset_dclKΔ _ (Or.inr hx)
  idempotent' X := by
    apply le_antisymm
    · refine D.dclKΔ_le ?_
      rintro y (hy | hy)
      · exact D.subset_dclKΔ _ (Or.inl hy)
      · exact hy
    · exact D.dclKΔ_mono (Set.union_subset_union_right _ fun _ hx => D.subset_dclKΔ _ (Or.inr hx))

theorem clOp_apply (S X : Set M) : D.clOp S X = (D.dclKΔ (S ∪ X) : Set M) := rfl

/-- **Exchange** for `cl_S`, from `VFDimRankBound`: if `a ∈ cl_S(X ∪ {b}) ∖ cl_S(X)`, then
`b ∈ cl_S(X ∪ {a})`. Otherwise `a = t(b, c)` for an `L_T`-term `t` and parameters `c` in `cl_S(X)`,
and the point `(b, a)` of the graph of `t(·, c)` has two coordinates independent over `c`; by
`VFDimRankBound` the graph would have projection dimension `2`. -/
theorem exchange (hrank : D.VFDimRankBound) (S X : Set M) (a b : M)
    (ha : a ∈ D.clOp S (insert b X)) (hna : a ∉ D.clOp S X) : b ∈ D.clOp S (insert a X) := by
  classical
  by_contra hb
  rw [clOp_apply] at ha hna hb
  let _ := D.toLTKStructure
  set V : Set M := (D.K : Set M) ∪ D.π '' D.K ∪ (S ∪ insert b X) with hV
  obtain ⟨t, ht⟩ := (Substructure.mem_closure_iff_exists_term (L := L) (s := V)).mp ha
  let F := t.varFinset
  let eqv : F ≃ Fin F.card := F.equivFin
  let c : Fin F.card → M := fun i => if ((eqv.symm i : V) : M) = b then 0 else ((eqv.symm i : V) : M)
  let leaf : F → Fin 1 ⊕ Fin F.card := fun z => if ((z : V) : M) = b then Sum.inl 0 else
    Sum.inr (eqv z)
  let t' : L.Term (Fin 1 ⊕ Fin F.card) := t.restrictVar leaf
  have ht' : t'.realize (Sum.elim (fun _ => b) c) = a := by
    rw [← ht]
    refine Term.realize_restrictVar _ fun z => ?_
    by_cases hz : ((z : V) : M) = b
    · simp only [leaf, hz, ↓reduceIte, Sum.elim_inl]
    · simp only [leaf, hz, ↓reduceIte, Sum.elim_inr, c, Equiv.symm_apply_apply]
  have hC : LClosed L (D.dclKΔ (S ∪ X) : Set M) := D.lClosed_dclKΔ _
  have hc : Set.range c ⊆ D.dclKΔ (S ∪ X) := by
    rintro _ ⟨i, rfl⟩
    simp only [c]
    split_ifs with h
    · exact hC.zero_mem D.interprets_terms
    · rcases (eqv.symm i : V).2 with (hK | hπ) | hS | hb' | hX
      · exact D.K_subset_dclKΔ _ hK
      · obtain ⟨c', hc', hc''⟩ := hπ
        rw [← hc'']
        exact D.π_mem_dclKΔ _ hc'
      · exact D.subset_dclKΔ _ (Or.inl hS)
      · exact absurd hb' h
      · exact D.subset_dclKΔ _ (Or.inr hX)
  -- the graph formula `x₁ = t'(x₀, c)`
  let ts : Fin 1 ⊕ Fin F.card → FTerm L (2 + F.card) 0 .vf :=
    Sum.elim (fun _ => FTerm.varV (Fin.castAdd F.card 0)) (fun i => FTerm.varV (Fin.natAdd 2 i))
  let θ : FForm L (2 + F.card) 0 := FForm.equal (FTerm.varV (Fin.castAdd F.card 1))
    (FTerm.ofTermV t' ts)
  have hθ : θ.IsTΓ := .equalV (.varV _) (FTerm.IsTV.ofTermV t' ts (by
    rintro (_ | _) <;> exact .varV _))
  have hreal : ∀ x : Fin 2 → M, θ.Realize (Fin.append x c) Fin.elim0 ↔
      x 1 = t'.realize (Sum.elim (fun _ => x 0) c) := by
    intro x
    have h1 : θ.Realize (Fin.append x c) Fin.elim0 ↔
        FTerm.realize (Fin.append x c) Fin.elim0 (FTerm.varV (L := L) (ng := 0) (Fin.castAdd F.card 1)) =
          FTerm.realize (Fin.append x c) Fin.elim0 (FTerm.ofTermV t' ts) := Iff.rfl
    rw [h1, D.realize_ofTermV]
    have e1 : FTerm.realize (Fin.append x c) Fin.elim0
        (FTerm.varV (L := L) (ng := 0) (Fin.castAdd F.card 1)) = x 1 := Fin.append_left _ _ _
    rw [e1]
    apply Eq.congr_right
    congr 1
    funext v
    rcases v with v | v
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _
  let pt : Fin 2 → M := ![b, a]
  let e : Fin 2 ↪ Fin 2 := (Equiv.swap (0 : Fin 2) 1).toEmbedding
  have he0 : e 0 = 1 := Equiv.swap_apply_left _ _
  have he1 : e 1 = 0 := Equiv.swap_apply_right _ _
  have hpt : θ.Realize (Fin.append pt c) Fin.elim0 := by
    rw [hreal]
    simp only [pt, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ht'.symm
  have hd := hrank θ hθ c pt e hpt (by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · -- `a ∉ closure (range c)`
      have hIio : (fun i => pt (e i)) '' Set.Iio (0 : Fin 2) = ∅ := by
        ext z
        simp only [Set.mem_image, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_exists,
          not_and]
        intro i hi
        exact absurd hi (Fin.not_lt_zero i)
      rw [hIio, Set.union_empty, he0]
      intro h
      exact hna (Substructure.closure_le.mpr hc h)
    · -- `b ∉ closure (range c ∪ {a})`
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      have hIio : (fun i => pt (e i)) '' Set.Iio (Fin.succ (0 : Fin 1)) ⊆ {a} := by
        rintro _ ⟨i, hi, rfl⟩
        have hi0 : i = 0 := by
          rw [Set.mem_Iio] at hi
          exact Fin.ext (by have := Fin.lt_def.mp hi; simp at this; omega)
        subst hi0
        simp only [he0, pt, Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_singleton_iff]
      have he1' : e (Fin.succ (0 : Fin 1)) = 0 := he1
      rw [he1']
      intro h
      apply hb
      refine (Substructure.closure_le.mpr ?_) h
      rintro z (hz | hz)
      · exact D.dclKΔ_mono (Set.union_subset_union_right _ (Set.subset_insert _ _)) (hc hz)
      · rw [hIio hz]
        exact D.subset_dclKΔ _ (Or.inr (Set.mem_insert _ _)))
  let g : M → M := fun z => t'.realize (Sum.elim (fun _ => z) c)
  have hset : {x : Fin 2 → M | θ.Realize (Fin.append x c) Fin.elim0} =
      {x : Fin 2 → M | x 1 = g (x 0)} := Set.ext hreal
  have h2 := projectionDimension_graph_le_one g
  rw [← hset] at h2
  omega

/-- `cl_S` is finitary. -/
theorem clOp_finite (S U : Set M) (x : M) (hx : x ∈ D.clOp S U) :
    ∃ V ⊆ U, V.Finite ∧ x ∈ D.clOp S V := by
  classical
  rw [clOp_apply] at hx
  set W : Set M := (D.K : Set M) ∪ D.π '' D.K ∪ (S ∪ U)
  obtain ⟨t, rfl⟩ := (Substructure.mem_closure_iff_exists_term (L := L) (s := W)).mp hx
  let V : Set M := {y ∈ U | ∃ z ∈ t.varFinset, (z : M) = y}
  have hVfin : V.Finite := by
    refine ((t.varFinset.finite_toSet.image ((↑) : W → M))).subset ?_
    rintro y ⟨-, z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  refine ⟨V, fun y hy => hy.1, hVfin, ?_⟩
  rw [clOp_apply]
  have h := Term.realize_restrictVar (t := t) (f := fun z => z) (v := fun z => ((z : W) : M))
    ((↑) : W → M) (fun _ => rfl)
  rw [← h]
  refine Term.realize_mem _ _ fun z => ?_
  rcases (z : W).2 with (hK | hπ) | hS | hU
  · exact D.K_subset_dclKΔ _ hK
  · obtain ⟨c', hc', hc''⟩ := hπ
    rw [← hc'']
    exact D.π_mem_dclKΔ _ hc'
  · exact D.subset_dclKΔ _ (Or.inl hS)
  · exact D.subset_dclKΔ _ (Or.inr ⟨hU, z, z.2, rfl⟩)

/-- **Steinitz**: a sequence independent over `S` inside `cl_S(w_1, …, w_k)` has length at most
`k`. From exchange, through the matroid of the pregeometry `cl_S`. -/
theorem indep_le (hrank : D.VFDimRankBound) {S : Set M} {d k : ℕ} {u : Fin d → M}
    (hu : D.Indep S u) {w : Fin k → M} (hw : ∀ j, u j ∈ D.dclKΔ (S ∪ Set.range w)) : d ≤ k := by
  classical
  let B : Matroid M := matroidOfExchangeClosure (D.clOp S) (D.exchange hrank S) (D.clOp_finite S)
  have hcl : ∀ X, B.closure X = D.clOp S X := matroidOfExchangeClosure_closure _ _ _
  have hE : B.E = Set.univ := matroidOfExchangeClosure_ground _ _ _
  have hind : ∀ j : ℕ, (hj : j ≤ d) → B.Indep (u '' {i | i.val < j}) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj' : j < d := hj
      have hI := ih hj'.le
      have hsplit : u '' {i : Fin d | i.val < j + 1} = insert (u ⟨j, hj'⟩) (u '' {i | i.val < j}) := by
        ext z
        simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff]
        constructor
        · rintro ⟨i, hi, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
          · exact Or.inr ⟨i, hi, rfl⟩
          · exact Or.inl (by rw [show i = ⟨j, hj'⟩ from Fin.ext hi])
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact ⟨⟨j, hj'⟩, Nat.lt_succ_self j, rfl⟩
          · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
      have hseg : u '' {i : Fin d | i.val < j} = u '' Set.Iio ⟨j, hj'⟩ := rfl
      have hnot : u ⟨j, hj'⟩ ∉ B.closure (u '' {i | i.val < j}) := by
        rw [hcl, clOp_apply, hseg]
        exact hu ⟨j, hj'⟩
      have hnot' : u ⟨j, hj'⟩ ∉ u '' {i | i.val < j} := fun h =>
        hnot (B.subset_closure _ (by rw [hE]; exact Set.subset_univ _) h)
      rw [hsplit, hI.insert_indep_iff_of_notMem hnot']
      exact ⟨by rw [hE]; trivial, hnot⟩
  have hrange : u '' {i : Fin d | i.val < d} = Set.range u := by
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, i.isLt, h⟩⟩
  have hI := hind d le_rfl
  rw [hrange] at hI
  have hsub : Set.range u ⊆ B.closure (Set.range w) := by
    rintro _ ⟨j, rfl⟩
    rw [hcl, clOp_apply]
    exact hw j
  have hrk := (B.eRk_mono hsub).trans_eq (B.eRk_closure_eq (Set.range w))
  have hcard : (Set.range w).encard ≤ (k : ℕ∞) := by
    rw [← Set.image_univ]
    exact (Set.encard_image_le w Set.univ).trans_eq (by simp)
  have hle := (hrk.trans (B.eRk_le_encard _)).trans hcard
  rw [hI.eRk_eq_encard, hu.injective.encard_range] at hle
  simpa using hle

/-! ### The rank bound -/

variable {D} {n : ℕ}

/-- **Rank bound**: if `x ∈ A` has `d` coordinates independent over `S`, and the parameters of the
`K`-partition `P` of `A` lie in `cl_S(∅)`, the fiber of `P` through `x` has projection dimension at
least `d`. By `VFDimRankBound`: the fiber is `L_TΓ`-definable over the parameters of `P` and
`p(x) ∈ KΔ`. -/
theorem KPartition.indep_le_fiber (hrank : D.VFDimRankBound) {A : Set (Fin n → M)}
    (P : D.KPartition A) {x : Fin n → M} (hx : x ∈ A) {S : Set M}
    (hS : Set.range P.c ⊆ D.dclKΔ S) {d : ℕ} (e : Fin d → Fin n) (he : D.Indep S (x ∘ e)) :
    d ≤ projectionDimension (P.fiber x) := by
  let _ := D.toLTKStructure
  let c'' : Fin (P.m + P.q) → M := Fin.append (P.p x) P.c
  let θ : FForm L (n + (P.m + P.q)) 0 := P.φ.rename (Fin.cast (Nat.add_assoc n P.m P.q)) id
  have hreal : ∀ x', θ.Realize (Fin.append x' c'') Fin.elim0 ↔ P.p x' = P.p x := by
    intro x'
    rw [FForm.realize_rename, Function.comp_id, ← Fin.append_assoc]
    exact P.fib x x'
  let emb : Fin d ↪ Fin n := ⟨e, he.injective.of_comp⟩
  have hd := hrank θ (P.isTΓ.rename _ _) c'' x emb ((hreal x).mpr rfl) (fun j hj => he j ?_)
  · have hset : {x' | θ.Realize (Fin.append x' c'') Fin.elim0} = P.fiber x := by
      rw [P.fiber_eq hx]
      exact Set.ext hreal
    rw [hset] at hd
    exact hd
  · refine (Substructure.closure_le.mpr ?_) hj
    rintro z (⟨i, rfl⟩ | hz)
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [c'', Fin.append_left]
        exact D.KΔ_subset_dclKΔ _ (P.mem x i)
      · simp only [c'', Fin.append_right]
        exact D.dclKΔ_mono Set.subset_union_left (hS ⟨i, rfl⟩)
    · exact D.subset_dclKΔ _ (Or.inr hz)

variable (D) in
/-- A set definable over a finite `A0` has a `K`-partition with parameters in `A0` (Lemma 2.18).
Assumes the cited hypotheses of Theorem 2.13. -/
theorem exists_kPartition_of_definable {Tconvex : (convexLanguage L).Theory}
    (hTc : TConvexQE hT Tconvex) (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    {A0 : Set M} (hA0 : A0.Finite) {A : Set (Fin n → M)}
    (hA : letI := D.toLTKStructure; A0.Definable (LTK L) A) :
    ∃ P : D.KPartition A, Set.range P.c ⊆ A0 := by
  let _ := D.toLTKStructure
  obtain ⟨q, c, θ, hc, hθ⟩ := exists_formula_of_definable_finite hA0 hA
  obtain ⟨m, p, φ, hφ, hmem, hdef, huni, hfib⟩ := D.lemma_2_18 hTc hres hval θ c
  exact ⟨⟨m, p, q, c, φ, hφ, hmem, hdef, fun x x' h => by rw [hθ, hθ]; exact huni x x' h, hfib⟩,
    hc⟩

/-- **Rank bound** for a definable set: if `A` is definable over a finite `A0 ⊆ S` and `x ∈ A`
has `d` coordinates independent over `S`, then `d ≤ dim_VF(A)`. Assumes the cited hypotheses of
Theorem 2.13 and `VFDimRankBound`. -/
theorem indep_le_projectionDimension {Tconvex : (convexLanguage L).Theory}
    (hTc : TConvexQE hT Tconvex) (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    (hrank : D.VFDimRankBound) {A0 : Set M} (hA0 : A0.Finite) {A : Set (Fin n → M)}
    (hA : letI := D.toLTKStructure; A0.Definable (LTK L) A) {x : Fin n → M} (hx : x ∈ A)
    {S : Set M} (hS : A0 ⊆ S) {d : ℕ} (e : Fin d → Fin n) (he : D.Indep S (x ∘ e)) :
    d ≤ projectionDimension A := by
  obtain ⟨P, hP⟩ := D.exists_kPartition_of_definable hTc hres hval hA0 hA
  exact (P.indep_le_fiber hrank hx ((hP.trans hS).trans (D.subset_dclKΔ S)) e he).trans
    (projectionDimension_mono fun _ h => h.1)

/-! ### Generic points -/

/-- **Generic points**, from (*): for a finite `S`, a nonempty `A ⊆ VF^n` has a point with
`dim_VF(A)` coordinates independent over `S`. -/
theorem exists_indep (hstar : D.MaxIdealNotInDcl) {S : Set M} (hS : S.Finite)
    {A : Set (Fin n → M)} (hA : A.Nonempty) :
    ∃ x ∈ A, ∃ e : Fin (projectionDimension A) → Fin n, D.Indep S (x ∘ e) := by
  obtain ⟨e, u₀, hu₀⟩ := hasInteriorProjection_projectionDimension hA
  obtain ⟨l, r, hlr, hbox⟩ := exists_box_subset hu₀
  obtain ⟨u, hu, hgen⟩ := D.exists_generic_in_box hstar hS l r hlr
  obtain ⟨x, hxA, hxu⟩ := hbox u hu
  refine ⟨x, hxA, e, ?_⟩
  have hxe : x ∘ e = u := hxu
  rw [hxe]
  exact hgen

/-! ### Spanning sequences -/

/-- A point of a set definable over a finite `A0 ⊆ S` lies in `cl_S` of at most `dim_VF(A)` of its
coordinates: a longest sequence of coordinates independent over `S`. -/
theorem exists_span {Tconvex : (convexLanguage L).Theory}
    (hTc : TConvexQE hT Tconvex) (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    (hrank : D.VFDimRankBound) {A0 : Set M} (hA0 : A0.Finite) {A : Set (Fin n → M)}
    (hA : letI := D.toLTKStructure; A0.Definable (LTK L) A) {x : Fin n → M} (hx : x ∈ A)
    {S : Set M} (hS : A0 ⊆ S) :
    ∃ (d : ℕ) (e : Fin d → Fin n), d ≤ projectionDimension A ∧
      ∀ i, x i ∈ D.dclKΔ (S ∪ Set.range (x ∘ e)) := by
  classical
  let P : ℕ → Prop := fun d => ∃ e : Fin d → Fin n, D.Indep S (x ∘ e)
  have hP0 : P 0 := ⟨Fin.elim0, fun j => j.elim0⟩
  have hbound : ∀ d, P d → d ≤ projectionDimension A := fun d ⟨e, he⟩ =>
    indep_le_projectionDimension hTc hres hval hrank hA0 hA hx hS e he
  let d₀ := Nat.findGreatest P (projectionDimension A)
  obtain ⟨e, he⟩ : P d₀ := Nat.findGreatest_spec (m := 0) (Nat.zero_le _) hP0
  refine ⟨d₀, e, Nat.findGreatest_le _, fun i => ?_⟩
  by_contra hi
  have hP1 : P (d₀ + 1) := ⟨Fin.snoc e i, by rw [Fin.comp_snoc]; exact he.snoc hi⟩
  have h1 := Nat.le_findGreatest (hbound _ hP1) hP1
  omega

/-! ### Definable closure -/

/-- **Definable closure**: if `G ⊆ VF^α × VF^k` is definable over a finite `A0` and `y` is the only
point with `(x, y) ∈ G`, then every coordinate of `y` lies in `dcl_T(K ∪ Δ ∪ A0 ∪ x)`. Assumes the
cited hypotheses of Theorem 2.13 and `VFDimRankBound`. -/
theorem mem_dclKΔ_of_unique {Tconvex : (convexLanguage L).Theory}
    (hTc : TConvexQE hT Tconvex) (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    (hrank : D.VFDimRankBound) {A0 : Set M} (hA0 : A0.Finite) {α : Type*} [Finite α] {k : ℕ}
    {G : Set (α ⊕ Fin k → M)} (hG : letI := D.toLTKStructure; A0.Definable (LTK L) G)
    {x : α → M} {y : Fin k → M} (hy : ∀ y', Sum.elim x y' ∈ G ↔ y' = y) (i : Fin k) :
    y i ∈ D.dclKΔ (A0 ∪ Set.range x) := by
  let _ := D.toLTKStructure
  set A1 : Set M := A0 ∪ Set.range x
  have hA1 : A1.Finite := hA0.union (Set.finite_range x)
  let Y : Set (Fin k → M) := {y' | Sum.elim x y' ∈ G}
  have hY : A1.Definable (LTK L) Y := by
    have hF : A1.DefinableMap (LTK L) (fun y' : Fin k → M => (Sum.elim x y' : α ⊕ Fin k → M)) := by
      rintro (j | j)
      · exact (LTK L).definableFun_const (Fin k) (Or.inr ⟨j, rfl⟩)
      · exact Set.DefinableFun.proj (LTK L)
    exact (hG.mono Set.subset_union_left).preimage_map hF
  have hyY : y ∈ Y := (hy y).mpr rfl
  have hsub : Y.Subsingleton := fun y₁ h₁ y₂ h₂ => ((hy y₁).mp h₁).trans ((hy y₂).mp h₂).symm
  by_contra hi
  have hind : D.Indep A1 (y ∘ fun _ : Fin 1 => i) := by
    intro j hj
    have hIio : (y ∘ fun _ : Fin 1 => i) '' Set.Iio j = ∅ := by
      have hj0 : j = 0 := Subsingleton.elim _ _
      subst hj0
      ext z
      simp only [Set.mem_image, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro a ha
      exact absurd ha (Fin.not_lt_zero a)
    rw [hIio, Set.union_empty] at hj
    exact hi hj
  have h1 := indep_le_projectionDimension hTc hres hval hrank hA1 hY hyY le_rfl _ hind
  rw [projectionDimension_eq_zero_of_subsingleton hsub] at h1
  exact absurd h1 (by norm_num)

end TKVFModel

end PseudoExp.Section2
