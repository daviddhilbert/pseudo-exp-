module

public import PseudoExpSection2.Shoenfield
import all Section2.ConvexLanguage

/-!
# Quantifier elimination gives the extension property

The converse of the Shoenfield test (`Shoenfield`): if `T` eliminates quantifiers, then every
embedding of a substructure `S ≤ N` into a `(max ℵ₀ |N|)⁺`-saturated model `V` extends to an
embedding `N ↪ V` (`hasExtensionProperty_of_eliminatesQuantifiers`).

It is used in the quantifier-elimination core in two places: for `T_convex`, with the cited QE of
van den Dries–Lewenberg (1995, Theorem 3.10), and for `T_exp`, which is epigenous.

The proof uses partial elementary relations between two structures (`PE2`). They are the
two-structure analogue of generalized Euler's `SaturatedExtension.PE`, and the proof reuses its
`chain_bound`. Zorn's lemma gives a maximal partial elementary relation extending the graph of
`σ`. Saturation shows that its domain is all of `N`, and it is then the graph of an embedding.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 Cardinal

universe u

variable {L : Language.{u, u}} {N V : Type u} [L.Structure N] [L.Structure V]

/-- A relation between `N` and `V` all of whose finite tuples of pairs are elementary. -/
@[expose] def PE2 (R : Set (N × V)) : Prop :=
  ∀ {n : ℕ} (φ : L.Formula (Fin n)) (x : Fin n → N × V), (∀ i, x i ∈ R) →
    (φ.Realize (Prod.fst ∘ x) ↔ φ.Realize (Prod.snd ∘ x))

theorem PE2.mono {R S : Set (N × V)} (h : PE2 (L := L) S) (hRS : R ⊆ S) : PE2 (L := L) R :=
  fun φ x hx => h φ x (fun i => hRS (hx i))

theorem PE2.functional {R : Set (N × V)} (h : PE2 (L := L) R) {a : N} {b b' : V}
    (hb : (a, b) ∈ R) (hb' : (a, b') ∈ R) : b = b' := by
  have h' := h (n := 2) ((Term.var 0).equal (Term.var 1)) ![(a, b), (a, b')]
    (by intro i; fin_cases i <;> assumption)
  simp only [Formula.realize_equal, Term.realize_var] at h'
  exact h'.mp rfl

theorem PE2.injective {R : Set (N × V)} (h : PE2 (L := L) R) {a a' : N} {b : V}
    (ha : (a, b) ∈ R) (ha' : (a', b) ∈ R) : a = a' := by
  have h' := h (n := 2) ((Term.var 0).equal (Term.var 1)) ![(a, b), (a', b)]
    (by intro i; fin_cases i <;> assumption)
  simp only [Formula.realize_equal, Term.realize_var] at h'
  exact h'.mpr rfl

/-- Formulas with parameters indexed by the relation itself. -/
theorem PE2.formula {R : Set (N × V)} (h : PE2 (L := L) R) (ψ : L.Formula R) :
    ψ.Realize (fun r => r.1.1) ↔ ψ.Realize (fun r => r.1.2) := by
  classical
  let s := BoundedFormula.freeVarFinset ψ
  let e := s.equivFin
  let ψ' : L.Formula (Fin s.card) := BoundedFormula.restrictFreeVar ψ (fun r => e r)
  let x : Fin s.card → N × V := fun k => (e.symm k).1.1
  have hx : ∀ k, x k ∈ R := fun k => (e.symm k).1.2
  have h₁ : ψ'.Realize (Prod.fst ∘ x) ↔ ψ.Realize (fun r => r.1.1) :=
    BoundedFormula.realize_restrictFreeVar _ (fun r => by simp [x])
  have h₂ : ψ'.Realize (Prod.snd ∘ x) ↔ ψ.Realize (fun r => r.1.2) :=
    BoundedFormula.realize_restrictFreeVar _ (fun r => by simp [x])
  exact h₁.symm.trans ((h ψ' x hx).trans h₂)

/-- The union of a chain of partial elementary relations is partial elementary. -/
theorem PE2.sUnion {c : Set (Set (N × V))} (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty)
    (hpe : ∀ R ∈ c, PE2 (L := L) R) : PE2 (L := L) (⋃₀ c) := by
  intro n φ x hx
  obtain ⟨R₀, hR₀⟩ := hne
  choose R hR hxR using fun i => Set.mem_sUnion.mp (hx i)
  obtain ⟨m, hm, -, hRm⟩ := SaturatedExtension.chain_bound (β := Set (N × V)) hc R₀ hR₀ R hR
  exact hpe m hm φ x (fun i => hRm i (hxR i))

/-- One saturation step: a partial elementary relation of size below `κ` extends to any new
point of `N`. -/
theorem PE2.extend {κ : Cardinal.{u}} (hsat : SaturatedExtension.IsSat (L := L) V κ)
    {R : Set (N × V)} (h : PE2 (L := L) R) (hR : Cardinal.mk R < κ) (a : N) :
    ∃ c : V, PE2 (L := L) (insert (a, c) R) := by
  classical
  let p : Set (L.BoundedFormula R 1) := {ψ | ψ.Realize (fun r => r.1.1) ![a]}
  have hfin : SaturatedExtension.FinSat (L := L) (fun r : R => r.1.2) p := by
    intro l hl
    let χ : L.BoundedFormula R 1 := l.foldr (· ⊓ ·) ⊤
    have hχ : ∀ {M : Type u} [L.Structure M] (v : R → M) (y : Fin 1 → M),
        χ.Realize v y ↔ ∀ φ ∈ l, φ.Realize v y := by
      intro M _ v y
      simp only [χ]
      induction l with
      | nil => simp
      | cons φ l ih => simp [List.foldr_cons, BoundedFormula.realize_inf]
    have hN : Formula.Realize (BoundedFormula.ex χ) (fun r : R => r.1.1) := by
      rw [Formula.Realize, BoundedFormula.realize_ex]
      refine ⟨a, ?_⟩
      have : χ.Realize (fun r => r.1.1) ![a] := (hχ _ _).mpr (fun φ hφ => hl φ hφ)
      convert this using 2
      funext i
      fin_cases i
      rfl
    have hV := (h.formula _).mp hN
    rw [Formula.Realize, BoundedFormula.realize_ex] at hV
    obtain ⟨c, hc⟩ := hV
    refine ⟨![c], fun φ hφ => ?_⟩
    have : χ.Realize (fun r => r.1.2) ![c] := by
      convert hc using 2
      funext i
      fin_cases i
      rfl
    exact (hχ _ _).mp this φ hφ
  obtain ⟨y, hy⟩ := hsat R (fun r => r.1.2) hR p hfin
  refine ⟨y 0, ?_⟩
  intro n φ x hx
  let g : Fin n → R ⊕ Fin 1 := fun i => if hi : x i ∈ R then Sum.inl ⟨x i, hi⟩ else Sum.inr 0
  let ψ : L.BoundedFormula R 1 := BoundedFormula.relabel g φ
  have hfst : ∀ i, (Sum.elim (fun r : R => r.1.1) (![a] ∘ Fin.castAdd 0) ∘ g) i = (x i).1 := by
    intro i
    simp only [Function.comp_apply, g]
    split_ifs with hi
    · rfl
    · have : x i = (a, y 0) := by
        rcases hx i with h' | h'
        · exact h'
        · exact absurd h' hi
      rw [this]
      rfl
  have hsnd : ∀ i, (Sum.elim (fun r : R => r.1.2) (y ∘ Fin.castAdd 0) ∘ g) i = (x i).2 := by
    intro i
    simp only [Function.comp_apply, g]
    split_ifs with hi
    · rfl
    · have : x i = (a, y 0) := by
        rcases hx i with h' | h'
        · exact h'
        · exact absurd h' hi
      rw [this]
      rfl
  have hN : ψ.Realize (fun r => r.1.1) ![a] ↔ φ.Realize (Prod.fst ∘ x) := by
    simp only [ψ, BoundedFormula.realize_relabel]
    rw [show (Sum.elim (fun r : R => r.1.1) (![a] ∘ Fin.castAdd 0) ∘ g) = Prod.fst ∘ x from
      funext hfst]
    exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))
  have hV : ψ.Realize (fun r => r.1.2) y ↔ φ.Realize (Prod.snd ∘ x) := by
    simp only [ψ, BoundedFormula.realize_relabel]
    rw [show (Sum.elim (fun r : R => r.1.2) (y ∘ Fin.castAdd 0) ∘ g) = Prod.snd ∘ x from
      funext hsnd]
    exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))
  constructor
  · intro hφ
    exact hV.mp (hy ψ (hN.mpr hφ))
  · intro hφ
    by_contra hnot
    have hneg : ψ.not ∈ p := by
      show (ψ.not).Realize (fun r => r.1.1) ![a]
      rw [BoundedFormula.realize_not]
      exact fun h' => hnot (hN.mp h')
    exact (BoundedFormula.realize_not.mp (hy _ hneg)) (hV.mpr hφ)

variable {T : L.Theory}

/-- Quantifier elimination gives the extension property: embeddings of substructures into
sufficiently saturated models extend. -/
theorem hasExtensionProperty_of_eliminatesQuantifiers (hqe : EliminatesQuantifiers T) :
    HasExtensionProperty T := by
  intro N V _ _ _ _ _ _ hsat S σ
  classical
  let G : Set (N × V) := Set.range fun s : S => ((s : N), σ s)
  have hG : PE2 (L := L) G := by
    intro n φ x hx
    choose s hs using hx
    have e₁ : Prod.fst ∘ x = S.subtype ∘ s := funext fun i => by
      rw [Function.comp_apply, ← hs i]; rfl
    have e₂ : Prod.snd ∘ x = σ ∘ s := funext fun i => by
      rw [Function.comp_apply, ← hs i]
      rfl
    rw [e₁, e₂]
    exact partialElementaryOfQE hqe S.subtype σ φ s
  let P : Set (Set (N × V)) := {R | PE2 (L := L) R ∧ G ⊆ R}
  obtain ⟨R, hGR, hmax⟩ := zorn_subset_nonempty P (fun c hcP hc hne =>
    ⟨⋃₀ c, ⟨PE2.sUnion hc hne (fun R hR => (hcP hR).1),
      fun g hg => by obtain ⟨R₀, hR₀⟩ := hne; exact Set.mem_sUnion.mpr ⟨R₀, hR₀, (hcP hR₀).2 hg⟩⟩,
      fun R hR => Set.subset_sUnion_of_mem hR⟩) G ⟨hG, subset_rfl⟩
  have hRP : PE2 (L := L) R := hmax.prop.1
  -- the domain of `R` is all of `N`
  have hcard : Cardinal.mk R < Order.succ (max ℵ₀ (Cardinal.mk N)) := by
    have hinj : Function.Injective (fun r : R => r.1.1) := by
      intro r r' hrr
      apply Subtype.ext
      have hb : r.1.2 = r'.1.2 := hRP.functional (a := r.1.1) (by simp)
        (by rw [show r.1.1 = r'.1.1 from hrr]; simp)
      exact Prod.ext hrr hb
    exact lt_of_le_of_lt (Cardinal.mk_le_of_injective hinj)
      (lt_of_le_of_lt (le_max_right _ _) (Order.lt_succ_of_not_isMax (not_isMax _)))
  have htot : ∀ a : N, ∃ b, (a, b) ∈ R := by
    intro a
    by_contra hnone
    simp only [not_exists] at hnone
    obtain ⟨c, hc⟩ := hRP.extend hsat hcard a
    have hle : R ⊆ insert (a, c) R := Set.subset_insert _ _
    have hin : insert (a, c) R ∈ P := ⟨hc, hGR.trans hle⟩
    have := hmax.eq_of_subset hin hle
    exact hnone c (this ▸ Set.mem_insert _ _)
  choose τ hτ using htot
  have hcomp : ∀ {n : ℕ} (x : Fin n → N), ∀ i, (fun i => (x i, τ (x i))) i ∈ R := fun x i => hτ _
  refine ⟨⟨⟨τ, fun a a' h => hRP.injective (hτ a) (h ▸ hτ a')⟩, ?_, ?_⟩, ?_⟩
  · intro n f x
    have h' := hRP (n := n + 1) (Term.equal (Term.func f fun i => Term.var (Fin.castSucc i))
      (Term.var (Fin.last n))) (Fin.snoc (fun i => (x i, τ (x i))) (funMap f x, τ (funMap f x)))
      (fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last]; exact hτ _
        · simp only [Fin.snoc_castSucc]; exact hτ _)
    simp only [Formula.realize_equal, Term.realize_func, Term.realize_var, Function.comp_apply,
      Fin.snoc_castSucc, Fin.snoc_last] at h'
    exact (h'.mp trivial).symm
  · intro n r x
    have h' := hRP (n := n) (Relations.formula r fun i => Term.var i) (fun i => (x i, τ (x i)))
      (hcomp x)
    simp only [Formula.realize_rel, Term.realize_var] at h'
    exact h'.symm
  · intro s
    exact hRP.functional (hτ s) (hGR ⟨s, rfl⟩)

end PseudoExp.Section2
