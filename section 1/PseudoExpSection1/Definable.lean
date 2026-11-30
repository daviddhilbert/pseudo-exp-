module

public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.Basic.Finite.Sum

/-!
# S5: definable sets over an elementary substructure

For an elementary embedding `j : M ↪ₑ[L] N`, the sets of tuples of `N` definable with parameters
from the image `j(M)` correspond to the sets of tuples of `M` definable in `M`. The definable
bijections correspond as well. This is what makes Section 4's `VF_*`, read in a saturated
extension `𝕌` of `𝕄 = ℝ((t^ℝ))` over the base `S = 𝕄`, the category of definable sets of
`ℝ((t^ℝ))` (decision S5).

* `definable_preimage`: `j⁻¹(A) = {x | j ∘ x ∈ A}` is definable in `M` when `A` is definable over
  `j(M)`;
* `exists_definable_preimage_eq`: every definable set of `M` is some `j⁻¹(A)`;
* `eq_of_preimage_eq`: `A` is determined by `j⁻¹(A)`;
* `exists_restrict_of_graph`: a function with graph definable over `j(M)` maps `j(M)`-tuples to
  `j(M)`-tuples, through a function `f₀` with definable graph in `M`;
* `bijOn_iff_restrict`: such a function is a bijection between `j(M)`-definable sets exactly when
  `f₀` is a bijection between their preimages.
-/

@[expose] public section

noncomputable section

namespace PseudoExp.Section1

open FirstOrder FirstOrder.Language

variable {L : Language} {M N : Type*} [L.Structure M] [L.Structure N] (j : M ↪ₑ[L] N)

/-- The inverse of `j` on its image. -/
def jInv (p : Set.range j) : M := (Equiv.ofInjective j j.injective).symm p

theorem j_jInv (p : Set.range j) : j (jInv j p) = p := by
  have := (Equiv.ofInjective j j.injective).apply_symm_apply p
  exact congrArg Subtype.val this

theorem jInv_j (m : M) : jInv j ⟨j m, m, rfl⟩ = m :=
  (Equiv.ofInjective j j.injective).symm_apply_apply m

/-- Realizing a formula with parameters from `j(M)` at `j`-images is realizing it in `M`. -/
theorem realize_pull {γ : Type*} (θ : L.Formula (Set.range j ⊕ γ)) (x : γ → M) :
    θ.Realize (Sum.elim (Subtype.val : Set.range j → N) (j ∘ x)) ↔
      θ.Realize (Sum.elim (jInv j) x) := by
  have h := j.map_formula θ (Sum.elim (jInv j) x)
  have heq : (j ∘ Sum.elim (jInv j) x) = Sum.elim (Subtype.val : Set.range j → N) (j ∘ x) := by
    funext s; cases s with
    | inl p => exact j_jInv j p
    | inr a => rfl
  rw [heq] at h
  exact h

/-- **Universal statements over `j(M)` transfer.** -/
theorem forall_iff_pull {γ : Type*} [Finite γ] (θ : L.Formula (Set.range j ⊕ γ)) :
    (∀ v : γ → N, θ.Realize (Sum.elim Subtype.val v)) ↔
      ∀ x : γ → M, θ.Realize (Sum.elim (jInv j) x) := by
  have hN : (Formula.iAlls γ θ).Realize (Subtype.val : Set.range j → N) ↔
      ∀ v : γ → N, θ.Realize (Sum.elim Subtype.val v) := Formula.realize_iAlls
  have hM : (Formula.iAlls γ θ).Realize (jInv j) ↔
      ∀ x : γ → M, θ.Realize (Sum.elim (jInv j) x) := Formula.realize_iAlls
  have hj := j.map_formula (Formula.iAlls γ θ) (jInv j)
  have heq : (j ∘ jInv j) = (Subtype.val : Set.range j → N) := funext (j_jInv j)
  rw [heq] at hj
  rw [← hN, ← hM, hj]

/-- **Existential statements over `j(M)` transfer.** -/
theorem exists_iff_pull {γ : Type*} [Finite γ] (θ : L.Formula (Set.range j ⊕ γ)) :
    (∃ v : γ → N, θ.Realize (Sum.elim Subtype.val v)) ↔
      ∃ x : γ → M, θ.Realize (Sum.elim (jInv j) x) := by
  have hN : (Formula.iExs γ θ).Realize (Subtype.val : Set.range j → N) ↔
      ∃ v : γ → N, θ.Realize (Sum.elim Subtype.val v) := Formula.realize_iExs
  have hM : (Formula.iExs γ θ).Realize (jInv j) ↔
      ∃ x : γ → M, θ.Realize (Sum.elim (jInv j) x) := Formula.realize_iExs
  have hj := j.map_formula (Formula.iExs γ θ) (jInv j)
  have heq : (j ∘ jInv j) = (Subtype.val : Set.range j → N) := funext (j_jInv j)
  rw [heq] at hj
  rw [← hN, ← hM, hj]

/-- The preimage `j⁻¹(A) = {x | j ∘ x ∈ A}`. -/
def jPre {α : Type*} (A : Set (α → N)) : Set (α → M) := {x | j ∘ x ∈ A}

/-- A formula with parameters from `j(M)`, read with parameters from `M`. -/
def pullFormula {α : Type*} (φ : L.Formula (Set.range j ⊕ α)) :
    L.Formula ((Set.univ : Set M) ⊕ α) :=
  φ.relabel (Sum.map (fun p => ⟨jInv j p, trivial⟩) id)

theorem realize_pullFormula {α : Type*} (φ : L.Formula (Set.range j ⊕ α)) (x : α → M) :
    (pullFormula j φ).Realize (Sum.elim Subtype.val x) ↔ φ.Realize (Sum.elim (jInv j) x) := by
  rw [pullFormula, Formula.realize_relabel]
  congr! 1
  funext s; cases s <;> rfl

/-- **S5 (sets).** `j⁻¹(A)` is definable in `M` when `A` is definable over `j(M)`. -/
theorem definable_preimage {α : Type*} {A : Set (α → N)} (hA : (Set.range j).Definable L A) :
    (Set.univ : Set M).Definable L (jPre j A) := by
  obtain ⟨φ, rfl⟩ := Set.definable_iff_exists_formula_sum.mp hA
  refine Set.definable_iff_exists_formula_sum.mpr ⟨pullFormula j φ, ?_⟩
  ext x
  simp only [jPre, Set.mem_ofPred_eq]
  rw [realize_pullFormula, ← realize_pull]

/-- **S5 (sets).** Every definable set of `M` is `j⁻¹(A)` for some `A` definable over `j(M)`. -/
theorem exists_definable_preimage_eq {α : Type*} {B : Set (α → M)}
    (hB : (Set.univ : Set M).Definable L B) :
    ∃ A : Set (α → N), (Set.range j).Definable L A ∧ jPre j A = B := by
  obtain ⟨ψ, rfl⟩ := Set.definable_iff_exists_formula_sum.mp hB
  let χ : L.Formula (Set.range j ⊕ α) := ψ.relabel (Sum.map (fun m => ⟨j m.1, m.1, rfl⟩) id)
  refine ⟨{v | χ.Realize (Sum.elim Subtype.val v)}, Set.definable_iff_exists_formula_sum.mpr
    ⟨χ, rfl⟩, ?_⟩
  ext x
  simp only [jPre, Set.mem_ofPred_eq]
  rw [realize_pull]
  simp only [χ, Formula.realize_relabel]
  congr! 1
  funext s; cases s with
  | inl m => exact jInv_j j m.1
  | inr a => rfl

/-- **S5 (sets).** A set definable over `j(M)` is determined by its preimage. -/
theorem eq_of_preimage_eq {α : Type*} [Finite α] {A A' : Set (α → N)}
    (hA : (Set.range j).Definable L A) (hA' : (Set.range j).Definable L A')
    (h : jPre j A = jPre j A') : A = A' := by
  obtain ⟨φ, rfl⟩ := Set.definable_iff_exists_formula_sum.mp hA
  obtain ⟨φ', rfl⟩ := Set.definable_iff_exists_formula_sum.mp hA'
  have key := (forall_iff_pull j (φ.iff φ')).mpr (fun x => by
    rw [Formula.realize_iff, ← realize_pull, ← realize_pull]
    have := congrArg (fun s => x ∈ s) h
    simpa [jPre] using this)
  ext v
  have := key v
  rw [Formula.realize_iff] at this
  exact this

/-- The graph `{(x, y) | y = f x}` of a function, as a set of tuples on `α ⊕ β`. -/
def graphSet {α β : Type*} {X : Type*} (f : (α → X) → (β → X)) : Set (α ⊕ β → X) :=
  {v | v ∘ Sum.inr = f (v ∘ Sum.inl)}

/-- **S5 (functions).** A function whose graph is definable over `j(M)` maps `j`-images of tuples
to `j`-images of tuples, through a function `f₀` on `M` whose graph is the preimage of the graph,
hence definable in `M`. -/
theorem exists_restrict_of_graph {α β : Type*} [Finite α] [Finite β] (f : (α → N) → (β → N))
    (hf : (Set.range j).Definable L (graphSet f)) :
    ∃ f₀ : (α → M) → (β → M), (∀ x, j ∘ f₀ x = f (j ∘ x)) ∧
      (Set.univ : Set M).Definable L (graphSet f₀) := by
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hf
  -- for each `x`, some `y` with `(x, y)` in the graph: transfer `∃ y, φ(x, y)` with `x` as
  -- parameters
  have hex : ∀ x : α → M, ∃ y : β → M, j ∘ Sum.elim x y ∈ graphSet f := by
    intro x
    -- `θ(y) := φ(x, y)`, with the parameters `j ∘ x` adjoined to `j(M)`
    let θ : L.Formula (Set.range j ⊕ β) :=
      φ.relabel (Sum.elim (fun p => Sum.inl p) (Sum.elim (fun a => Sum.inl ⟨j (x a), x a, rfl⟩)
        Sum.inr))
    have hθ : ∀ w : β → N, θ.Realize (Sum.elim Subtype.val w) ↔
        Sum.elim (j ∘ x) w ∈ graphSet f := by
      intro w
      rw [hφ]
      simp only [θ, Formula.realize_relabel, Set.mem_ofPred_eq]
      congr! 1
      funext s; rcases s with p | a | b <;> rfl
    have hθM : ∀ y : β → M, θ.Realize (Sum.elim (jInv j) y) ↔ j ∘ Sum.elim x y ∈ graphSet f := by
      intro y
      rw [← realize_pull, hθ]
      have : Sum.elim (j ∘ x) (j ∘ y) = j ∘ Sum.elim x y := by
        funext s; cases s <;> rfl
      rw [this]
    obtain ⟨y, hy⟩ := (exists_iff_pull j θ).mp ⟨f (j ∘ x), (hθ _).mpr (by
      simp [graphSet, Function.comp_def])⟩
    exact ⟨y, (hθM y).mp hy⟩
  choose f₀ hf₀ using hex
  have hf₀' : ∀ x, j ∘ f₀ x = f (j ∘ x) := fun x => by
    have := hf₀ x
    simp only [graphSet, Set.mem_ofPred_eq] at this
    simpa [Function.comp_def] using this
  refine ⟨f₀, hf₀', ?_⟩
  have hpre : graphSet f₀ = jPre j (graphSet f) := by
    ext w
    simp only [graphSet, jPre, Set.mem_ofPred_eq]
    constructor
    · intro hw
      rw [show (j ∘ w) ∘ Sum.inr = j ∘ (w ∘ Sum.inr) from rfl, hw, hf₀']
      rfl
    · intro hw
      have h1 : j ∘ (w ∘ Sum.inr) = j ∘ f₀ (w ∘ Sum.inl) := by
        rw [hf₀']; exact hw
      funext b
      exact j.injective (congrFun h1 b)
  rw [hpre]
  exact definable_preimage j hf

theorem mem_graphSet_iff {α β : Type*} (f : (α → N) → (β → N)) (f₀ : (α → M) → (β → M))
    (hf₀ : ∀ x, j ∘ f₀ x = f (j ∘ x)) (w : α ⊕ β → M) :
    j ∘ w ∈ graphSet f ↔ w ∈ graphSet f₀ := by
  simp only [graphSet, Set.mem_ofPred_eq]
  constructor
  · intro h
    funext b
    have := congrFun (h.trans (hf₀ (w ∘ Sum.inl)).symm) b
    exact j.injective this
  · intro h
    rw [show (j ∘ w) ∘ Sum.inr = j ∘ (w ∘ Sum.inr) from rfl, h, hf₀]
    rfl

/-- **S5 (bijections).** For a function `f` with graph definable over `j(M)` and sets `A`, `A'`
definable over `j(M)`, `f` is a bijection `A → A'` exactly when its restriction `f₀` is a bijection
`j⁻¹(A) → j⁻¹(A')`. -/
theorem bijOn_iff_restrict {α β : Type*} [Finite α] [Finite β] (f : (α → N) → (β → N))
    (f₀ : (α → M) → (β → M)) (hf₀ : ∀ x, j ∘ f₀ x = f (j ∘ x))
    (hf : (Set.range j).Definable L (graphSet f)) {A : Set (α → N)} {A' : Set (β → N)}
    (hA : (Set.range j).Definable L A) (hA' : (Set.range j).Definable L A') :
    Set.BijOn f A A' ↔ Set.BijOn f₀ (jPre j A) (jPre j A') := by
  obtain ⟨φA, hφA⟩ := Set.definable_iff_exists_formula_sum.mp hA
  obtain ⟨φA', hφA'⟩ := Set.definable_iff_exists_formula_sum.mp hA'
  obtain ⟨φG, hφG⟩ := Set.definable_iff_exists_formula_sum.mp hf
  have mA : ∀ v : α → N, v ∈ A ↔ φA.Realize (Sum.elim Subtype.val v) := fun v => by
    rw [hφA]; rfl
  have mA' : ∀ v : β → N, v ∈ A' ↔ φA'.Realize (Sum.elim Subtype.val v) := fun v => by
    rw [hφA']; rfl
  have mG : ∀ v : α ⊕ β → N, v ∈ graphSet f ↔ φG.Realize (Sum.elim Subtype.val v) := fun v => by
    rw [hφG]; rfl
  have gr : ∀ (x : α → M) (y : β → M), f₀ x = y ↔ Sum.elim (j ∘ x) (j ∘ y) ∈ graphSet f := by
    intro x y
    rw [show Sum.elim (j ∘ x) (j ∘ y) = j ∘ Sum.elim x y by funext s; cases s <;> rfl,
      mem_graphSet_iff j f f₀ hf₀]
    simp [graphSet, eq_comm]
  have grj : ∀ (x : α → M) (y : β → M), f₀ x = y ↔ j ∘ Sum.elim x y ∈ graphSet f := by
    intro x y
    rw [mem_graphSet_iff j f f₀ hf₀]
    simp [graphSet, eq_comm]
  -- MapsTo
  let θ1 : L.Formula (Set.range j ⊕ (α ⊕ β)) :=
    ((φA.relabel (Sum.map id Sum.inl : Set.range j ⊕ α → Set.range j ⊕ (α ⊕ β))) ⊓ φG).imp
      (φA'.relabel (Sum.map id Sum.inr : Set.range j ⊕ β → Set.range j ⊕ (α ⊕ β)))
  have r1 : ∀ (P : Set.range j → N) (v : α ⊕ β → N), θ1.Realize (Sum.elim P v) ↔
      (φA.Realize (Sum.elim P (v ∘ Sum.inl)) ∧ φG.Realize (Sum.elim P v) →
        φA'.Realize (Sum.elim P (v ∘ Sum.inr))) := fun P v => by
    simp only [θ1, Formula.realize_imp, Formula.realize_inf, Formula.realize_relabel]
    have e1 : Sum.elim P v ∘ Sum.map id Sum.inl = Sum.elim P (v ∘ Sum.inl) := by
      funext s; cases s <;> rfl
    have e2 : Sum.elim P v ∘ Sum.map id Sum.inr = Sum.elim P (v ∘ Sum.inr) := by
      funext s; cases s <;> rfl
    rw [e1, e2]
  have maps : Set.MapsTo f A A' ↔ Set.MapsTo f₀ (jPre j A) (jPre j A') := by
    have hN : Set.MapsTo f A A' ↔ ∀ v : α ⊕ β → N, θ1.Realize (Sum.elim Subtype.val v) := by
      simp only [r1, ← mA, ← mA', ← mG]
      constructor
      · intro h v ⟨hv, hg⟩
        simp only [graphSet, Set.mem_ofPred_eq] at hg
        rw [hg]; exact h hv
      · intro h x hx
        have := h (Sum.elim x (f x)) ⟨hx, by simp [graphSet]⟩
        simpa using this
    have hM : Set.MapsTo f₀ (jPre j A) (jPre j A') ↔
        ∀ w : α ⊕ β → M, θ1.Realize (Sum.elim (jInv j) w) := by
      simp only [← realize_pull, r1, ← mA, ← mA', ← mG]
      constructor
      · intro h w ⟨hw, hg⟩
        rw [mem_graphSet_iff j f f₀ hf₀] at hg
        simp only [graphSet, Set.mem_ofPred_eq] at hg
        have := h hw
        simp only [jPre, Set.mem_ofPred_eq] at this
        rw [show (j ∘ w) ∘ Sum.inr = j ∘ (w ∘ Sum.inr) from rfl, hg]
        exact this
      · intro h x hx
        have := h (Sum.elim x (f₀ x)) ⟨hx, by
          rw [mem_graphSet_iff j f f₀ hf₀]; simp [graphSet]⟩
        simpa [jPre, Function.comp_def] using this
    rw [hN, hM, forall_iff_pull]
  -- InjOn
  let eqF : L.Formula (Set.range j ⊕ (α ⊕ α ⊕ β)) :=
    Formula.iInf (fun a : α =>
      Term.equal (Term.var (Sum.inr (Sum.inl a))) (Term.var (Sum.inr (Sum.inr (Sum.inl a)))))
  let θ2 : L.Formula (Set.range j ⊕ (α ⊕ α ⊕ β)) :=
    ((((φA.relabel (Sum.map id Sum.inl : Set.range j ⊕ α → Set.range j ⊕ (α ⊕ α ⊕ β))) ⊓
      (φA.relabel (Sum.map id (Sum.inr ∘ Sum.inl) :
        Set.range j ⊕ α → Set.range j ⊕ (α ⊕ α ⊕ β)))) ⊓
      (φG.relabel (Sum.map id (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) :
        Set.range j ⊕ (α ⊕ β) → Set.range j ⊕ (α ⊕ α ⊕ β)))) ⊓
      (φG.relabel (Sum.map id (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)) :
        Set.range j ⊕ (α ⊕ β) → Set.range j ⊕ (α ⊕ α ⊕ β)))).imp eqF
  have r2 : ∀ (P : Set.range j → N) (v : α ⊕ α ⊕ β → N), θ2.Realize (Sum.elim P v) ↔
      (φA.Realize (Sum.elim P (v ∘ Sum.inl)) ∧ φA.Realize (Sum.elim P (v ∘ Sum.inr ∘ Sum.inl)) ∧
        φG.Realize (Sum.elim P (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr ∘ Sum.inr))) ∧
        φG.Realize (Sum.elim P (Sum.elim (v ∘ Sum.inr ∘ Sum.inl) (v ∘ Sum.inr ∘ Sum.inr))) →
        v ∘ Sum.inl = v ∘ Sum.inr ∘ Sum.inl) := fun P v => by
    simp only [θ2, eqF, Formula.realize_imp, Formula.realize_inf, Formula.realize_relabel]
    rw [Formula.realize_iInf]
    have e1 : Sum.elim P v ∘ Sum.map id Sum.inl = Sum.elim P (v ∘ Sum.inl) := by
      funext s; cases s <;> rfl
    have e2 : Sum.elim P v ∘ Sum.map id (Sum.inr ∘ Sum.inl) =
        Sum.elim P (v ∘ Sum.inr ∘ Sum.inl) := by funext s; cases s <;> rfl
    have e3 : Sum.elim P v ∘ Sum.map id (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) =
        Sum.elim P (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr ∘ Sum.inr)) := by
      funext s; rcases s with p | a | b <;> rfl
    have e4 : Sum.elim P v ∘ Sum.map id (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)) =
        Sum.elim P (Sum.elim (v ∘ Sum.inr ∘ Sum.inl) (v ∘ Sum.inr ∘ Sum.inr)) := by
      funext s; rcases s with p | a | b <;> rfl
    rw [e1, e2, e3, e4]
    simp only [Formula.realize_equal, Term.realize_var, and_assoc]
    constructor
    · intro h hh; funext a; have := h hh a; simpa using this
    · intro h hh a; have := congrFun (h hh) a; simpa using this
  have inj : Set.InjOn f A ↔ Set.InjOn f₀ (jPre j A) := by
    have hN : Set.InjOn f A ↔ ∀ v : α ⊕ α ⊕ β → N, θ2.Realize (Sum.elim Subtype.val v) := by
      simp only [r2, ← mA, ← mG]
      constructor
      · rintro h v ⟨h1, h2, h3, h4⟩
        simp only [graphSet, Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr] at h3 h4
        exact h h1 h2 (h3.symm.trans h4)
      · intro h x hx x' hx' hxx
        have := h (Sum.elim x (Sum.elim x' (f x))) ⟨hx, hx', by simp [graphSet, Function.comp_def],
          by simp [graphSet, hxx, Function.comp_def]⟩
        simpa [Function.comp_def] using this
    have hM : Set.InjOn f₀ (jPre j A) ↔
        ∀ w : α ⊕ α ⊕ β → M, θ2.Realize (Sum.elim (jInv j) w) := by
      simp only [← realize_pull, r2, ← mA, ← mG]
      constructor
      · rintro h w ⟨h1, h2, h3, h4⟩
        have g3 := (gr _ _).mpr (by simpa [Function.comp_def] using h3)
        have g4 := (gr _ _).mpr (by simpa [Function.comp_def] using h4)
        have := h h1 h2 (g3.trans g4.symm)
        exact congrArg (fun z => j ∘ z) this
      · intro h x hx x' hx' hxx
        have := h (Sum.elim x (Sum.elim x' (f₀ x))) ⟨hx, hx',
          by have := (gr x (f₀ x)).mp rfl; simpa [Function.comp_def] using this,
          by have := (gr x' (f₀ x)).mp hxx.symm; simpa [Function.comp_def] using this⟩
        funext a
        exact j.injective (by simpa using congrFun this a)
    rw [hN, hM, forall_iff_pull]
  -- SurjOn
  let inner : L.Formula ((Set.range j ⊕ β) ⊕ α) :=
    (φA.relabel (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr :
        Set.range j ⊕ α → (Set.range j ⊕ β) ⊕ α)) ⊓
      (φG.relabel (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)) :
        Set.range j ⊕ (α ⊕ β) → (Set.range j ⊕ β) ⊕ α))
  let θ3 : L.Formula (Set.range j ⊕ β) := φA'.imp (Formula.iExs α inner)
  have r3 : ∀ (P : Set.range j → N) (w : β → N), θ3.Realize (Sum.elim P w) ↔
      (φA'.Realize (Sum.elim P w) → ∃ v : α → N, φA.Realize (Sum.elim P v) ∧
        φG.Realize (Sum.elim P (Sum.elim v w))) := fun P w => by
    simp only [θ3, inner, Formula.realize_imp, Formula.realize_iExs, Formula.realize_inf,
      Formula.realize_relabel]
    have e1 : ∀ v : α → N, Sum.elim (Sum.elim P w) v ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr =
        Sum.elim P v := fun v => by funext s; cases s <;> rfl
    have e2 : ∀ v : α → N, Sum.elim (Sum.elim P w) v ∘
        Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)) =
        Sum.elim P (Sum.elim v w) := fun v => by funext s; rcases s with p | a | b <;> rfl
    simp only [e1, e2]
  have r3M : ∀ (P : Set.range j → M) (w : β → M), θ3.Realize (Sum.elim P w) ↔
      (φA'.Realize (Sum.elim P w) → ∃ v : α → M, φA.Realize (Sum.elim P v) ∧
        φG.Realize (Sum.elim P (Sum.elim v w))) := fun P w => by
    simp only [θ3, inner, Formula.realize_imp, Formula.realize_iExs, Formula.realize_inf,
      Formula.realize_relabel]
    have e1 : ∀ v : α → M, Sum.elim (Sum.elim P w) v ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr =
        Sum.elim P v := fun v => by funext s; cases s <;> rfl
    have e2 : ∀ v : α → M, Sum.elim (Sum.elim P w) v ∘
        Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)) =
        Sum.elim P (Sum.elim v w) := fun v => by funext s; rcases s with p | a | b <;> rfl
    simp only [e1, e2]
  have surj : Set.SurjOn f A A' ↔ Set.SurjOn f₀ (jPre j A) (jPre j A') := by
    have hN : Set.SurjOn f A A' ↔ ∀ w : β → N, θ3.Realize (Sum.elim Subtype.val w) := by
      simp only [r3, ← mA, ← mA', ← mG]
      constructor
      · intro h w hw
        obtain ⟨v, hv, rfl⟩ := h hw
        exact ⟨v, hv, by simp [graphSet]⟩
      · intro h w hw
        obtain ⟨v, hv, hg⟩ := h w hw
        exact ⟨v, hv, by simpa [graphSet] using hg.symm⟩
    have hM : Set.SurjOn f₀ (jPre j A) (jPre j A') ↔
        ∀ y : β → M, θ3.Realize (Sum.elim (jInv j) y) := by
      simp only [r3M, ← realize_pull, ← mA, ← mA', ← mG]
      constructor
      · intro h y hy
        obtain ⟨x, hx, rfl⟩ := h hy
        exact ⟨x, hx, (grj x (f₀ x)).mp rfl⟩
      · intro h y hy
        obtain ⟨x, hx, hg⟩ := h y hy
        exact ⟨x, hx, (grj x y).mpr hg⟩
    rw [hN, hM, forall_iff_pull]
  exact ⟨fun hb => ⟨maps.mp hb.1, inj.mp hb.2.1, surj.mp hb.2.2⟩,
    fun hb => ⟨maps.mpr hb.1, inj.mpr hb.2.1, surj.mpr hb.2.2⟩⟩

/-! ### Extension of definable functions of `M` -/

omit [L.Structure N] in
theorem realize_iExsUnique_relabel {X : Type*} [L.Structure X] {ι α β : Type*} [Finite β]
    (χ : L.Formula (ι ⊕ (α ⊕ β))) (P : ι → X) (x : α → X) :
    (Formula.iExsUnique β (χ.relabel (Sum.elim (Sum.inl ∘ Sum.inl)
      (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr) : ι ⊕ (α ⊕ β) → (ι ⊕ α) ⊕ β))).Realize
        (Sum.elim P x) ↔ ∃! y : β → X, χ.Realize (Sum.elim P (Sum.elim x y)) := by
  rw [Formula.realize_iExsUnique]
  have e : ∀ y : β → X, Sum.elim (Sum.elim P x) y ∘ Sum.elim (Sum.inl ∘ Sum.inl)
      (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr) = Sum.elim P (Sum.elim x y) := fun y => by
    funext s; rcases s with p | a | b <;> rfl
  simp only [Formula.realize_relabel, e]

/-- **S5 (functions, converse).** A function `g` of `M` with definable graph is the restriction of
a function `f` of `N` whose graph is definable over `j(M)`. -/
theorem exists_extend_of_graph {α β : Type*} [Finite α] [Finite β] (g : (α → M) → (β → M))
    (hg : (Set.univ : Set M).Definable L (graphSet g)) :
    ∃ f : (α → N) → (β → N), (Set.range j).Definable L (graphSet f) ∧
      ∀ x, j ∘ g x = f (j ∘ x) := by
  obtain ⟨Γ, hΓ, hpre⟩ := exists_definable_preimage_eq j hg
  obtain ⟨χ, hχ⟩ := Set.definable_iff_exists_formula_sum.mp hΓ
  have mΓ : ∀ v, v ∈ Γ ↔ χ.Realize (Sum.elim Subtype.val v) := fun v => by rw [hχ]; rfl
  have mpre : ∀ w : α ⊕ β → M, w ∈ graphSet g ↔
      χ.Realize (Sum.elim (jInv j) w) := fun w => by
    rw [← hpre, ← realize_pull, ← mΓ]; rfl
  let θ : L.Formula (Set.range j ⊕ α) := Formula.iExsUnique β (χ.relabel (Sum.elim
    (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr) :
      Set.range j ⊕ (α ⊕ β) → (Set.range j ⊕ α) ⊕ β))
  have hM : ∀ x : α → M, θ.Realize (Sum.elim (jInv j) x) := by
    intro x
    rw [realize_iExsUnique_relabel]
    refine ⟨g x, ?_, fun y hy => ?_⟩
    · show χ.Realize (Sum.elim (jInv j) (Sum.elim x (g x)))
      rw [← mpre]; simp [graphSet]
    · replace hy : χ.Realize (Sum.elim (jInv j) (Sum.elim x y)) := hy
      rw [← mpre] at hy
      simpa [graphSet] using hy
  have hN : ∀ x : α → N, ∃! y : β → N, Sum.elim x y ∈ Γ := by
    intro x
    have := (forall_iff_pull j θ).mpr hM x
    rw [realize_iExsUnique_relabel] at this
    simpa only [mΓ] using this
  choose f hf hfu using hN
  have hgraph : graphSet f = Γ := by
    ext v
    simp only [graphSet, Set.mem_ofPred_eq]
    constructor
    · intro hv
      have := hf (v ∘ Sum.inl)
      rw [← hv, Sum.elim_comp_inl_inr] at this
      exact this
    · intro hv
      rw [← Sum.elim_comp_inl_inr v] at hv
      exact hfu _ _ hv
  refine ⟨f, hgraph ▸ hΓ, fun x => ?_⟩
  apply hfu
  have : Sum.elim x (g x) ∈ graphSet g := by simp [graphSet]
  rw [← hpre] at this
  have e : j ∘ Sum.elim x (g x) = Sum.elim (j ∘ x) (j ∘ g x) := by
    funext s; cases s <;> rfl
  change j ∘ Sum.elim x (g x) ∈ Γ at this
  rw [e] at this
  exact this

/-- **S5 (bijections, converse).** A bijection `g : B → B'` of `M` with definable graph, between
definable sets, extends to a bijection `f : A → A'` of `N` with graph definable over `j(M)`, between
sets definable over `j(M)` with `j⁻¹(A) = B`, `j⁻¹(A') = B'`. -/
theorem exists_bijOn_extend {α β : Type*} [Finite α] [Finite β] (g : (α → M) → (β → M))
    (hg : (Set.univ : Set M).Definable L (graphSet g)) {B : Set (α → M)} {B' : Set (β → M)}
    (hB : (Set.univ : Set M).Definable L B) (hB' : (Set.univ : Set M).Definable L B')
    (hbij : Set.BijOn g B B') :
    ∃ (f : (α → N) → (β → N)) (A : Set (α → N)) (A' : Set (β → N)),
      (Set.range j).Definable L (graphSet f) ∧ (Set.range j).Definable L A ∧
      (Set.range j).Definable L A' ∧ jPre j A = B ∧ jPre j A' = B' ∧
      (∀ x, j ∘ g x = f (j ∘ x)) ∧ Set.BijOn f A A' := by
  obtain ⟨f, hf, hfg⟩ := exists_extend_of_graph j g hg
  obtain ⟨A, hA, rfl⟩ := exists_definable_preimage_eq j hB
  obtain ⟨A', hA', rfl⟩ := exists_definable_preimage_eq j hB'
  exact ⟨f, A, A', hf, hA, hA', rfl, rfl, hfg, (bijOn_iff_restrict j f g hfg hf hA hA').mpr hbij⟩

/-- **S5 (sets), as a bijection.** `A ↦ j⁻¹(A)` is a bijection from the sets definable over
`j(M)` to the definable sets of `M`. -/
def definableEquiv (α : Type*) [Finite α] :
    {A : Set (α → N) // (Set.range j).Definable L A} ≃
      {B : Set (α → M) // (Set.univ : Set M).Definable L B} :=
  Equiv.ofBijective (fun A => ⟨jPre j A.1, definable_preimage j A.2⟩)
    ⟨fun A A' h => Subtype.ext (eq_of_preimage_eq j A.2 A'.2 (congrArg Subtype.val h)),
      fun B => by
        obtain ⟨A, hA, hAB⟩ := exists_definable_preimage_eq j B.2
        exact ⟨⟨A, hA⟩, Subtype.ext hAB⟩⟩

@[simp]
theorem definableEquiv_apply {α : Type*} [Finite α]
    (A : {A : Set (α → N) // (Set.range j).Definable L A}) :
    (definableEquiv j α A).1 = jPre j A.1 := rfl

end PseudoExp.Section1
