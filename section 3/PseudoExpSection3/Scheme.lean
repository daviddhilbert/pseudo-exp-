module

public import PseudoExpSection3.Recipe
public import PseudoExpSection3.Cited
public import PseudoExpSection3.ChainCorr

/-!
# Schemes: uniform families of local special bijections

"By compactness" in the proof of Lemma 3.4: on each `RV`-polydisc `𝔭` of a set there is a special
bijection whose loci and foci are `L_TRV`-definable over `S ∪ KΔ(𝔭)`; finitely many uniform
families cover all polydiscs. A *scheme* is such a uniform family: for each component, a targeted
coordinate, and formulas of the `T_convex`-reduct for the locus and the graph of the focus, with
parameters given by recipes in the `lg`-data `d` of the polydisc (`Scheme`).

* `Scheme.rawLocal σ d`: the raw components of the instance at `d` (append form).
* `exists_scheme`: every chain in append form whose loci and foci are definable in `(VF, 𝒪)` over
  `S ∪ KΔ(S ∪ {d})` is the instance at `d` of some scheme.
* `cdefOn_iff_exists_params`: definability over `P` is definability by a formula with finitely
  many parameters from `P`.
-/

public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 Calc

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M}

open Classical

/-! ### Formulas with finitely many parameters -/

/-- Definability over `P` is definability by a formula with finitely many parameters from `P`. -/
theorem cdefOn_iff_exists_params {P : Set M} {α : Type*} {X : Set (α → M)} :
    D.CDefOn P X ↔ ∃ (K : ℕ) (p : Fin K → M), (∀ k, p k ∈ P) ∧
      ∃ φ : (convexLanguage L).Formula (Fin K ⊕ α),
        X = {y | (letI := convexStructure D.valuationSubring L; φ.Realize (Sum.elim p y))} := by
  let _ := convexStructure D.valuationSubring L
  constructor
  · intro h
    obtain ⟨A0, hA0, hd⟩ := (Set.definable_iff_finitely_definable).mp h
    rw [Set.definable_iff_exists_formula_sum] at hd
    obtain ⟨φ, rfl⟩ := hd
    let eq : (A0 : Set M) ≃ Fin A0.card :=
      (_root_.Equiv.subtypeEquivRight (fun x => Finset.mem_coe)).trans A0.equivFin
    refine ⟨A0.card, fun k => (eq.symm k : M), fun k => hA0 (eq.symm k).2,
      φ.relabel (Sum.map eq id), ?_⟩
    ext y
    simp only [Set.mem_ofPred_eq, Formula.realize_relabel]
    apply iff_of_eq
    congr 1
    funext z
    rcases z with z | z <;> simp
  · rintro ⟨K, p, hp, φ, rfl⟩
    rw [CDefOn, Set.definable_iff_exists_formula_sum]
    refine ⟨φ.relabel (Sum.elim (fun k => Sum.inl ⟨p k, hp k⟩) Sum.inr), ?_⟩
    ext y
    simp only [Set.mem_ofPred_eq, Formula.realize_relabel]
    apply iff_of_eq
    congr 1
    funext z
    rcases z with z | z <;> rfl

/-- A formula with parameters defines a set over its parameters. -/
theorem cdefOn_formula {K : ℕ} {α : Type*} (φ : (convexLanguage L).Formula (Fin K ⊕ α))
    (p : Fin K → M) {P : Set M} (hp : ∀ k, p k ∈ P) :
    D.CDefOn P {y | (letI := convexStructure D.valuationSubring L; φ.Realize (Sum.elim p y))} :=
  cdefOn_iff_exists_params.mpr ⟨K, p, hp, φ, rfl⟩

/-- A parameter-free formula of the `T_convex`-reduct defines a set in `L_TK` over any base. -/
theorem tkDef_convexFormula {β : Type*} (φ : (convexLanguage L).Formula β) (P : Set M) :
    D.TKDef P {v | (letI := convexStructure D.valuationSubring L; φ.Realize v)} := by
  have h : D.CDefOn ∅ {v | (letI := convexStructure D.valuationSubring L; φ.Realize v)} := by
    let _ := convexStructure D.valuationSubring L
    exact (Set.empty_definable_iff).mpr ⟨φ, rfl⟩
  exact h.tkDef.mono (Set.empty_subset P)

/-! ### Schemes -/

/-- A uniform family of chains of length `ℓ` on polydiscs of `VF^N`, in append form: per component,
the targeted coordinate, and formulas for the locus and the graph of the focus, with parameters
given by recipes. -/
structure Scheme (S : Set M) (N ℓ : ℕ) : Type u where
  coord : Fin ℓ → Fin (N + ℓ)
  coord_ne : ∀ k, coord k ≠ Fin.natAdd N k
  locK : Fin ℓ → ℕ
  locR : (k : Fin ℓ) → Fin (locK k) → Recipe (L := L) S N
  locF : (k : Fin ℓ) → (convexLanguage L).Formula (Fin (locK k) ⊕ Fin (N + ℓ))
  focK : Fin ℓ → ℕ
  focR : (k : Fin ℓ) → Fin (focK k) → Recipe (L := L) S N
  focF : (k : Fin ℓ) → (convexLanguage L).Formula (Fin (focK k) ⊕ Fin (N + ℓ + 1))

namespace Scheme

variable {S : Set M} {N ℓ : ℕ} (D)

/-- The locus of the `k`-th component at `d`. -/
@[expose] def locSet (σ : Scheme (L := L) S N ℓ) (k : Fin ℓ) (d : Fin N → M) :
    Set (Fin (N + ℓ) → M) :=
  {y | (letI := convexStructure D.valuationSubring L;
    (σ.locF k).Realize (Sum.elim (fun j => Recipe.val D d (σ.locR k j)) y))}

/-- The graph of the focus of the `k`-th component at `d`, as a relation. -/
@[expose] def focRel (σ : Scheme (L := L) S N ℓ) (k : Fin ℓ) (d : Fin N → M)
    (y : Fin (N + ℓ) → M) (v : M) : Prop :=
  letI := convexStructure D.valuationSubring L
  (σ.focF k).Realize (Sum.elim (fun j => Recipe.val D d (σ.focR k j)) (Fin.snoc y v))

/-- The focus of the `k`-th component at `d` (`0` where the formula does not define a value). -/
@[expose] noncomputable def focFun (σ : Scheme (L := L) S N ℓ) (k : Fin ℓ) (d : Fin N → M)
    (y : Fin (N + ℓ) → M) : M :=
  if h : ∃! v, σ.focRel D k d y v then h.exists.choose else 0

/-- The raw components of the instance at `d`. -/
@[expose] noncomputable def rawLocal (σ : Scheme (L := L) S N ℓ) (d : Fin N → M) :
    List (RawComp M (N + ℓ)) :=
  List.ofFn fun k => ⟨σ.coord k, Fin.natAdd N k, σ.locSet D k d, σ.focFun D k d⟩

end Scheme

/-- **Every local special bijection is an instance of a scheme.** A chain in append form whose
loci and foci are definable in `(VF, 𝒪)` over `S ∪ KΔ(S ∪ {d})` is the instance at `d` of some
scheme. -/
theorem exists_scheme {S : Set M} {N ℓ : ℕ} (d : Fin N → M) {cs : List (SComp M (N + ℓ))}
    (hcs : AppendForm cs) (hne : ∀ c ∈ cs, c.slot ≠ c.coord)
    (hdef : ∀ c ∈ cs, D.CDefOn (S ∪ D.KΔof S d) c.locus ∧
      D.CDefOn (S ∪ D.KΔof S d) {w : Fin (N + ℓ + 1) → M | w (Fin.last _) = c.focus (Fin.init w)}) :
    ∃ σ : Scheme (L := L) S N ℓ, σ.rawLocal D d = cs.map SComp.toRaw := by
  obtain ⟨hlen, hslot⟩ := hcs
  let c : Fin ℓ → SComp M (N + ℓ) := fun k => cs[k.1]'(by rw [hlen]; exact k.2)
  have hc : ∀ k, c k ∈ cs := fun k => List.getElem_mem _
  choose lK lp hlp lφ hlφ using fun k => cdefOn_iff_exists_params.mp (hdef (c k) (hc k)).1
  choose fK fp hfp fφ hfφ using fun k => cdefOn_iff_exists_params.mp (hdef (c k) (hc k)).2
  choose lR hlR using fun k j => exists_recipe (L := L) (D := D) d (hlp k j)
  choose fR hfR using fun k j => exists_recipe (L := L) (D := D) d (hfp k j)
  have hcne : ∀ k : Fin ℓ, (c k).coord ≠ Fin.natAdd N k := fun k h' =>
    hne (c k) (hc k) ((hslot k.1 (by rw [hlen]; exact k.2)).trans h'.symm)
  refine ⟨⟨fun k => (c k).coord, hcne, lK, lR, lφ, fK, fR, fφ⟩, ?_⟩
  apply List.ext_getElem
  · simp [Scheme.rawLocal, hlen]
  intro k h₁ h₂
  have hk : k < ℓ := by simpa [Scheme.rawLocal] using h₁
  simp only [Scheme.rawLocal, List.getElem_ofFn, List.getElem_map]
  have hck : c ⟨k, hk⟩ = cs[k] := rfl
  -- the parameters are reproduced by the recipes
  have hlpar : (fun j => Recipe.val D d (lR ⟨k, hk⟩ j)) = lp ⟨k, hk⟩ :=
    funext fun j => (hlR _ j).symm
  have hfpar : (fun j => Recipe.val D d (fR ⟨k, hk⟩ j)) = fp ⟨k, hk⟩ :=
    funext fun j => (hfR _ j).symm
  simp only [SComp.toRaw]
  congr 1
  · rw [hslot k (by simpa using h₂)]
  · show {y | _} = cs[k].locus
    rw [← hck, hlφ ⟨k, hk⟩]
    ext y
    simp only [Set.mem_ofPred_eq, hlpar]
  · funext y
    show (if h : ∃! v, _ then _ else 0) = cs[k].focus y
    have hgraph : ∀ v, (letI := convexStructure D.valuationSubring L;
        (fφ ⟨k, hk⟩).Realize (Sum.elim (fun j => Recipe.val D d (fR ⟨k, hk⟩ j))
          (Fin.snoc y v))) ↔ v = cs[k].focus y := by
      intro v
      rw [hfpar]
      have := Set.ext_iff.mp (hfφ ⟨k, hk⟩) (Fin.snoc y v)
      simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.init_snoc] at this
      rw [← hck]
      exact this.symm
    have hex : ∃! v, Scheme.focRel D ⟨fun k => (c k).coord, hcne, lK, lR, lφ, fK, fR, fφ⟩
        ⟨k, hk⟩ d y v := ⟨cs[k].focus y, (hgraph _).mpr rfl, fun v hv => (hgraph v).mp hv⟩
    rw [dite_cond_eq_true (eq_true hex)]
    exact (hgraph _).mp hex.exists.choose_spec

end TKVFModel

end PseudoExp.Section2
