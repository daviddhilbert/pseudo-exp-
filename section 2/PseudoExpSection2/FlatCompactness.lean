module

public import PseudoExpSection2.Shoenfield

/-!
# Compactness for a class of formulas

The compactness step of the Shoenfield test (`exists_qf_equivalent_of_determined`), for an
arbitrary class `Q` of formulas closed under negation and finite conjunctions and disjunctions, and
for the tuples that satisfy a set `G` of guard formulas. For Theorem 2.5, `Q` is the class of
translations of quantifier-free `L_TΓ^♭`-formulas, and `G` says that the `Γ`-variables lie in
`K`.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u

variable {L : Language.{u, u}} (T : L.Theory) {α : Type}

/-- A set of formulas in the variables `α` is realized in some model of `T`. -/
@[expose] def RealizableV (Δ : Set (L.Formula α)) : Prop :=
  ∃ (M : Theory.ModelType.{u, u, u} T) (v : α → M), ∀ φ ∈ Δ, φ.Realize v

theorem realizableV_iff_isSatisfiable (Δ : Set (L.Formula α)) :
    RealizableV T Δ ↔
      ((L.lhomWithConstants α).onTheory T ∪ Formula.equivSentence '' Δ).IsSatisfiable := by
  constructor
  · rintro ⟨M, v, hv⟩
    let _ : (constantsOn α).Structure M := constantsOn.structure v
    have hT : M ⊨ (L.lhomWithConstants α).onTheory T :=
      (LHom.onTheory_model _ _).2 inferInstance
    have hΔ : M ⊨ Formula.equivSentence '' Δ := by
      refine ⟨fun σ hσ => ?_⟩
      obtain ⟨φ, hφ, rfl⟩ := hσ
      exact (Formula.realize_equivSentence M φ).mpr (hv φ hφ)
    have : M ⊨ (L.lhomWithConstants α).onTheory T ∪ Formula.equivSentence '' Δ :=
      Theory.model_union_iff.mpr ⟨hT, hΔ⟩
    exact Theory.Model.isSatisfiable M
  · rintro ⟨M'⟩
    let _ : L.Structure M' := (L.lhomWithConstants α).reduct M'
    have hM : M' ⊨ (L.lhomWithConstants α).onTheory T ∪ Formula.equivSentence '' Δ :=
      M'.is_model
    obtain ⟨hT, hΔ⟩ := Theory.model_union_iff.mp hM
    have : M' ⊨ T := (LHom.onTheory_model _ _).1 hT
    refine ⟨Theory.ModelType.of T M', fun a => (L.con a : M'), fun φ hφ => ?_⟩
    exact (Formula.realize_equivSentence M' φ).mp
      (Theory.realize_sentence_of_mem _ (Set.mem_image_of_mem _ hφ))

theorem realizableV_of_finite (Δ : Set (L.Formula α))
    (h : ∀ Δ₀ : Finset (L.Formula α), (Δ₀ : Set (L.Formula α)) ⊆ Δ →
      RealizableV T (Δ₀ : Set (L.Formula α))) : RealizableV T Δ := by
  classical
  rw [realizableV_iff_isSatisfiable, Theory.isSatisfiable_iff_isFinitelySatisfiable]
  intro T₀ hT₀
  let T₁ := T₀.filter (fun σ => σ ∉ (L.lhomWithConstants α).onTheory T)
  have hT₁ : (T₁ : (L[[α]]).Theory) ⊆ Formula.equivSentence '' Δ := by
    intro σ hσ
    obtain ⟨hσT₀, hσT⟩ := Finset.mem_filter.mp hσ
    exact (hT₀ hσT₀).resolve_left hσT
  obtain ⟨Δ₀, hΔ₀, hΔ₀eq⟩ := Finset.subset_set_image_iff.mp hT₁
  have := (realizableV_iff_isSatisfiable T (Δ₀ : Set (L.Formula α))).mp (h Δ₀ hΔ₀)
  refine this.mono fun σ hσ => ?_
  by_cases hσT : σ ∈ (L.lhomWithConstants α).onTheory T
  · exact Or.inl hσT
  · have : σ ∈ Δ₀.image Formula.equivSentence := hΔ₀eq ▸ Finset.mem_filter.mpr ⟨hσ, hσT⟩
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp this
    exact Or.inr ⟨φ, hφ, rfl⟩

variable {T}

theorem exists_finite_unrealizableV {Δ : Set (L.Formula α)} (h : ¬RealizableV T Δ) :
    ∃ U : Finset (L.Formula α), (U : Set (L.Formula α)) ⊆ Δ ∧
      ¬RealizableV T (U : Set (L.Formula α)) := by
  by_contra! H
  exact h (realizableV_of_finite T Δ H)

/-- Finite conjunction. -/
@[expose] def allOfV (l : List (L.Formula α)) : L.Formula α := l.foldr (· ⊓ ·) ⊤

/-- Finite disjunction. -/
@[expose] def anyOfV (l : List (L.Formula α)) : L.Formula α := l.foldr (· ⊔ ·) ⊥

theorem realize_allOfV {M : Type*} [L.Structure M] (v : α → M) (l : List (L.Formula α)) :
    (allOfV l).Realize v ↔ ∀ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp [allOfV]
  | cons φ l ih =>
    simp only [allOfV, List.foldr_cons, Formula.realize_inf, List.forall_mem_cons] at ih ⊢
    rw [ih]

theorem realize_anyOfV {M : Type*} [L.Structure M] (v : α → M) (l : List (L.Formula α)) :
    (anyOfV l).Realize v ↔ ∃ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp [anyOfV]
  | cons φ l ih =>
    simp only [anyOfV, List.foldr_cons, Formula.realize_sup, List.exists_mem_cons_iff] at ih ⊢
    rw [ih]

/-- A formula determined by the `Q`-types of the guarded tuples is equivalent, on the guarded
tuples of all models of `T`, to a formula of `Q`. -/
theorem exists_equiv_of_determinedQ (Q : L.Formula α → Prop) (hQnot : ∀ ψ, Q ψ → Q ψ.not)
    (hQall : ∀ l : List (L.Formula α), (∀ ψ ∈ l, Q ψ) → Q (allOfV l))
    (hQany : ∀ l : List (L.Formula α), (∀ ψ ∈ l, Q ψ) → Q (anyOfV l))
    (G : Set (L.Formula α)) (φ : L.Formula α)
    (hdet : ∀ (M N : Theory.ModelType.{u, u, u} T) (v : α → M) (w : α → N),
      (∀ g ∈ G, g.Realize v) → (∀ g ∈ G, g.Realize w) →
      (∀ ψ, Q ψ → (ψ.Realize v ↔ ψ.Realize w)) → (φ.Realize v ↔ φ.Realize w)) :
    ∃ ψ, Q ψ ∧ ∀ (M : Theory.ModelType.{u, u, u} T) (v : α → M), (∀ g ∈ G, g.Realize v) →
      (φ.Realize v ↔ ψ.Realize v) := by
  classical
  let Good : Set (L.Formula α) :=
    {ψ | Q ψ ∧ ∀ (M : Theory.ModelType.{u, u, u} T) (v : α → M), (∀ g ∈ G, g.Realize v) →
      ψ.Realize v → φ.Realize v}
  have hsuff : ∀ (M : Theory.ModelType.{u, u, u} T) (v : α → M), (∀ g ∈ G, g.Realize v) →
      φ.Realize v → ∃ ψ ∈ Good, ψ.Realize v := by
    intro M v hGv hφ
    let qf : Set (L.Formula α) := {ψ | Q ψ ∧ ψ.Realize v}
    have h : ¬RealizableV T (qf ∪ {φ.not} ∪ G) := by
      rintro ⟨N, w, hw⟩
      have hGw : ∀ g ∈ G, g.Realize w := fun g hg => hw g (Or.inr hg)
      have hsame : ∀ ψ, Q ψ → (ψ.Realize v ↔ ψ.Realize w) := by
        intro ψ hψ
        refine ⟨fun hv => hw ψ (Or.inl (Or.inl ⟨hψ, hv⟩)), fun hw' => ?_⟩
        by_contra hv
        exact (Formula.realize_not.mp
          (hw ψ.not (Or.inl (Or.inl ⟨hQnot ψ hψ, Formula.realize_not.mpr hv⟩)))) hw'
      exact (Formula.realize_not.mp (hw φ.not (Or.inl (Or.inr rfl))))
        ((hdet M N v w hGv hGw hsame).mp hφ)
    obtain ⟨U, hU, hUnreal⟩ := exists_finite_unrealizableV h
    let V := U.filter (· ∈ qf)
    have hV (ψ : L.Formula α) (hψ : ψ ∈ V.toList) : Q ψ ∧ ψ.Realize v :=
      (Finset.mem_filter.mp (Finset.mem_toList.mp hψ)).2
    refine ⟨allOfV V.toList, ⟨hQall _ (fun χ hχ => (hV χ hχ).1), ?_⟩,
      (realize_allOfV v _).mpr (fun χ hχ => (hV χ hχ).2)⟩
    intro N w hGw hw
    by_contra hNφ
    apply hUnreal
    refine ⟨N, w, fun χ hχ => ?_⟩
    rcases hU hχ with (hχq | hχn) | hχG
    · exact (realize_allOfV w _).mp hw χ
        (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hχ, hχq⟩))
    · rw [Set.mem_singleton_iff.mp hχn]
      exact Formula.realize_not.mpr hNφ
    · exact hGw χ hχG
  have h : ¬RealizableV T ({φ} ∪ Formula.not '' Good ∪ G) := by
    rintro ⟨M, v, hv⟩
    have hGv : ∀ g ∈ G, g.Realize v := fun g hg => hv g (Or.inr hg)
    obtain ⟨ψ, hψ, hvψ⟩ := hsuff M v hGv (hv φ (Or.inl (Or.inl rfl)))
    exact (Formula.realize_not.mp (hv ψ.not (Or.inl (Or.inr ⟨ψ, hψ, rfl⟩)))) hvψ
  obtain ⟨U, hU, hUnreal⟩ := exists_finite_unrealizableV h
  let V := (U.erase φ).filter (· ∉ G)
  have hV : (V : Set (L.Formula α)) ⊆ Formula.not '' Good := by
    intro χ hχ
    obtain ⟨hχU, hχG⟩ := Finset.mem_filter.mp hχ
    obtain ⟨hne, hχU⟩ := Finset.mem_erase.mp hχU
    rcases hU hχU with (h1 | h2) | h3
    · exact absurd (Set.mem_singleton_iff.mp h1) hne
    · exact h2
    · exact absurd h3 hχG
  obtain ⟨W, hW, hVW⟩ := Finset.subset_set_image_iff.mp hV
  refine ⟨anyOfV W.toList, hQany _ (fun ψ hψ => (hW (Finset.mem_toList.mp hψ)).1), ?_⟩
  intro M v hGv
  rw [realize_anyOfV]
  constructor
  · intro hφ
    by_contra! hnone
    apply hUnreal
    refine ⟨M, v, fun χ hχ => ?_⟩
    by_cases heq : χ = φ
    · exact heq.symm ▸ hφ
    · by_cases hχG : χ ∈ G
      · exact hGv χ hχG
      · have hneg : χ ∈ W.image Formula.not :=
          hVW ▸ Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heq, hχ⟩, hχG⟩
        obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hneg
        exact Formula.realize_not.mpr (hnone ψ (Finset.mem_toList.mpr hψ))
  · rintro ⟨ψ, hψ, hvψ⟩
    exact (hW (Finset.mem_toList.mp hψ)).2 M v hGv hvψ

end PseudoExp.Section2
