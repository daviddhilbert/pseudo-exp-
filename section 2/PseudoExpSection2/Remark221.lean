module

public import PseudoExpSection2.KPartition

/-!
# Remark 2.21 (d): the o-minimal dimension `dim_K`

If `A` is definably bijective to a set in `K`, Remark 2.21 (d) speaks of the o-minimal dimension
`dim_K(A)` of `A`, the dimension of its image in the `T_exp`-model `K`. It is well defined
(`remark_2_21_d`): for two definable injections `f₁`, `f₂` of `A` into powers of `K`, the images
are `L_exp(K)`-definable (Remark 2.14), and so is the bijection `f₂ ∘ f₁⁻¹` between them, so they
have the same dimension by the invariance of o-minimal dimension under definable bijections
(`OminimalDimInvariant`, cited from van den Dries 1998, Chapter 4). Dimension in `K` is generalized
Euler's `projectionDimension` for the order topology of `K`, which for definable sets is the
o-minimal dimension (van den Dries 1998, Chapter 4).

In the paper the hypothesis is `dim(A) = 0`; by Remark 2.21 (c) (`remark_2_21_c`) such injections
then exist. The statement here assumes the injections. The form for `dim(A) = 0`, with the function
`dimK`, is `remark_2_21_d_dim` in `DimensionK`.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] (hT : Hypogenous T E)
  {Texp : (Lexp L).Theory} (hexp : Epigenous T Texp hT.terms)

/-- Cited (van den Dries 1998, Chapter 4): in the o-minimal `T_exp`-model `K`, a definable
bijection between definable sets preserves dimension; dimension is the projection dimension for
the order topology. -/
@[expose] def OminimalDimInvariant : Prop :=
  ∀ (M : Type u) [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
    [OrderTopology M] [L.Structure M] (D : TKVFModel hT hexp M) {l₁ l₂ : ℕ}
    (B₁ : Set (Fin l₁ → D.kSubstructure)) (B₂ : Set (Fin l₂ → D.kSubstructure))
    (h : (Fin l₁ → D.kSubstructure) → Fin l₂ → D.kSubstructure),
    D.EDef B₁ → D.EDef B₂ →
    D.EDef {z : Fin (l₁ + l₂) → D.kSubstructure | (fun i => z (Fin.castAdd l₂ i)) ∈ B₁ ∧
      (fun j => z (Fin.natAdd l₁ j)) = h (fun i => z (Fin.castAdd l₂ i))} →
    Set.BijOn h B₁ B₂ →
    letI : TopologicalSpace D.kSubstructure := Preorder.topology _
    projectionDimension B₁ = projectionDimension B₂

variable {hT hexp}
variable {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

variable (D : TKVFModel hT hexp M)

/-- The formula `∃ x (ψ(x, c₀) ∧ Φ(x, y, c₁))`, with the parameters `c₀`, `c₁` joined. -/
theorem exists_formula_image {n q₀ q₁ l : ℕ} (ψ : (LTK L).Formula (Fin n ⊕ Fin q₀))
    (Φ : (LTK L).Formula ((Fin n ⊕ Fin l) ⊕ Fin q₁)) :
    ∃ θ : (LTK L).Formula (Fin l ⊕ Fin (q₀ + q₁)), ∀ (c₀ : Fin q₀ → M) (c₁ : Fin q₁ → M)
      (y : Fin l → M), (letI := D.toLTKStructure; θ.Realize (Sum.elim y (Fin.append c₀ c₁))) ↔
        ∃ x, (letI := D.toLTKStructure; ψ.Realize (Sum.elim x c₀)) ∧
          (letI := D.toLTKStructure; Φ.Realize (Sum.elim (Sum.elim x y) c₁)) := by
  letI := D.toLTKStructure
  let r₀ : Fin n ⊕ Fin q₀ → (Fin l ⊕ Fin (q₀ + q₁)) ⊕ Fin n :=
    Sum.elim Sum.inr (fun k => Sum.inl (Sum.inr (Fin.castAdd q₁ k)))
  let r₁ : (Fin n ⊕ Fin l) ⊕ Fin q₁ → (Fin l ⊕ Fin (q₀ + q₁)) ⊕ Fin n :=
    Sum.elim (Sum.elim Sum.inr (fun j => Sum.inl (Sum.inl j)))
      (fun k => Sum.inl (Sum.inr (Fin.natAdd q₀ k)))
  refine ⟨((ψ.relabel r₀) ⊓ (Φ.relabel r₁)).iExs (Fin n), fun c₀ c₁ y => ?_⟩
  rw [Formula.realize_iExs]
  refine exists_congr fun x => ?_
  rw [Formula.realize_inf, Formula.realize_relabel, Formula.realize_relabel]
  have e₀ : Sum.elim (Sum.elim y (Fin.append c₀ c₁)) x ∘ r₀ = Sum.elim x c₀ := by
    funext v; rcases v with i | k
    · rfl
    · simp [r₀]
  have e₁ : Sum.elim (Sum.elim y (Fin.append c₀ c₁)) x ∘ r₁ = Sum.elim (Sum.elim x y) c₁ := by
    funext v; rcases v with (i | j) | k
    · rfl
    · rfl
    · simp [r₁]
  rw [e₀, e₁]

/-- Two graph formulas joined into one, for the map `x ↦ (f₁ x, f₂ x)`. -/
theorem exists_formula_pair {n l₁ l₂ q₁ q₂ : ℕ} (Φ₁ : (LTK L).Formula ((Fin n ⊕ Fin l₁) ⊕ Fin q₁))
    (Φ₂ : (LTK L).Formula ((Fin n ⊕ Fin l₂) ⊕ Fin q₂)) :
    ∃ Φ : (LTK L).Formula ((Fin n ⊕ Fin (l₁ + l₂)) ⊕ Fin (q₁ + q₂)), ∀ (c₁ : Fin q₁ → M)
      (c₂ : Fin q₂ → M) (x : Fin n → M) (z : Fin (l₁ + l₂) → M),
      (letI := D.toLTKStructure; Φ.Realize (Sum.elim (Sum.elim x z) (Fin.append c₁ c₂))) ↔
        (letI := D.toLTKStructure; Φ₁.Realize (Sum.elim (Sum.elim x
          (fun i => z (Fin.castAdd l₂ i))) c₁)) ∧
        (letI := D.toLTKStructure; Φ₂.Realize (Sum.elim (Sum.elim x
          (fun j => z (Fin.natAdd l₁ j))) c₂)) := by
  letI := D.toLTKStructure
  let r₁ : (Fin n ⊕ Fin l₁) ⊕ Fin q₁ → (Fin n ⊕ Fin (l₁ + l₂)) ⊕ Fin (q₁ + q₂) :=
    Sum.map (Sum.map id (Fin.castAdd l₂)) (Fin.castAdd q₂)
  let r₂ : (Fin n ⊕ Fin l₂) ⊕ Fin q₂ → (Fin n ⊕ Fin (l₁ + l₂)) ⊕ Fin (q₁ + q₂) :=
    Sum.map (Sum.map id (Fin.natAdd l₁)) (Fin.natAdd q₁)
  refine ⟨Φ₁.relabel r₁ ⊓ Φ₂.relabel r₂, fun c₁ c₂ x z => ?_⟩
  rw [Formula.realize_inf, Formula.realize_relabel, Formula.realize_relabel]
  have e₁ : Sum.elim (Sum.elim x z) (Fin.append c₁ c₂) ∘ r₁ =
      Sum.elim (Sum.elim x (fun i => z (Fin.castAdd l₂ i))) c₁ := by
    funext v; rcases v with (i | j) | k
    · rfl
    · rfl
    · simp [r₁]
  have e₂ : Sum.elim (Sum.elim x z) (Fin.append c₁ c₂) ∘ r₂ =
      Sum.elim (Sum.elim x (fun j => z (Fin.natAdd l₁ j))) c₂ := by
    funext v; rcases v with (i | j) | k
    · rfl
    · rfl
    · simp [r₂]
  rw [e₁, e₂]

/-- **Remark 2.21 (d)**: the o-minimal dimension `dim_K(A)` is well defined. If `A` is
`L_TK`-definable and `f₁`, `f₂` are `L_TK`-definable maps into powers of `K`, injective on `A`,
then the images of `A` have the same dimension in `K`. Assumes the cited inputs of Remark 2.14 and
`OminimalDimInvariant`. -/
theorem remark_2_21_d (hMS : MarkerSteinhornTame.{u, u, u} T hT.terms) (hA : TheoremA hT hexp)
    (h58 : Prop58b hT hexp) (h328 : Lemma328 hT hexp) (hcell : CellCover T hT.terms)
    {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    (hdim : OminimalDimInvariant hT hexp)
    {n q₀ : ℕ} (ψ : (LTK L).Formula (Fin n ⊕ Fin q₀)) (c₀ : Fin q₀ → M)
    {l₁ l₂ q₁ q₂ : ℕ} (f₁ : (Fin n → M) → Fin l₁ → D.kSubstructure)
    (f₂ : (Fin n → M) → Fin l₂ → D.kSubstructure)
    (Φ₁ : (LTK L).Formula ((Fin n ⊕ Fin l₁) ⊕ Fin q₁)) (c₁ : Fin q₁ → M)
    (Φ₂ : (LTK L).Formula ((Fin n ⊕ Fin l₂) ⊕ Fin q₂)) (c₂ : Fin q₂ → M)
    (hΦ₁ : ∀ x y, (letI := D.toLTKStructure; Φ₁.Realize (Sum.elim (Sum.elim x y) c₁)) ↔
      y = fun j => (f₁ x j : M))
    (hΦ₂ : ∀ x y, (letI := D.toLTKStructure; Φ₂.Realize (Sum.elim (Sum.elim x y) c₂)) ↔
      y = fun j => (f₂ x j : M))
    (hinj₁ : Set.InjOn f₁ {x | letI := D.toLTKStructure; ψ.Realize (Sum.elim x c₀)})
    (hinj₂ : Set.InjOn f₂ {x | letI := D.toLTKStructure; ψ.Realize (Sum.elim x c₀)}) :
    letI : TopologicalSpace D.kSubstructure := Preorder.topology _
    projectionDimension (f₁ '' {x | letI := D.toLTKStructure; ψ.Realize (Sum.elim x c₀)}) =
      projectionDimension (f₂ '' {x | letI := D.toLTKStructure; ψ.Realize (Sum.elim x c₀)}) := by
  classical
  letI := D.toLTKStructure
  set A : Set (Fin n → M) := {x | ψ.Realize (Sum.elim x c₀)} with hAdef
  have hcoe : ∀ {l : ℕ} (Y Y' : Fin l → D.kSubstructure),
      ((fun j => (Y j : M)) = fun j => (Y' j : M)) ↔ Y = Y' := by
    intro l Y Y'
    exact ⟨fun h => funext fun j => Subtype.ext (congrFun h j), fun h => h ▸ rfl⟩
  -- the images are `L_exp(K)`-definable
  have himage : ∀ {l q : ℕ} (f : (Fin n → M) → Fin l → D.kSubstructure)
      (Φ : (LTK L).Formula ((Fin n ⊕ Fin l) ⊕ Fin q)) (c : Fin q → M),
      (∀ x y, Φ.Realize (Sum.elim (Sum.elim x y) c) ↔ y = fun j => (f x j : M)) →
      D.EDef (f '' A) := by
    intro l q f Φ c hΦ
    obtain ⟨θ, hθ⟩ := D.exists_formula_image ψ Φ
    have h := D.remark_2_14 hMS hA h58 h328 hcell hTc hres hval θ (Fin.append c₀ c)
    convert h using 2
    ext Y
    show _ ↔ θ.Realize (Sum.elim (fun j => (Y j : M)) (Fin.append c₀ c))
    rw [hθ]
    simp only [Set.mem_image, hΦ, hcoe]
    exact ⟨fun ⟨x, hx, hxY⟩ => ⟨x, hx, hxY.symm⟩, fun ⟨x, hx, hxY⟩ => ⟨x, hx, hxY.symm⟩⟩
  -- the bijection `f₂ ∘ f₁⁻¹`
  let h : (Fin l₁ → D.kSubstructure) → Fin l₂ → D.kSubstructure :=
    fun y => f₂ (Function.invFunOn f₁ A y)
  have hbij : Set.BijOn h (f₁ '' A) (f₂ '' A) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨Function.invFunOn f₁ A (f₁ x), Function.invFunOn_mem ⟨x, hx, rfl⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ hxx
      have h1 := Function.invFunOn_mem (f := f₁) (s := A) ⟨x, hx, rfl⟩
      have h2 := Function.invFunOn_mem (f := f₁) (s := A) ⟨x', hx', rfl⟩
      have h3 := hinj₂ h1 h2 hxx
      rw [← Function.invFunOn_eq (f := f₁) (s := A) ⟨x, hx, rfl⟩,
        ← Function.invFunOn_eq (f := f₁) (s := A) ⟨x', hx', rfl⟩, h3]
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨f₁ x, ⟨x, hx, rfl⟩, ?_⟩
      show f₂ (Function.invFunOn f₁ A (f₁ x)) = f₂ x
      rw [hinj₁.leftInvOn_invFunOn hx]
  -- its graph is `L_exp(K)`-definable
  have hgraph : D.EDef {z : Fin (l₁ + l₂) → D.kSubstructure |
      (fun i => z (Fin.castAdd l₂ i)) ∈ f₁ '' A ∧
        (fun j => z (Fin.natAdd l₁ j)) = h (fun i => z (Fin.castAdd l₂ i))} := by
    obtain ⟨Φ, hΦ⟩ := D.exists_formula_pair Φ₁ Φ₂
    obtain ⟨θ, hθ⟩ := D.exists_formula_image ψ Φ
    have hD := D.remark_2_14 hMS hA h58 h328 hcell hTc hres hval θ (Fin.append c₀ (Fin.append c₁ c₂))
    convert hD using 2
    ext z
    show _ ↔ θ.Realize (Sum.elim (fun j => (z j : M)) (Fin.append c₀ (Fin.append c₁ c₂)))
    rw [hθ]
    simp only [hΦ, hΦ₁, hΦ₂, hcoe, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨⟨x, hx, hx1⟩, hz2⟩
      refine ⟨x, hx, hx1.symm, ?_⟩
      rw [hz2]
      show f₂ (Function.invFunOn f₁ A (fun i => z (Fin.castAdd l₂ i))) = f₂ x
      rw [← hx1, hinj₁.leftInvOn_invFunOn hx]
    · rintro ⟨x, hx, hx1, hx2⟩
      refine ⟨⟨x, hx, hx1.symm⟩, ?_⟩
      rw [hx2]
      show f₂ x = f₂ (Function.invFunOn f₁ A (fun i => z (Fin.castAdd l₂ i)))
      rw [hx1, hinj₁.leftInvOn_invFunOn hx]
  exact hdim M D (f₁ '' A) (f₂ '' A) h (himage f₁ Φ₁ c₁ hΦ₁) (himage f₂ Φ₂ c₂ hΦ₂) hgraph hbij

end TKVFModel

end PseudoExp.Section2
