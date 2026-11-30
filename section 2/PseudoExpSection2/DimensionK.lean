module

public import PseudoExpSection2.DimensionUpper
public import PseudoExpSection2.Remark221

/-!
# Remark 2.21 (d) for sets of dimension `0`: the o-minimal dimension `dim_K`

Remark 2.21 (c) says that a definable set `A` is definably bijective to a set in `K` exactly when
`dim(A) = 0`. Remark 2.21 (d) continues: in that case, by Proposition 2.9, one may speak of the
o-minimal dimension `dim_K(A)` of `A`.

* `remark_2_21_d_isDefInj`: two definable injections of `A` into powers of `K`, in the form of
  Remark 2.21 (b) and (c) (`IsDefInj` with no `VF`-coordinates), have images of the same dimension
  in `K`. This is `remark_2_21_d` with the injections given by definable graphs instead of formulas.
* `dimK A`: the dimension in `K` of the image of `A` under a definable injection into a power of `K`
  chosen once and for all, and `0` if there is none.
* `remark_2_21_d_dim`: if `A` is nonempty with `dim(A) = 0`, such an injection exists
  (Remark 2.21 (c)), and `dim_K(A)` is the dimension in `K` of the image of `A` under every definable
  injection of `A` into a power of `K`.

Dimension in `K` is generalized Euler's `projectionDimension` for the order topology of `K`, which
for definable sets is the o-minimal dimension. The statements assume `DimHyp`, the cited inputs of
Remark 2.14, and `OminimalDimInvariant`.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u

/-- A map on `Fin 0 ⊕ Fin l` is determined by its values on `Fin l`. -/
theorem eq_of_inr_eq {N : Type*} {l : ℕ} {u v : Fin 0 ⊕ Fin l → N}
    (h : ∀ j, u (Sum.inr j) = v (Sum.inr j)) : u = v := by
  funext s
  rcases s with i | j
  · exact i.elim0
  · exact h j

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

variable (D : TKVFModel hT hexp M) {n : ℕ}

/-- A subset of a power of `K` whose coordinates in `VF` form an `L_TK`-definable set is
`L_exp(K)`-definable (Remark 2.14). Assumes the cited inputs of Remark 2.14. -/
theorem edef_of_definable (hMS : MarkerSteinhornTame.{u, u, u} T hT.terms) (hA : TheoremA hT hexp)
    (h58 : Prop58b hT hexp) (h328 : Lemma328 hT hexp) (hcell : CellCover T hT.terms)
    {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp) {m : ℕ} {S : Set (Fin m → M)}
    (hS : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) S) :
    D.EDef {Y : Fin m → D.kSubstructure | (fun j => (Y j : M)) ∈ S} := by
  let _ := D.toLTKStructure
  obtain ⟨A0, -, hA0⟩ := Set.definable_iff_finitely_definable.mp hS
  obtain ⟨q, c, θ, -, hθ⟩ := exists_formula_of_definable_finite (Finset.finite_toSet A0) hA0
  have h := D.remark_2_14 hMS hA h58 h328 hcell hTc hres hval θ c
  convert h using 2
  ext Y
  exact hθ _

/-- The image of `A` under a map `f` with values in `K` on `A`, as a set of tuples in `K`. -/
@[expose] def kImage (A : Set (Fin n → M)) (l : ℕ) (f : (Fin n → M) → Fin 0 ⊕ Fin l → M) :
    Set (Fin l → D.kSubstructure) :=
  {Y | ∃ x ∈ A, ∀ j, (Y j : M) = f x (Sum.inr j)}

/-- The image `kImage` of a definable set under a definable map is `L_exp(K)`-definable. -/
theorem edef_kImage (hMS : MarkerSteinhornTame.{u, u, u} T hT.terms) (hA : TheoremA hT hexp)
    (h58 : Prop58b hT hexp) (h328 : Lemma328 hT hexp) (hcell : CellCover T hT.terms)
    {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp) {A : Set (Fin n → M)}
    (hAd : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) A) {l : ℕ}
    {f : (Fin n → M) → Fin 0 ⊕ Fin l → M}
    (hf : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L)
      {v : Fin n ⊕ (Fin 0 ⊕ Fin l) → M | v ∘ Sum.inr = f (v ∘ Sum.inl)}) :
    D.EDef (D.kImage A l f) := by
  let _ := D.toLTKStructure
  have him := (D.definable_image hAd hf).preimage_comp (Sum.elim Fin.elim0 id : Fin 0 ⊕ Fin l → Fin l)
  convert D.edef_of_definable hMS hA h58 h328 hcell hTc hres hval him using 2
  ext Y
  simp only [kImage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, hY⟩
    exact ⟨x, hx, eq_of_inr_eq fun j => (hY j).symm⟩
  · rintro ⟨x, hx, hY⟩
    exact ⟨x, hx, fun j => (congrFun hY (Sum.inr j)).symm⟩

/-- **Remark 2.21 (d)**, for injections in the form of Remark 2.21 (b), (c): two definable
injections of a definable set `A` into powers of `K` have images of the same dimension in `K`.
Assumes the cited inputs of Remark 2.14 and `OminimalDimInvariant`. -/
theorem remark_2_21_d_isDefInj (hMS : MarkerSteinhornTame.{u, u, u} T hT.terms)
    (hA : TheoremA hT hexp) (h58 : Prop58b hT hexp) (h328 : Lemma328 hT hexp)
    (hcell : CellCover T hT.terms) {Tconvex : (convexLanguage L).Theory}
    (hTc : TConvexQE hT Tconvex) (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    (hdim : OminimalDimInvariant hT hexp) {A : Set (Fin n → M)}
    (hAd : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) A) {l₁ l₂ : ℕ}
    {f₁ : (Fin n → M) → Fin 0 ⊕ Fin l₁ → M} {f₂ : (Fin n → M) → Fin 0 ⊕ Fin l₂ → M}
    (h₁ : D.IsDefInj A 0 l₁ f₁) (h₂ : D.IsDefInj A 0 l₂ f₂) :
    letI : TopologicalSpace D.kSubstructure := Preorder.topology _
    projectionDimension (D.kImage A l₁ f₁) = projectionDimension (D.kImage A l₂ f₂) := by
  classical
  let _ := D.toLTKStructure
  -- the bijection between the images
  let h : (Fin l₁ → D.kSubstructure) → Fin l₂ → D.kSubstructure := fun Y =>
    if hY : ∃ x ∈ A, ∀ j, (Y j : M) = f₁ x (Sum.inr j) then
      fun j => ⟨f₂ hY.choose (Sum.inr j), h₂.2.2 _ hY.choose_spec.1 j⟩
    else 0
  -- `h` sends the image point of `x` to the image point of `x`
  have hh : ∀ x ∈ A, ∀ Y : Fin l₁ → D.kSubstructure, (∀ j, (Y j : M) = f₁ x (Sum.inr j)) →
      ∀ j, (h Y j : M) = f₂ x (Sum.inr j) := by
    intro x hx Y hY j
    have hex : ∃ x ∈ A, ∀ j, (Y j : M) = f₁ x (Sum.inr j) := ⟨x, hx, hY⟩
    have hx' : hex.choose = x := h₁.2.1 hex.choose_spec.1 hx
      (eq_of_inr_eq fun i => (hex.choose_spec.2 i).symm.trans (hY i))
    simp only [h, dite_eq_left_of_eq_true (eq_true hex)]
    rw [hx']
  have hbij : Set.BijOn h (D.kImage A l₁ f₁) (D.kImage A l₂ f₂) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro Y ⟨x, hx, hY⟩
      exact ⟨x, hx, hh x hx Y hY⟩
    · rintro Y ⟨x, hx, hY⟩ Y' ⟨x', hx', hY'⟩ hYY'
      have hxx' : x = x' := h₂.2.1 hx hx' (eq_of_inr_eq fun j => by
        rw [← hh x hx Y hY j, ← hh x' hx' Y' hY' j, hYY'])
      subst hxx'
      funext j
      exact Subtype.ext ((hY j).trans (hY' j).symm)
    · rintro Z ⟨x, hx, hZ⟩
      let Y : Fin l₁ → D.kSubstructure := fun j => ⟨f₁ x (Sum.inr j), h₁.2.2 x hx j⟩
      refine ⟨Y, ⟨x, hx, fun j => rfl⟩, ?_⟩
      funext j
      exact Subtype.ext ((hh x hx Y (fun j => rfl) j).trans (hZ j).symm)
  -- the graph of `h` on the first image
  have hgraph : D.EDef {z : Fin (l₁ + l₂) → D.kSubstructure |
      (fun i => z (Fin.castAdd l₂ i)) ∈ D.kImage A l₁ f₁ ∧
      (fun j => z (Fin.natAdd l₁ j)) = h (fun i => z (Fin.castAdd l₂ i))} := by
    let F : (Fin n → M) → Fin 0 ⊕ Fin (l₁ + l₂) → M := fun x =>
      Sum.elim Fin.elim0 (Fin.append (fun i => f₁ x (Sum.inr i)) (fun j => f₂ x (Sum.inr j)))
    have hF : (Set.univ : Set M).Definable (LTK L)
        {v : Fin n ⊕ (Fin 0 ⊕ Fin (l₁ + l₂)) → M | v ∘ Sum.inr = F (v ∘ Sum.inl)} := by
      let σ₁ : Fin n ⊕ (Fin 0 ⊕ Fin l₁) → Fin n ⊕ (Fin 0 ⊕ Fin (l₁ + l₂)) :=
        Sum.map id (Sum.map id (Fin.castAdd l₂))
      let σ₂ : Fin n ⊕ (Fin 0 ⊕ Fin l₂) → Fin n ⊕ (Fin 0 ⊕ Fin (l₁ + l₂)) :=
        Sum.map id (Sum.map id (Fin.natAdd l₁))
      convert (h₁.1.preimage_comp σ₁).inter (h₂.1.preimage_comp σ₂) using 1
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · intro hv
        refine ⟨eq_of_inr_eq fun i => ?_, eq_of_inr_eq fun j => ?_⟩
        · show v (Sum.inr (Sum.inr (Fin.castAdd l₂ i))) = f₁ (v ∘ Sum.inl) (Sum.inr i)
          simpa [F] using congrFun hv (Sum.inr (Fin.castAdd l₂ i))
        · show v (Sum.inr (Sum.inr (Fin.natAdd l₁ j))) = f₂ (v ∘ Sum.inl) (Sum.inr j)
          simpa [F] using congrFun hv (Sum.inr (Fin.natAdd l₁ j))
      · rintro ⟨hv₁, hv₂⟩
        funext s
        rcases s with e | k
        · exact e.elim0
        · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
          · have h1 : v (Sum.inr (Sum.inr (Fin.castAdd l₂ i))) = f₁ (v ∘ Sum.inl) (Sum.inr i) :=
              congrFun hv₁ (Sum.inr i)
            simpa [F] using h1
          · have h2 : v (Sum.inr (Sum.inr (Fin.natAdd l₁ j))) = f₂ (v ∘ Sum.inl) (Sum.inr j) :=
              congrFun hv₂ (Sum.inr j)
            simpa [F] using h2
    convert D.edef_kImage hMS hA h58 h328 hcell hTc hres hval hAd hF using 2
    ext z
    simp only [kImage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨x, hx, hz₁⟩, hz₂⟩
      refine ⟨x, hx, fun k => ?_⟩
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simpa [F] using hz₁ i
      · have := congrArg (fun Y : Fin l₂ → D.kSubstructure => (Y j : M)) hz₂
        rw [hh x hx _ hz₁ j] at this
        simpa [F] using this
    · rintro ⟨x, hx, hz⟩
      have hz₁ : ∀ i, (z (Fin.castAdd l₂ i) : M) = f₁ x (Sum.inr i) := fun i => by
        simpa [F] using hz (Fin.castAdd l₂ i)
      refine ⟨⟨x, hx, hz₁⟩, ?_⟩
      funext j
      apply Subtype.ext
      rw [hh x hx _ hz₁ j]
      simpa [F] using hz (Fin.natAdd l₁ j)
  exact hdim M D _ _ h (D.edef_kImage hMS hA h58 h328 hcell hTc hres hval hAd h₁.1)
    (D.edef_kImage hMS hA h58 h328 hcell hTc hres hval hAd h₂.1) hgraph hbij

open Classical in
/-- **Remark 2.21 (d)**: the o-minimal dimension `dim_K(A)`, the dimension in `K` of the image of
`A` under a definable injection of `A` into a power of `K`, chosen once and for all; `0` if there is
none. By `remark_2_21_d_dim` it is meaningful for nonempty definable `A` with `dim(A) = 0`. -/
@[expose] noncomputable def dimK (A : Set (Fin n → M)) : ℕ :=
  if h : ∃ (l : ℕ) (f : (Fin n → M) → Fin 0 ⊕ Fin l → M), D.IsDefInj A 0 l f then
    letI : TopologicalSpace D.kSubstructure := Preorder.topology _
    projectionDimension (D.kImage A h.choose h.choose_spec.choose)
  else 0

/-- **Remark 2.21 (d)**: for a nonempty definable `A` with `dim(A) = 0`, `A` has a definable
injection into a power of `K` (Remark 2.21 (c)), and `dim_K(A)` is the dimension in `K` of the image
of `A` under every such injection. In the setting `DimHyp`; assumes the cited inputs of Remark 2.14
and `OminimalDimInvariant`. -/
theorem remark_2_21_d_dim (H : D.DimHyp) (hMS : MarkerSteinhornTame.{u, u, u} T hT.terms)
    (hA : TheoremA hT hexp) (h58 : Prop58b hT hexp) (h328 : Lemma328 hT hexp)
    (hcell : CellCover T hT.terms) (hdim : OminimalDimInvariant hT hexp) {A : Set (Fin n → M)}
    (hAd : letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L) A) (hne : A.Nonempty)
    (h0 : D.dimDef A = 0) :
    (∃ (l : ℕ) (f : (Fin n → M) → Fin 0 ⊕ Fin l → M), D.IsDefInj A 0 l f) ∧
      ∀ (l : ℕ) (f : (Fin n → M) → Fin 0 ⊕ Fin l → M), D.IsDefInj A 0 l f →
        letI : TopologicalSpace D.kSubstructure := Preorder.topology _
        D.dimK A = projectionDimension (D.kImage A l f) := by
  obtain ⟨Tconvex, hTc⟩ := H.qe
  have hex := (remark_2_21_c H hAd hne).mp h0
  refine ⟨hex, fun l f hf => ?_⟩
  rw [dimK, dite_eq_left_of_eq_true (eq_true hex)]
  exact D.remark_2_21_d_isDefInj hMS hA h58 h328 hcell hTc H.res H.val hdim hAd
    hex.choose_spec.choose_spec hf

end TKVFModel

end PseudoExp.Section2
