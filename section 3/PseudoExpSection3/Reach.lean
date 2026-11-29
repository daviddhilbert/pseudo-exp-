module

public import PseudoExpSection3.Dcl

/-!
# Successive special bijections, and functions that are locally `L_TRV`-definable

The proof of Lemma 3.4 builds its special bijection in many rounds: each round applies a special
bijection, with new regularization slots, to the image of the previous rounds. This file sets up
that bookkeeping.

* `LocL S X h`: `h` is definable over `S`, and on each polydisc `𝔮` of `X` it agrees with a
  function that is `L_TRV`-definable over `S ∪ KΔ(𝔮)`. This is the hypothesis of the compactness
  step of Lemma 3.4 (`key_lemma`), see `LocL.graph`.
* `Reach S X Y φ`: `Y` is reached from `X` by successive special bijections, each in append form
  and valid over `S` on the image of the previous ones with fresh zero slots; `φ` is the composite
  map.
* `Reach.locL`: along such a sequence, a function that is locally `L_TRV`-definable on `X` becomes
  one on `Y` (via Remark 3.3 (4), `Valid.cDefOn_stepGraph`). `Reach.tkFun1` does the same for
  definability over `S`.
-/

public section

set_option linter.unusedSectionVars false

namespace FirstOrder.Language.Calc

open Set

variable {L' : Language} {M : Type*} [L'.Structure M] {P : Set M}

/-- Pulling a definable function back along a definable relation: if `G` and `f` are definable,
there is a definable `g` with `g u = f x` whenever `x` is the only point with `(u, x) ∈ G`. -/
theorem defFun1_pull [Zero M] {α β : Type*} [Finite α] [Finite β] {G : Set (α ⊕ β → M)}
    (hG : P.Definable L' G) {f : (β → M) → M} (hf : DefFun1 L' P f)
    (h0 : DefFun1 L' P fun _ : α → M => (0 : M)) :
    ∃ g : (α → M) → M, DefFun1 L' P g ∧ ∀ (u : α → M) (x : β → M), Sum.elim u x ∈ G →
      (∀ x', Sum.elim u x' ∈ G → x' = x) → g u = f x := by
  classical
  let R : Set (α ⊕ Unit → M) :=
    {w | ∃ x : β → M, Sum.elim (w ∘ Sum.inl) x ∈ G ∧ w (Sum.inr ()) = f x}
  have hR : P.Definable L' R := by
    have h1 : P.Definable L' {v : (α ⊕ Unit) ⊕ β → M |
        Sum.elim (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inr) ∈ G} :=
      definable_congr (hG.preimage_comp (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)) fun v => by
        simp only [mem_ofPred_eq, mem_preimage]
        constructor <;> intro h <;> convert h using 2 <;> funext z <;> rcases z with z | z <;> rfl
    have h2 : P.Definable L' {v : (α ⊕ Unit) ⊕ β → M |
        v (Sum.inl (Sum.inr ())) = f (v ∘ Sum.inr)} :=
      definable_congr (Set.Definable.preimage_comp
        (Sum.elim Sum.inr (fun _ => Sum.inl (Sum.inr ())) : β ⊕ Unit → (α ⊕ Unit) ⊕ β) hf)
        fun v => Iff.rfl
    exact definable_exists' (R := fun (w : α ⊕ Unit → M) (x : β → M) =>
      Sum.elim (w ∘ Sum.inl) x ∈ G ∧ w (Sum.inr ()) = f x) (h1.inter h2)
  refine ⟨_, defFun1_uniqueOrZero hR h0, fun u x hux huniq => ?_⟩
  have hex : ∃! v, Sum.elim u (fun _ => v) ∈ R := by
    refine ⟨f x, ⟨x, hux, rfl⟩, fun v ⟨x', hx', hv⟩ => ?_⟩
    rw [huniq x' hx'] at hv
    exact hv
  rw [dite_cond_eq_true (eq_true hex)]
  obtain ⟨x', hx', hv⟩ := hex.exists.choose_spec
  rw [huniq x' hx'] at hv
  exact hv

end FirstOrder.Language.Calc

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

/-! ### Points, padding -/

theorem mem_hullPolydisc_of_lgv_eq {n : ℕ} {X : Set (Fin n → M)} {y y' : Fin n → M}
    (hy' : y' ∈ X) (h : D.lgv y' = D.lgv y) : y' ∈ D.hullPolydisc X y :=
  ⟨h, fun _ hi => hi y' hy' h⟩

theorem lgv_padPt {K : ℕ} (ℓ : ℕ) (x : Fin K → M) : D.lgv (padPt ℓ x) = padPt ℓ (D.lgv x) := by
  funext q
  refine Fin.addCases (fun i => ?_) (fun k => ?_) q
  · simp [lgv, padPt]
  · simp [lgv, padPt, D.lg_zero]

theorem padPt_unpad {K ℓ : ℕ} {z : Fin (K + ℓ) → M} (h : ∀ k, z (Fin.natAdd K k) = 0) :
    padPt ℓ (unpad ℓ z) = z := by
  funext q
  refine Fin.addCases (fun i => ?_) (fun k => ?_) q
  · simp [padPt, unpad]
  · simp [padPt, h k]

/-- Zero slots appended to an `RV`-pullback give an `RV`-pullback. -/
theorem isRVPullback_padTo {K : ℕ} {X : Set (Fin K → M)} (hX : D.IsRVPullback X) (ℓ : ℕ) :
    D.IsRVPullback (padTo ℓ X) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨F, hF⟩ := hX x hx
  refine ⟨Fin.castAdd ℓ '' F ∪ Set.range (Fin.natAdd K), ?_⟩
  have hlx : ∀ j, D.lgv (padPt ℓ x) (Fin.castAdd ℓ j) = D.lgv x j := fun j => by
    rw [lgv_padPt]; simp [padPt]
  have hl0 : ∀ k, D.lgv (padPt ℓ x) (Fin.natAdd K k) = 0 := fun k => by
    rw [lgv_padPt]; simp [padPt]
  ext z
  constructor
  · rintro ⟨⟨x', hx', rfl⟩, hl⟩
    have hl' : D.lgv x' = D.lgv x := by
      have := congrArg (unpad ℓ) hl
      simpa [lgv_padPt] using this
    have hx'F : x' ∈ D.rvPolydisc (D.lgv x) F := hF ▸ ⟨hx', hl'⟩
    refine ⟨hl, ?_⟩
    rintro q (⟨j, hj, rfl⟩ | ⟨k, rfl⟩)
    · rw [hlx]; simpa [padPt] using hx'F.2 j hj
    · rw [hl0]; simp [padPt]
  · rintro ⟨hl, hfr⟩
    have hz0 : ∀ k, z (Fin.natAdd K k) = 0 := fun k => by
      rw [hfr _ (Or.inr ⟨k, rfl⟩), hl0]
    have hl' : D.lgv (unpad ℓ z) = D.lgv x := by
      funext j
      have := congrFun hl (Fin.castAdd ℓ j)
      rw [hlx] at this
      simpa [lgv, unpad] using this
    have hmem : unpad ℓ z ∈ D.rvPolydisc (D.lgv x) F := by
      refine ⟨hl', fun j hj => ?_⟩
      have := hfr _ (Or.inl ⟨j, hj, rfl⟩)
      rw [hlx] at this
      simpa [unpad] using this
    rw [← hF] at hmem
    exact ⟨⟨unpad ℓ z, hmem.1, padPt_unpad hz0⟩, hl⟩

/-! ### Pulling back along definable maps -/

theorem tkDef_eqV {α β : Type*} [Finite α] [Finite β] {P : Set M} {F G : (α → M) → (β → M)}
    (hF : D.TKFunV P F) (hG : D.TKFunV P G) : D.TKDef P {u | F u = G u} := by
  refine (tkDef_iInter fun j => tkDef_eq (hF.coord j) (hG.coord j)).congr ?_
  ext u
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  exact ⟨fun h => funext h, fun h j => congrFun h j⟩

/-- A function definable over `S`, transported along a definable map injective on `X`. -/
theorem tkFun1_transport {S : Set M} {K K' : ℕ} {X : Set (Fin K → M)} (hX : D.TKDef S X)
    {φ : (Fin K → M) → (Fin K' → M)} (hφ : D.TKFunV S φ) (hinj : Set.InjOn φ X)
    {g : (Fin K → M) → M} (hg : D.TKFun1 S g) :
    ∃ g' : (Fin K' → M) → M, D.TKFun1 S g' ∧ ∀ x ∈ X, g' (φ x) = g x := by
  let _ := D.toLTKStructure
  let G : Set (Fin K' ⊕ Fin K → M) := {w | w ∘ Sum.inr ∈ X ∧ φ (w ∘ Sum.inr) = w ∘ Sum.inl}
  have hG : D.TKDef S G :=
    ((hX.preimage_comp Sum.inr).inter
      (tkDef_eqV ((tkFunV_comp_map Sum.inr).comp hφ) (tkFunV_comp_map Sum.inl))).congr rfl
  obtain ⟨g', hg', hval⟩ := defFun1_pull hG hg (tkFun1_zero' (D := D))
  exact ⟨g', hg', fun x hx => hval (φ x) x ⟨hx, rfl⟩ fun x' ⟨hx', he⟩ => hinj hx' hx he⟩

/-! ### Locally `L_TRV`-definable functions -/

variable (D) in
/-- `h` is definable over `S`, and on each polydisc `𝔮` of `X` it agrees with a function that is
`L_TRV`-definable over `S ∪ KΔ(𝔮)`. (On `X`, the polydisc of `y` is the set of points with the
`lg`-data of `y`.) -/
@[expose] def LocL (S : Set M) {K : ℕ} (X : Set (Fin K → M)) (h : (Fin K → M) → M) : Prop :=
  D.TKFun1 S h ∧ ∀ y ∈ X, ∃ μ : (Fin K → M) → M, D.CFun1 (S ∪ D.KΔof S (D.lgv y)) μ ∧
    ∀ y' ∈ X, D.lgv y' = D.lgv y → μ y' = h y'

section LocL

variable {S : Set M} {K : ℕ} {X : Set (Fin K → M)} {g g' : (Fin K → M) → M}

theorem LocL.congr (h : D.LocL S X g) (e : ∀ x ∈ X, g x = g' x) (hg' : D.TKFun1 S g') :
    D.LocL S X g' := by
  refine ⟨hg', fun y hy => ?_⟩
  obtain ⟨μ, hμ, hag⟩ := h.2 y hy
  exact ⟨μ, hμ, fun y' hy' hl => (hag y' hy' hl).trans (e y' hy')⟩

theorem locL_const {c : M} (hc : c ∈ S) : D.LocL S X (fun _ => c) :=
  ⟨tkFun1_const hc, fun _ _ => ⟨fun _ => c, cFun1_const (Or.inl hc), fun _ _ _ => rfl⟩⟩

theorem locL_var (i : Fin K) : D.LocL S X (fun x => x i) :=
  ⟨tkFun1_var i, fun _ _ => ⟨fun x => x i, cFun1_var i, fun _ _ _ => rfl⟩⟩

theorem LocL.funMap {k : ℕ} (f : L.Functions k) {gs : Fin k → (Fin K → M) → M}
    (hg : ∀ i, D.LocL S X (gs i)) :
    D.LocL S X (fun x => Structure.funMap f fun i => gs i x) := by
  refine ⟨TKFun1.funMapL f fun i => (hg i).1, fun y hy => ?_⟩
  choose μ hμ hag using fun i => (hg i).2 y hy
  exact ⟨fun x => Structure.funMap f fun i => μ i x, CFun1.funMap f hμ,
    fun y' hy' hl => by simp only [hag _ y' hy' hl]⟩

/-- The graph of a locally `L_TRV`-definable function on a polydisc of an `RV`-pullback, in the
form that `key_lemma` takes. -/
theorem LocL.graph (h : D.LocL S X g) (hX : D.IsRVPullback X) {y : Fin K → M} (hy : y ∈ X) :
    D.CDefOn (S ∪ D.KΔof S (D.lgv y))
      {v : Fin (K + 1) → M | Fin.init v ∈ D.hullPolydisc X y ∧ v (Fin.last K) = g (Fin.init v)} := by
  obtain ⟨μ, hμ, hag⟩ := h.2 y hy
  have hP : ∀ i, D.lgv y i ∈ S ∪ D.KΔof S (D.lgv y) :=
    fun i => Or.inr (mem_KΔof (D.lgv_mem_KΔ y) i)
  have h1 := cDefOn_hullPolydisc (A := X) hP (Fin.castSucc : Fin K → Fin (K + 1))
  have h2 : D.CDefOn (S ∪ D.KΔof S (D.lgv y))
      {v : Fin (K + 1) → M | v (Fin.last K) = μ (Fin.init v)} :=
    (CDefOn.preimage_comp (Sum.elim Fin.castSucc (fun _ => Fin.last K) :
      Fin K ⊕ Unit → Fin (K + 1)) hμ).congr rfl
  refine (h1.inter h2).congr ?_
  ext v
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2.trans (hag _ (hX.hullPolydisc_subset hy h1) h1.1)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2.trans (hag _ (hX.hullPolydisc_subset hy h1) h1.1).symm⟩

/-- Zero slots appended. -/
theorem LocL.padTo (h : D.LocL S X g) (ℓ : ℕ) :
    D.LocL S (padTo ℓ X) (fun z => g (unpad ℓ z)) := by
  refine ⟨(h.1.comp_vec (g := fun i z => z (Fin.castAdd ℓ i)) fun i => tkFun1_var _).congr
    fun z => rfl, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨μ, hμ, hag⟩ := h.2 x hx
  have hsub : S ∪ D.KΔof S (D.lgv x) ⊆ S ∪ D.KΔof S (D.lgv (padPt ℓ x)) :=
    Set.union_subset_union_right _ (KΔof_mono fun i => Or.inr ⟨Fin.castAdd ℓ i, by
      rw [lgv_padPt]; simp [padPt]⟩)
  have hμ' : D.CFun1 (S ∪ D.KΔof S (D.lgv (padPt ℓ x))) μ := CDefOn.mono hμ hsub
  refine ⟨fun z => μ (unpad ℓ z), (hμ'.comp_vec (g := fun i z => z (Fin.castAdd ℓ i))
    fun i => cFun1_var _).congr fun z => rfl, ?_⟩
  rintro _ ⟨x', hx', rfl⟩ hl
  simp only [unpad_padPt]
  refine hag x' hx' ?_
  have := congrArg (unpad ℓ) hl
  simpa [lgv_padPt] using this

/-- **Transport along a special bijection** (Remark 3.3 (4)). If `g` is locally
`L_TRV`-definable on an `RV`-pullback `X` and `cs` is valid on `X`, then `g ∘ cs⁻¹` is locally
`L_TRV`-definable on the image. -/
theorem LocL.chain (hX : D.TKDef S X) (hXpb : D.IsRVPullback X) {cs : List (SComp M K)}
    (hcs : D.Valid S X cs) (h : D.LocL S X g) :
    ∃ g', D.LocL S (D.chainFun cs '' X) g' ∧ ∀ x ∈ X, g' (D.chainFun cs x) = g x := by
  have hgeo := hcs.geoValid
  obtain ⟨g', hg', hval⟩ := tkFun1_transport hX hcs.tkFunV_chainFun hgeo.injOn h.1
  refine ⟨g', ⟨hg', ?_⟩, hval⟩
  rintro _ ⟨x₀, hx₀, rfl⟩
  obtain ⟨μ, hμ, hag⟩ := h.2 x₀ hx₀
  have hμP : D.CFun1 (S ∪ D.KΔof S (D.lgv (D.chainFun cs x₀))) μ :=
    CDefOn.mono hμ (Set.union_subset_union_right _ (KΔof_mono_chainFun hgeo hx₀))
  have hG := hcs.cDefOn_stepGraph hXpb hx₀
  have h0 : (0 : M) ∈ S ∪ D.KΔof S (D.lgv (D.chainFun cs x₀)) := Or.inr (zero_mem_KΔof S _)
  let _ := convexStructure D.valuationSubring L
  obtain ⟨μ', hμ', hval'⟩ := defFun1_pull hG hμP (cFun1_const h0)
  refine ⟨μ', hμ', ?_⟩
  rintro _ ⟨x', hx', rfl⟩ hl
  have hl' : D.lgv x' = D.lgv x₀ := hgeo.lgv_eq_of_lgv_eq hx' hx₀ hl
  have hmem : Sum.elim (D.chainFun cs x') x' ∈
      D.stepGraph X (D.chainFun cs '' X) x₀ (D.chainFun cs x₀) (D.chainFun cs) :=
    ⟨mem_hullPolydisc_of_lgv_eq hx' hl', mem_hullPolydisc_of_lgv_eq ⟨x', hx', rfl⟩ hl, rfl⟩
  rw [hval' _ x' hmem fun x'' hx'' =>
    hgeo.injOn (hXpb.hullPolydisc_subset hx₀ hx''.1) hx' hx''.2.2, hag x' hx' hl', hval x' hx']

end LocL

/-! ### Successive special bijections -/

variable (D) in
/-- `Y` is reached from `X` by successive special bijections: each is in append form and valid
over `S` on the image of the previous ones followed by fresh zero slots. `φ` is the composite. -/
inductive Reach (S : Set M) {K : ℕ} (X : Set (Fin K → M)) :
    {K' : ℕ} → Set (Fin K' → M) → ((Fin K → M) → (Fin K' → M)) → Prop
  | refl : Reach S X X id
  | step {K' : ℕ} {Y : Set (Fin K' → M)} {φ : (Fin K → M) → (Fin K' → M)} {ℓ : ℕ}
      {cs : List (SComp M (K' + ℓ))} :
      Reach S X Y φ → AppendForm cs → D.Valid S (padTo ℓ Y) cs →
      Reach S X (D.chainFun cs '' padTo ℓ Y) (D.chainFun cs ∘ padPt ℓ ∘ φ)

namespace Reach

variable {S : Set M} {K K' : ℕ} {X : Set (Fin K → M)} {Y : Set (Fin K' → M)}
  {φ : (Fin K → M) → (Fin K' → M)}

theorem image (h : D.Reach S X Y φ) : Y = φ '' X := by
  induction h with
  | refl => exact (Set.image_id X).symm
  | step hR hAF hcs ih =>
    rw [ih]
    simp only [padTo, Set.image_image]
    rfl

theorem mem (h : D.Reach S X Y φ) {x : Fin K → M} (hx : x ∈ X) : φ x ∈ Y := by
  rw [h.image]; exact Set.mem_image_of_mem φ hx

theorem tkDef (h : D.Reach S X Y φ) (hX : D.TKDef S X) : D.TKDef S Y := by
  induction h with
  | refl => exact hX
  | step hR hAF hcs ih => exact TKFunV.image' hcs.tkFunV_chainFun (tkDef_padTo ih _)

theorem isRVPullback (h : D.Reach S X Y φ) (hX : D.IsRVPullback X) : D.IsRVPullback Y := by
  induction h with
  | refl => exact hX
  | step hR hAF hcs ih => exact hcs.geoValid.isRVPullback_image (isRVPullback_padTo ih _)

theorem tkFunV (h : D.Reach S X Y φ) : D.TKFunV S φ := by
  induction h with
  | refl => exact tkFunV_comp_map id
  | step hR hAF hcs ih => exact (ih.comp (tkFunV_padPt _)).comp hcs.tkFunV_chainFun

/-- The composite is injective on `X`, and its `lg`-data determine the `lg`-data of the point. -/
theorem injOn_lgv (h : D.Reach S X Y φ) : Set.InjOn φ X ∧
    ∀ x ∈ X, ∀ x' ∈ X, D.lgv (φ x) = D.lgv (φ x') → D.lgv x = D.lgv x' := by
  induction h with
  | refl => exact ⟨Set.injOn_id X, fun _ _ _ _ h => h⟩
  | @step K₁ Y₁ φ₁ ℓ cs hR hAF hcs ih =>
    obtain ⟨hinj, hlgv⟩ := ih
    have hmem : ∀ x ∈ X, padPt ℓ (φ₁ x) ∈ padTo ℓ Y₁ := fun x hx => ⟨_, hR.mem hx, rfl⟩
    refine ⟨fun x hx x' hx' he => ?_, fun x hx x' hx' he => ?_⟩
    · have := hcs.geoValid.injOn (hmem x hx) (hmem x' hx') he
      exact hinj hx hx' (by simpa using congrArg (unpad _) this)
    · have := hcs.geoValid.lgv_eq_of_lgv_eq (hmem x hx) (hmem x' hx') he
      refine hlgv x hx x' hx' ?_
      rw [lgv_padPt, lgv_padPt] at this
      simpa using congrArg (unpad _) this

theorem trans {K'' : ℕ} {Z : Set (Fin K'' → M)} {ψ : (Fin K' → M) → (Fin K'' → M)}
    (h₁ : D.Reach S X Y φ) (h₂ : D.Reach S Y Z ψ) : D.Reach S X Z (ψ ∘ φ) := by
  induction h₂ with
  | refl => exact h₁
  | step _ hAF hcs ih => exact ih.step hAF hcs

/-- Transport of a locally `L_TRV`-definable function along successive special bijections. -/
theorem locL (h : D.Reach S X Y φ) (hX : D.TKDef S X) (hXpb : D.IsRVPullback X)
    {g : (Fin K → M) → M} (hg : D.LocL S X g) :
    ∃ g', D.LocL S Y g' ∧ ∀ x ∈ X, g' (φ x) = g x := by
  induction h with
  | refl => exact ⟨g, hg, fun _ _ => rfl⟩
  | @step K₁ Y₁ φ₁ ℓ cs hR hAF hcs ih =>
    obtain ⟨g₁, hg₁, hv₁⟩ := ih
    obtain ⟨g₂, hg₂, hv₂⟩ := LocL.chain (tkDef_padTo (hR.tkDef hX) _)
      (isRVPullback_padTo (hR.isRVPullback hXpb) _) hcs (hg₁.padTo _)
    refine ⟨g₂, hg₂, fun x hx => ?_⟩
    have hmem : padPt ℓ (φ₁ x) ∈ padTo ℓ Y₁ := ⟨_, hR.mem hx, rfl⟩
    simp only [Function.comp]
    rw [hv₂ _ hmem, unpad_padPt, hv₁ x hx]

/-- Transport of a function definable over `S`. -/
theorem tkFun1 (h : D.Reach S X Y φ) (hX : D.TKDef S X) {g : (Fin K → M) → M}
    (hg : D.TKFun1 S g) : ∃ g', D.TKFun1 S g' ∧ ∀ x ∈ X, g' (φ x) = g x :=
  tkFun1_transport hX h.tkFunV h.injOn_lgv.1 hg

end Reach

end TKVFModel

end PseudoExp.Section2
