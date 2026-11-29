module

public import PseudoExpSection3.Cor35

/-!
# Lemma 3.7

**Lemma 3.7.** If `τ : VF^n → VF` is a definable function instead of a term, then the conclusion of
Lemma 3.4 still holds.

The proof follows the manuscript. By Corollary 2.15, `τ` is given piecewise by finitely many terms
with parameters from `S` (`Hyp34.terms_cover`: Corollary 2.15 pointwise, `exists_term_eq_TKVF`,
and compactness). By Corollary 3.5 in ambient form, after successive special bijections every
piece is a union of polydiscs of the image (`Hyp34.sepFin`); by the induction on terms of
Lemma 3.4 every term becomes locally `L_TRV`-definable; so `τ` does (`Hyp34.defFun`), and one
compactness round finishes the proof (`lemma_3_7`).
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

variable {S : Set M}

/-- The point `x` preceded by the parameters `p`. -/
theorem tkFunV_append {K k : ℕ} {p : Fin k → M} (hp : ∀ i, p i ∈ S) :
    D.TKFunV S fun x : Fin K → M => Fin.append p x := by
  refine tkFunV_of_coords fun q => ?_
  induction q using Fin.addCases with
  | left i => exact (tkFun1_const (hp i)).congr fun x => by simp
  | right j => exact (tkFun1_var j).congr fun x => by simp

/-- **Corollary 2.15, with parameters, by compactness.** A function definable over `S` is given
piecewise by finitely many `L_TK`-terms with parameters from `S`. -/
theorem Hyp34.terms_cover (H : D.Hyp34 S) {K : ℕ} {τ : (Fin K → M) → M} (hτ : D.TKFun1 S τ) :
    ∃ (k : ℕ) (p : Fin k → M), (∀ i, p i ∈ S) ∧ ∃ (m : ℕ) (ts : Fin m → (LTK L).Term (Fin (k + K))),
      ∀ x, ∃ i, τ x = (letI := D.toLTKStructure; (ts i).realize (Fin.append p x)) := by
  obtain ⟨Tc, hTc⟩ := H.tconvex
  obtain ⟨κ, hsat, hSκ⟩ := H.sat
  obtain ⟨k, p, hp, φ, hφ⟩ := tkDef_exists_params hτ
  let _ := D.toLTKStructure
  -- the graph of `τ` as a formula in `Option (Fin (k + K))`
  let g : Fin k ⊕ (Fin K ⊕ Unit) → Option (Fin (k + K)) :=
    Sum.elim (fun i => some (Fin.castAdd K i)) (Sum.elim (fun j => some (Fin.natAdd k j))
      (fun _ => none))
  let ψ : (LTK L).Formula (Option (Fin (k + K))) := φ.relabel g
  have hψ : ∀ (x : Fin K → M) (y : M),
      ψ.Realize (fun o => o.elim y (Fin.append p x)) ↔ y = τ x := by
    intro x y
    have e : (fun o : Option (Fin (k + K)) => o.elim y (Fin.append p x)) ∘ g =
        Sum.elim p (Sum.elim x (fun _ => y)) := by
      funext c
      rcases c with i | j | _ <;> simp [g]
    have h1 : Sum.elim x (fun _ => y) ∈
        {v : Fin K ⊕ Unit → M | v (Sum.inr ()) = τ (v ∘ Sum.inl)} ↔ y = τ x := Iff.rfl
    rw [Formula.realize_relabel, e, ← h1, hφ]
    rfl
  -- pointwise, by Corollary 2.15
  have hpt : ∀ x : Fin K → M, ∃ t : (LTK L).Term (Fin (k + K)), x ∈
      {x : Fin K → M | τ x = t.realize (Fin.append p x)} := by
    intro x
    obtain ⟨t, ht⟩ := exists_term_eq_TKVF hT hexp hTc H.res H.val D.models_TKVF ψ
      (Fin.append p x) (τ x) ((hψ x (τ x)).mpr rfl) (fun y' hy' => (hψ x y').mp hy')
    exact ⟨t, ht.symm⟩
  -- compactness
  have hV : ∀ t : (LTK L).Term (Fin (k + K)),
      D.TKDef S {x : Fin K → M | τ x = t.realize (Fin.append p x)} :=
    fun t => tkDef_eq hτ ((tkFun1_term t).comp_vecV (tkFunV_append hp))
  obtain ⟨s, hs⟩ : ∃ s : Finset ((LTK L).Term (Fin (k + K))), (Set.univ : Set (Fin K → M)) ⊆
      ⋃ t ∈ s, {x : Fin K → M | τ x = t.realize (Fin.append p x)} := by
    letI := D.toLTKStructure
    exact exists_finite_subcover hsat hSκ tkDef_univ hV fun x _ => by
      obtain ⟨t, ht⟩ := hpt x
      exact Set.mem_iUnion.mpr ⟨t, ht⟩
  refine ⟨k, p, hp, s.card, fun i => (s.equivFin.symm i).1, fun x => ?_⟩
  obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  refine ⟨s.equivFin ⟨t, ht⟩, ?_⟩
  simp only [_root_.Equiv.symm_apply_apply]
  exact hxt

/-- **Finitely many separations at once** (Corollary 3.5, ambient form, repeated). -/
theorem Hyp34.sepFin (H : D.Hyp34 S) {K : ℕ} {B : Set (Fin K → M)} (hB : D.TKDef S B)
    (hBpb : D.IsRVPullback B) {m : ℕ} {Xs : Fin m → Set (Fin K → M)}
    (hXs : ∀ i, D.TKDef S (Xs i)) :
    ∃ (K' : ℕ) (Y : Set (Fin K' → M)) (φ : (Fin K → M) → (Fin K' → M)), D.Reach S B Y φ ∧
      ∀ i, ∀ z ∈ B, ∀ z' ∈ B, D.lgv (φ z) = D.lgv (φ z') → (z ∈ Xs i ↔ z' ∈ Xs i) := by
  induction m with
  | zero => exact ⟨K, B, id, Reach.refl, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨K₁, Y₁, φ₁, hR₁, hs₁⟩ := ih (Xs := fun i => Xs i.castSucc) fun i => hXs _
    have hY₁ := hR₁.tkDef hB
    have hY₁pb := hR₁.isRVPullback hBpb
    -- the last set, read on `Y₁`
    have hX' : D.TKDef S (φ₁ '' (B ∩ Xs (Fin.last m))) :=
      TKFunV.image' hR₁.tkFunV (hB.inter (hXs _))
    obtain ⟨K₂, Y₂, φ₂, hR₂, hs₂⟩ := H.sep hY₁ hY₁pb hX'
    refine ⟨K₂, Y₂, φ₂ ∘ φ₁, hR₁.trans hR₂, fun i z hz z' hz' hl => ?_⟩
    have hl₁ : D.lgv (φ₁ z) = D.lgv (φ₁ z') := hR₂.injOn_lgv.2 _ (hR₁.mem hz) _ (hR₁.mem hz') hl
    refine Fin.lastCases ?_ (fun j => hs₁ j z hz z' hz' hl₁) i
    have hmem : ∀ x ∈ B, (x ∈ Xs (Fin.last m) ↔ φ₁ x ∈ φ₁ '' (B ∩ Xs (Fin.last m))) := by
      intro x hx
      refine ⟨fun h => ⟨x, ⟨hx, h⟩, rfl⟩, ?_⟩
      rintro ⟨x', ⟨hx'B, hx'X⟩, he⟩
      rwa [← hR₁.injOn_lgv.1 hx'B hx he]
    rw [hmem z hz, hmem z' hz']
    exact hs₂ _ (hR₁.mem hz) _ (hR₁.mem hz') hl

/-- **A definable function becomes locally `L_TRV`-definable.** For a function `τ` definable over
`S` and an `S`-definable `RV`-pullback `X`, there are successive special bijections after which `τ`
is locally `L_TRV`-definable on the image. -/
theorem Hyp34.defFun (H : D.Hyp34 S) {K : ℕ} {X : Set (Fin K → M)} (hX : D.TKDef S X)
    (hXpb : D.IsRVPullback X) {τ : (Fin K → M) → M} (hτ : D.TKFun1 S τ) :
    ∃ (K' : ℕ) (Y : Set (Fin K' → M)) (φ : (Fin K → M) → (Fin K' → M)), D.Reach S X Y φ ∧
      ∃ g, D.LocL S Y g ∧ ∀ x ∈ X, g (φ x) = τ x := by
  obtain ⟨k, p, hp, m, ts, hcov⟩ := H.terms_cover hτ
  let _ := D.toLTKStructure
  -- the pieces where `τ` is given by one term
  let Xs : Fin m → Set (Fin K → M) := fun i => {x | τ x = (ts i).realize (Fin.append p x)}
  have hXs : ∀ i, D.TKDef S (Xs i) :=
    fun i => tkDef_eq hτ ((tkFun1_term (ts i)).comp_vecV (tkFunV_append hp))
  obtain ⟨K₁, Y₁, φ₁, hR₁, hs⟩ := H.sepFin hX hXpb hXs
  have hY₁ := hR₁.tkDef hX
  have hY₁pb := hR₁.isRVPullback hXpb
  -- the variables of the terms: parameters and coordinates
  let u : Fin (k + K) → (Fin K → M) → M := fun q x => Fin.append p x q
  have hu : ∀ q, D.LocL S X (u q) := by
    intro q
    induction q using Fin.addCases with
    | left i =>
      exact (locL_const (hp i)).congr (fun x _ => by simp [u])
        ((tkFun1_const (hp i)).congr fun x => by simp [u])
    | right j =>
      exact (locL_var j).congr (fun x _ => by simp [u]) ((tkFun1_var j).congr fun x => by simp [u])
  choose u' hu' hu'v using fun q => hR₁.locL hX hXpb (hu q)
  obtain ⟨K₂, Y₂, φ₂, hR₂, hgs⟩ := H.terms ts hY₁ hY₁pb u' hu'
  choose g hg hgv using hgs
  have hR := hR₁.trans hR₂
  obtain ⟨τ', hτ', hτ'v⟩ := hR.tkFun1 hX hτ
  refine ⟨K₂, Y₂, φ₂ ∘ φ₁, hR, τ', ⟨hτ', fun z hz => ?_⟩, hτ'v⟩
  rw [hR.image] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨i, hi⟩ := hcov x
  obtain ⟨μ, hμ, hag⟩ := (hg i).2 _ (hR.mem hx)
  refine ⟨μ, hμ, fun z' hz' hl => ?_⟩
  rw [hR.image] at hz'
  obtain ⟨x', hx', rfl⟩ := hz'
  have hl₁ : D.lgv (φ₁ x') = D.lgv (φ₁ x) :=
    hR₂.injOn_lgv.2 _ (hR₁.mem hx') _ (hR₁.mem hx) hl
  have hx'i : x' ∈ Xs i := (hs i x hx x' hx' hl₁.symm).mp hi
  rw [hag _ (hR.mem hx') hl, hτ'v x' hx']
  simp only [Function.comp]
  rw [hgv i _ (hR₁.mem hx')]
  have e : (fun q => u' q (φ₁ x')) = Fin.append p x' := funext fun q => hu'v q x' hx'
  rw [e]
  exact hx'i.symm

/-- **Lemma 3.7.** Let `X ⊆ VF^n` be an `S`-definable `RV`-pullback, `R` a special bijection on
`X`, and `τ : VF^n → VF` a function definable over `S`. Then there is a special bijection `T` on
`A = R(X)`, in append form and valid over `S`, such that `τ ∘ R⁻¹ ∘ T⁻¹` is `rv`-contractible.

Assumes the cited [Yin I, Corollary 5.6] (`YinCor56`) and the cited hypotheses of Section 2
(`TConvexQE`, `ResidualStep`, `ValuationalStep`); the base `S` is closed under `L_TK` with `Γ(S)`
nontrivial, and the model is `κ`-saturated with `#S < κ`. -/
theorem lemma_3_7 (hYin : D.YinCor56) {Tconvex : (convexLanguage L).Theory}
    (hTc : TConvexQE hT Tconvex) (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    (hS : TKClosed D S) (hSΓ : ∃ s ∈ S, s ≠ 0 ∧ |D.vv s| ≠ 1) {κ : Cardinal.{u}}
    (hsat : letI := D.toLTKStructure; SaturatedExtension.IsSat (L := LTK L) M κ)
    (hSκ : Cardinal.mk S < κ) {n : ℕ} {X : Set (Fin n → M)} (hX : D.TKDef S X)
    (hXpb : D.IsRVPullback X) {ℓ : ℕ} {R : List (SComp M (n + ℓ))}
    (hR : D.Valid S (padTo ℓ X) R) {τ : (Fin n → M) → M} (hτ : D.TKFun1 S τ) :
    ∃ (ℓ' : ℕ) (Tc : List (SComp M (n + ℓ + ℓ'))), AppendForm Tc ∧
      D.Valid S (padTo ℓ' (D.chainFun R '' padTo ℓ X)) Tc ∧
      ∀ z ∈ X, ∀ z' ∈ X,
        D.lgv (D.chainFun Tc (padPt ℓ' (D.chainFun R (padPt ℓ z)))) =
          D.lgv (D.chainFun Tc (padPt ℓ' (D.chainFun R (padPt ℓ z')))) →
        D.lg (τ z) = D.lg (τ z') := by
  have H : D.Hyp34 S := ⟨hYin, ⟨Tconvex, hTc⟩, hres, hval, hS, hSΓ, ⟨κ, hsat, hSκ⟩⟩
  have hpX := tkDef_padTo hX ℓ
  have hpXpb := isRVPullback_padTo hXpb ℓ
  have hA : D.TKDef S (D.chainFun R '' padTo ℓ X) := TKFunV.image' hR.tkFunV_chainFun hpX
  have hApb : D.IsRVPullback (D.chainFun R '' padTo ℓ X) :=
    hR.geoValid.isRVPullback_image hpXpb
  -- `τ`, read on `A`
  have hτp : D.TKFun1 S fun z : Fin (n + ℓ) → M => τ (unpad ℓ z) :=
    (hτ.comp_vec (g := fun i z => z (Fin.castAdd ℓ i)) fun i => tkFun1_var _).congr fun z => rfl
  obtain ⟨τA, hτA, hτAv⟩ := tkFun1_transport hpX hR.tkFunV_chainFun hR.geoValid.injOn hτp
  obtain ⟨K₁, Y, φ, hRφ, g, hg, hgv⟩ := H.defFun hA hApb hτA
  obtain ⟨K₂, Z, ψ, hRψ, hcontr⟩ := H.contract (hRφ.tkDef hA) (hRφ.isRVPullback hApb) hg
  obtain ⟨ℓ', Tc, σ, hAF, hTc, hTcv⟩ := (hRφ.trans hRψ).flatten
  refine ⟨ℓ', Tc, hAF, hTc, fun z hz z' hz' hl => ?_⟩
  have ha : D.chainFun R (padPt ℓ z) ∈ D.chainFun R '' padTo ℓ X := ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have ha' : D.chainFun R (padPt ℓ z') ∈ D.chainFun R '' padTo ℓ X := ⟨_, ⟨z', hz', rfl⟩, rfl⟩
  rw [hTcv _ ha, hTcv _ ha'] at hl
  have hl' : D.lgv (ψ (φ (D.chainFun R (padPt ℓ z)))) =
      D.lgv (ψ (φ (D.chainFun R (padPt ℓ z')))) := by
    funext q
    have := congrFun hl (σ.symm q)
    simpa [lgv] using this
  have := hcontr _ (hRφ.mem ha) _ (hRφ.mem ha') hl'
  rw [hgv _ ha, hgv _ ha', hτAv _ ⟨z, hz, rfl⟩, hτAv _ ⟨z', hz', rfl⟩, unpad_padPt,
    unpad_padPt] at this
  exact this

end TKVFModel

end PseudoExp.Section2
