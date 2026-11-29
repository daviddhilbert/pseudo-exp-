module

public import PseudoExpSection3.Flatten

/-!
# Lemma 3.4

**Lemma 3.4.** Let `τ(X) : VF^n → VF` be a term, `𝔭 ⊆ VF^n` an `RV`-polydisc and `R : 𝔭 → A` a
special bijection. Then there is a special bijection `T` on `A` such that `τ ∘ R⁻¹ ∘ T⁻¹` is
`rv`-contractible.

The proof follows the revised manuscript: by induction on the term, each `ζ`-term
(`ζ ∈ {vv, ac, π, exp, log}`) is made constant on the polydiscs of the image, so that on each
polydisc the remaining term is an `L_T`-term with parameters in `KΔ` of that polydisc; the
compactness step (`key_lemma`, from the cited [Yin I, Corollary 5.6]) is applied to it; and the
local special bijections, run round after round, form one special bijection (`Reach.flatten`).

* `Hyp34.contract`: one compactness round, as a further special bijection.
* `Hyp34.zeta`: a `ζ`-term of a locally `L_TRV`-definable function. Two rounds: the first makes
  `lg ∘ h` constant on polydiscs; the second makes the set where `h = lg ∘ h` a union of polydiscs
  (for `π`, `exp`, `log`, which vanish outside `K`). The constant value lies in `KΔ` of the
  polydisc by Corollary 2.15 and Notation 2.16 (a) (`mem_KΔof_of_tkDef`).
* `Hyp34.term`: induction on `L_TK`-terms.
* `lemma_3_4`: the statement, for an `S`-definable `RV`-pullback in place of `𝔭` (as the proof of
  Corollary 3.5 uses it, with `VF^n`), and `lemma_3_4_polydisc` for an `S`-definable `RV`-polydisc.

Hypotheses. The base `S` is `L_TK`-closed with `Γ(S)` nontrivial; the model is `κ`-saturated with
`#S < κ`. Cited: [Yin I, Corollary 5.6] (`YinCor56`), and the cited hypotheses of Section 2 under
which Corollary 2.15 and Notation 2.16 (a) are proved (`TConvexQE`, `ResidualStep`,
`ValuationalStep`).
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

variable (D) in
/-- The standing hypotheses of Lemma 3.4, bundled for the internal steps: the cited results, the
base `S` (closed under `L_TK`, with `Γ(S)` nontrivial) and the saturation over `S`. The statement
`lemma_3_4` lists them one by one. -/
structure Hyp34 (S : Set M) : Prop where
  yin : D.YinCor56
  tconvex : ∃ Tconvex : (convexLanguage L).Theory, TConvexQE hT Tconvex
  res : ResidualStep hT hexp
  val : ValuationalStep hT hexp
  closed : TKClosed D S
  gamma : ∃ s ∈ S, s ≠ 0 ∧ |D.vv s| ≠ 1
  sat : ∃ κ : Cardinal.{u},
    (letI := D.toLTKStructure; SaturatedExtension.IsSat (L := LTK L) M κ) ∧ Cardinal.mk S < κ

variable {S : Set M}

/-- One compactness round (`key_lemma`), as a further special bijection. -/
theorem Hyp34.contract (H : D.Hyp34 S) {K : ℕ} {X : Set (Fin K → M)} (hX : D.TKDef S X)
    (hXpb : D.IsRVPullback X) {g : (Fin K → M) → M} (hg : D.LocL S X g) :
    ∃ (K' : ℕ) (Y : Set (Fin K' → M)) (φ : (Fin K → M) → (Fin K' → M)), D.Reach S X Y φ ∧
      ∀ x ∈ X, ∀ x' ∈ X, D.lgv (φ x) = D.lgv (φ x') → D.lg (g x) = D.lg (g x') := by
  obtain ⟨κ, hsat, hSκ⟩ := H.sat
  obtain ⟨ℓ, cs, hAF, hcs, hcontr⟩ :=
    key_lemma H.yin H.closed H.gamma hsat hSκ hX hXpb hg.1 fun y hy => hg.graph hXpb hy
  exact ⟨_, _, _, (Reach.refl (D := D) (S := S) (X := X)).step hAF hcs, hcontr⟩

/-- A definable function that is constant on the polydisc of `y`, with value in `KΔ`: the value
lies in `KΔ` of the polydisc. -/
theorem Hyp34.const_mem (H : D.Hyp34 S) {K : ℕ} {Y : Set (Fin K → M)} (hY : D.TKDef S Y)
    {F : (Fin K → M) → M} (hF : D.TKFun1 S F) {y : Fin K → M} (hy : y ∈ Y)
    (hconst : ∀ y' ∈ Y, D.lgv y' = D.lgv y → F y' = F y) (hK : F y ∈ D.KΔ) :
    F y ∈ D.KΔof S (D.lgv y) := by
  obtain ⟨Tc, hTc⟩ := H.tconvex
  refine mem_KΔof_of_tkDef hTc H.res H.val H.closed (D.lgv_mem_KΔ y) ?_ hK
  have hSP : S ⊆ S ∪ Set.range (D.lgv y) := Set.subset_union_left
  have hw : D.TKFunV (S ∪ Set.range (D.lgv y)) fun _ : Fin K → M => D.lgv y :=
    tkFunV_of_coords fun i => tkFun1_const (Or.inr ⟨i, rfl⟩)
  have hB : D.TKDef (S ∪ Set.range (D.lgv y)) {u : Fin K → M | D.lgv u = D.lgv y} :=
    (tkDef_lgv_eq (tkFunV_comp_map id) hw).congr (by
      ext u
      simp only [Set.mem_ofPred_eq, Function.comp_id, D.lgv_lgv])
  have hfib : D.TKDef (S ∪ Set.range (D.lgv y))
      {y' : Fin K → M | y' ∈ Y ∧ D.lgv y' = D.lgv y} := ((hY.mono hSP).inter hB).congr rfl
  have hF' : D.TKFun1 (S ∪ Set.range (D.lgv y)) F := TKDef.mono hF hSP
  have hset : {v : Fin 1 → M | v 0 = F y} =
      {v | ∃ y' : Fin K → M, (y' ∈ Y ∧ D.lgv y' = D.lgv y) ∧ v 0 = F y'} := by
    ext v
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hv
      exact ⟨y, ⟨hy, rfl⟩, hv⟩
    · rintro ⟨y', ⟨hy', hl⟩, hv⟩
      rw [hv, hconst y' hy' hl]
  rw [hset]
  refine tkDef_exists (R := fun (v : Fin 1 → M) (y' : Fin K → M) =>
    (y' ∈ Y ∧ D.lgv y' = D.lgv y) ∧ v 0 = F y') ?_
  exact ((hfib.preimage_comp Sum.inr).inter
    (tkDef_eq (tkFun1_var (Sum.inl 0)) (hF'.comp_vecV (tkFunV_comp_map Sum.inr)))).congr rfl

/-- **The `ζ`-step of Lemma 3.4.** For a locally `L_TRV`-definable `h₀` on an `S`-definable
`RV`-pullback, there are further special bijections after which `ζ ∘ h₀` is locally
`L_TRV`-definable, indeed constant on each polydisc with value in `KΔ` of that polydisc. -/
theorem Hyp34.zeta (H : D.Hyp34 S) (s : TKFunctions 1) {K : ℕ} {X : Set (Fin K → M)}
    (hX : D.TKDef S X) (hXpb : D.IsRVPullback X) {h₀ : (Fin K → M) → M}
    (hh₀ : D.LocL S X h₀) :
    ∃ (K' : ℕ) (Y : Set (Fin K' → M)) (φ : (Fin K → M) → (Fin K' → M)), D.Reach S X Y φ ∧
      ∃ g, D.LocL S Y g ∧ ∀ x ∈ X, g (φ x) = D.tkVal s (h₀ x) := by
  have h1S : (1 : M) ∈ S := LClosed.one_mem D.interprets_terms H.closed.closed
  have h0S : (0 : M) ∈ S := LClosed.zero_mem D.interprets_terms H.closed.closed
  -- first round: `lg ∘ h₀` constant on the polydiscs of the image
  obtain ⟨K₁, Y₁, φ₁, hR₁, hc₁⟩ := H.contract hX hXpb hh₀
  have hY₁ := hR₁.tkDef hX
  have hY₁pb := hR₁.isRVPullback hXpb
  obtain ⟨h₁, hh₁, hv₁⟩ := hR₁.locL hX hXpb hh₀
  have hlg₁ : ∀ y ∈ Y₁, ∀ y' ∈ Y₁, D.lgv y' = D.lgv y → D.lg (h₁ y') = D.lg (h₁ y) := by
    intro y hy y' hy' hl
    rw [hR₁.image] at hy hy'
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨x', hx', rfl⟩ := hy'
    rw [hv₁ x hx, hv₁ x' hx']
    exact hc₁ x' hx' x hx hl
  -- second round: the set where `h₁ = lg ∘ h₁` becomes a union of polydiscs
  have hlg1 : D.lg (1 : M) = 1 :=
    D.toSignedValuedData.lg_of_mem_KΔ (D.toSignedValuedData.K_subset_KΔ D.K.one_mem)
  let χ : (Fin K₁ → M) → M := fun z => if h₁ z = D.lg (h₁ z) then 1 else 0
  have hχlg : ∀ z, D.lg (χ z) = χ z := fun z => by
    simp only [χ]
    split_ifs
    · exact hlg1
    · exact D.lg_zero
  have hχ : D.LocL S Y₁ χ := by
    refine ⟨?_, fun y hy => ?_⟩
    · let _ := D.toLTKStructure
      exact DefFun1.ite (tkDef_eq hh₁.1 hh₁.1.lg) (tkFun1_const h1S) (tkFun1_const h0S)
    obtain ⟨μ, hμ, hag⟩ := hh₁.2 y hy
    have hb : D.lg (h₁ y) ∈ D.KΔof S (D.lgv y) :=
      H.const_mem hY₁ hh₁.1.lg hy (fun y' hy' hl => hlg₁ y hy y' hy' hl) (D.lg_mem_KΔ _)
    refine ⟨fun z => if μ z = D.lg (h₁ y) then 1 else 0, ?_, fun y' hy' hl => ?_⟩
    · let _ := convexStructure D.valuationSubring L
      exact DefFun1.ite (cDefOn_eq hμ (cFun1_const (Or.inr hb))) (cFun1_const (Or.inl h1S))
        (cFun1_const (Or.inl h0S))
    · simp only [χ, hag y' hy' hl, hlg₁ y hy y' hy' hl]
  obtain ⟨K₂, Y₂, φ₂, hR₂, hc₂⟩ := H.contract hY₁ hY₁pb hχ
  have hY₂ := hR₂.tkDef hY₁
  -- the value of `ζ`, constant on the polydiscs of the final image
  obtain ⟨F, hF, hFv⟩ := hR₂.tkFun1 hY₁ (hh₁.1.tkVal s)
  have hconst : ∀ z ∈ Y₂, ∀ z' ∈ Y₂, D.lgv z' = D.lgv z → F z' = F z := by
    intro z hz z' hz' hl
    rw [hR₂.image] at hz hz'
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨y', hy', rfl⟩ := hz'
    rw [hFv y hy, hFv y' hy']
    have hll : D.lgv y' = D.lgv y := hR₂.injOn_lgv.2 y' hy' y hy hl
    have hχe : χ y' = χ y := by
      have := hc₂ y' hy' y hy hl
      rwa [hχlg, hχlg] at this
    refine tkVal_eq_of_lg_eq s (hlg₁ y hy y' hy' hll) ?_
    simp only [χ] at hχe
    constructor
    · intro a
      by_contra b
      rw [if_pos a, if_neg b] at hχe
      exact one_ne_zero hχe
    · intro b
      by_contra a
      rw [if_neg a, if_pos b] at hχe
      exact zero_ne_one hχe
  refine ⟨K₂, Y₂, φ₂ ∘ φ₁, hR₁.trans hR₂, F, ⟨hF, fun z hz => ?_⟩, fun x hx => ?_⟩
  · have hK : F z ∈ D.KΔ := by
      rw [hR₂.image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      rw [hFv y hy]
      exact tkVal_mem_KΔ s _
    exact ⟨fun _ => F z, cFun1_const (Or.inr (H.const_mem hY₂ hF hz
      (fun z' hz' hl => hconst z hz z' hz' hl) hK)), fun z' hz' hl => (hconst z hz z' hz' hl).symm⟩
  · simp only [Function.comp]
    rw [hFv _ (hR₁.mem hx), hv₁ x hx]

/-- **The induction on terms in the proof of Lemma 3.4.** For an `L_TK`-term `t` whose variables
are read as locally `L_TRV`-definable functions on an `S`-definable `RV`-pullback `X`, there are
successive special bijections after which the value of `t` is locally `L_TRV`-definable. -/
theorem Hyp34.term (H : D.Hyp34 S) {β : Type*} (t : (LTK L).Term β) :
    ∀ {K : ℕ} {X : Set (Fin K → M)}, D.TKDef S X → D.IsRVPullback X →
      ∀ u : β → (Fin K → M) → M, (∀ b, D.LocL S X (u b)) →
      ∃ (K' : ℕ) (Y : Set (Fin K' → M)) (φ : (Fin K → M) → (Fin K' → M)), D.Reach S X Y φ ∧
        ∃ g, D.LocL S Y g ∧
          ∀ x ∈ X, g (φ x) = (letI := D.toLTKStructure; t.realize fun b => u b x) := by
  let _ := D.toLTKStructure
  induction t with
  | var b =>
    intro K X hX hXpb u hu
    exact ⟨K, X, id, Reach.refl, u b, hu b, fun x _ => rfl⟩
  | @func l f ts ih =>
    intro K X hX hXpb u hu
    rcases f with f | s
    · -- a function symbol of `L_T`: the arguments one after the other
      have key : ∀ m ≤ l, ∃ (K' : ℕ) (Y : Set (Fin K' → M)) (φ : (Fin K → M) → (Fin K' → M)),
          D.Reach S X Y φ ∧ ∀ i : Fin l, i.val < m → ∃ g, D.LocL S Y g ∧
            ∀ x ∈ X, g (φ x) = (ts i).realize fun b => u b x := by
        intro m
        induction m with
        | zero =>
          intro _
          exact ⟨K, X, id, Reach.refl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
        | succ m ihm =>
          intro hm
          obtain ⟨K₁, Y, φ, hR, hgs⟩ := ihm (Nat.le_of_succ_le hm)
          have hY := hR.tkDef hX
          have hYpb := hR.isRVPullback hXpb
          choose u' hu' hu'v using fun b => hR.locL hX hXpb (hu b)
          obtain ⟨K₂, Z, ψ, hR', g, hg, hgv⟩ := ih ⟨m, hm⟩ hY hYpb u' hu'
          refine ⟨K₂, Z, ψ ∘ φ, hR.trans hR', fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
          · obtain ⟨g₁, hg₁, hv₁⟩ := hgs i hi
            obtain ⟨g₂, hg₂, hv₂⟩ := hR'.locL hY hYpb hg₁
            refine ⟨g₂, hg₂, fun x hx => ?_⟩
            simp only [Function.comp]
            rw [hv₂ _ (hR.mem hx), hv₁ x hx]
          · have hi' : i = ⟨m, hm⟩ := Fin.ext hi
            subst hi'
            refine ⟨g, hg, fun x hx => ?_⟩
            simp only [Function.comp]
            rw [hgv _ (hR.mem hx)]
            congr 1
            funext b
            exact hu'v b x hx
      obtain ⟨K', Y, φ, hR, hgs⟩ := key l le_rfl
      choose g hg hgv using fun i : Fin l => hgs i i.2
      refine ⟨K', Y, φ, hR, fun y => Structure.funMap f fun i => g i y, LocL.funMap f hg,
        fun x hx => ?_⟩
      exact congrArg (Structure.funMap (M := M) f) (funext fun i => hgv i x hx)
    · -- a function symbol `ζ`
      obtain rfl : l = 1 := by cases s <;> rfl
      obtain ⟨K₀, Y₀, φ₀, hR₀, h₀, hh₀, hv₀⟩ := ih 0 hX hXpb u hu
      obtain ⟨K', Y, ψ, hR, g, hg, hgv⟩ :=
        H.zeta s (hR₀.tkDef hX) (hR₀.isRVPullback hXpb) hh₀
      refine ⟨K', Y, ψ ∘ φ₀, hR₀.trans hR, g, hg, fun x hx => ?_⟩
      simp only [Function.comp]
      rw [hgv _ (hR₀.mem hx), hv₀ x hx]
      exact (funMap_tkSym (D := D) s fun i => (ts i).realize fun b => u b x).symm

/-- **Lemma 3.4.** Let `X ⊆ VF^n` be an `S`-definable `RV`-pullback (for instance an `S`-definable
`RV`-polydisc, `lemma_3_4_polydisc`, or `VF^n`), `R` a special bijection on `X` (valid over `S` on
`X` with `ℓ` slots), and `τ` an `L_TK`-term with parameters from `S`. Then there is a special
bijection `T` on `A = R(X)`, in append form and valid over `S`, such that `τ ∘ R⁻¹ ∘ T⁻¹` is
`rv`-contractible: points of `X` whose images under `T ∘ R` have the same `lg`-data have values of
`τ` with the same `lg`.

Assumes the cited [Yin I, Corollary 5.6] (`YinCor56`) and the cited hypotheses of Section 2
(`TConvexQE`, `ResidualStep`, `ValuationalStep`); the base `S` is closed under `L_TK` with `Γ(S)`
nontrivial, and the model is `κ`-saturated with `#S < κ`. -/
theorem lemma_3_4 (hYin : D.YinCor56) {Tconvex : (convexLanguage L).Theory}
    (hTc : TConvexQE hT Tconvex) (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    (hS : TKClosed D S) (hSΓ : ∃ s ∈ S, s ≠ 0 ∧ |D.vv s| ≠ 1) {κ : Cardinal.{u}}
    (hsat : letI := D.toLTKStructure; SaturatedExtension.IsSat (L := LTK L) M κ)
    (hSκ : Cardinal.mk S < κ) {n : ℕ} {X : Set (Fin n → M)} (hX : D.TKDef S X)
    (hXpb : D.IsRVPullback X) {ℓ : ℕ} {R : List (SComp M (n + ℓ))}
    (hR : D.Valid S (padTo ℓ X) R) (τ : (LTK L).Term (Fin n ⊕ S)) :
    ∃ (ℓ' : ℕ) (Tc : List (SComp M (n + ℓ + ℓ'))), AppendForm Tc ∧
      D.Valid S (padTo ℓ' (D.chainFun R '' padTo ℓ X)) Tc ∧
      ∀ z ∈ X, ∀ z' ∈ X,
        D.lgv (D.chainFun Tc (padPt ℓ' (D.chainFun R (padPt ℓ z)))) =
          D.lgv (D.chainFun Tc (padPt ℓ' (D.chainFun R (padPt ℓ z')))) →
        D.lg (letI := D.toLTKStructure; τ.realize (Sum.elim z Subtype.val)) =
          D.lg (letI := D.toLTKStructure; τ.realize (Sum.elim z' Subtype.val)) := by
  have H : D.Hyp34 S := ⟨hYin, ⟨Tconvex, hTc⟩, hres, hval, hS, hSΓ, ⟨κ, hsat, hSκ⟩⟩
  have hpX := tkDef_padTo hX ℓ
  have hpXpb := isRVPullback_padTo hXpb ℓ
  have hA : D.TKDef S (D.chainFun R '' padTo ℓ X) := TKFunV.image' hR.tkFunV_chainFun hpX
  have hApb : D.IsRVPullback (D.chainFun R '' padTo ℓ X) :=
    hR.geoValid.isRVPullback_image hpXpb
  -- the coordinates of `X`, read on `A`, and the parameters from `S`
  have hcoord : ∀ i : Fin n, ∃ u, D.LocL S (D.chainFun R '' padTo ℓ X) u ∧
      ∀ x ∈ X, u (D.chainFun R (padPt ℓ x)) = x i := by
    intro i
    obtain ⟨u, hu, huv⟩ := LocL.chain hpX hpXpb hR (locL_var (Fin.castAdd ℓ i))
    exact ⟨u, hu, fun x hx => by rw [huv _ ⟨x, hx, rfl⟩]; simp [padPt]⟩
  choose uc huc hucv using hcoord
  let u : Fin n ⊕ S → (Fin (n + ℓ) → M) → M := Sum.elim uc (fun s _ => s.1)
  have hu : ∀ b, D.LocL S (D.chainFun R '' padTo ℓ X) (u b) := by
    rintro (i | s)
    · exact huc i
    · exact locL_const s.2
  have hvals : ∀ x ∈ X, (fun b => u b (D.chainFun R (padPt ℓ x))) = Sum.elim x Subtype.val := by
    intro x hx
    funext b
    rcases b with i | s
    · exact hucv i x hx
    · rfl
  -- the induction on `τ`, the last compactness round, and one special bijection
  obtain ⟨K₁, Y, φ, hRφ, g, hg, hgv⟩ := H.term τ hA hApb u hu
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
  rw [hgv _ ha, hgv _ ha', hvals z hz, hvals z' hz'] at this
  exact this

/-- An `RV`-polydisc is an `RV`-pullback. -/
theorem isRVPullback_of_isRVPolydisc {n : ℕ} {P : Set (Fin n → M)} (hP : D.IsRVPolydisc P) :
    D.IsRVPullback P := by
  obtain ⟨w, -, F, rfl⟩ := hP
  intro x hx
  refine ⟨F, ?_⟩
  rw [hx.1]
  ext y
  exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩

/-- **Lemma 3.4**, as stated in the paper: for an `S`-definable `RV`-polydisc `𝔭`. -/
theorem lemma_3_4_polydisc (hYin : D.YinCor56) {Tconvex : (convexLanguage L).Theory}
    (hTc : TConvexQE hT Tconvex) (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    (hS : TKClosed D S) (hSΓ : ∃ s ∈ S, s ≠ 0 ∧ |D.vv s| ≠ 1) {κ : Cardinal.{u}}
    (hsat : letI := D.toLTKStructure; SaturatedExtension.IsSat (L := LTK L) M κ)
    (hSκ : Cardinal.mk S < κ) {n : ℕ} {𝔭 : Set (Fin n → M)} (h𝔭 : D.IsRVPolydisc 𝔭)
    (h𝔭S : D.TKDef S 𝔭) {ℓ : ℕ} {R : List (SComp M (n + ℓ))}
    (hR : D.Valid S (padTo ℓ 𝔭) R) (τ : (LTK L).Term (Fin n ⊕ S)) :
    ∃ (ℓ' : ℕ) (Tc : List (SComp M (n + ℓ + ℓ'))), AppendForm Tc ∧
      D.Valid S (padTo ℓ' (D.chainFun R '' padTo ℓ 𝔭)) Tc ∧
      ∀ z ∈ 𝔭, ∀ z' ∈ 𝔭,
        D.lgv (D.chainFun Tc (padPt ℓ' (D.chainFun R (padPt ℓ z)))) =
          D.lgv (D.chainFun Tc (padPt ℓ' (D.chainFun R (padPt ℓ z')))) →
        D.lg (letI := D.toLTKStructure; τ.realize (Sum.elim z Subtype.val)) =
          D.lg (letI := D.toLTKStructure; τ.realize (Sum.elim z' Subtype.val)) :=
  lemma_3_4 hYin hTc hres hval hS hSΓ hsat hSκ h𝔭S (isRVPullback_of_isRVPolydisc h𝔭) hR τ

end TKVFModel

end PseudoExp.Section2
