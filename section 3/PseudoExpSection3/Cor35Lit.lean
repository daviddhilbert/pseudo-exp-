module

public import PseudoExpSection3.Cor35Mod

/-!
# Corollary 3.5

**Corollary 3.5.** For any definable set `A ⊆ VF^n` there is a special bijection `T : A → A♯` such
that `A♯` is an `RV`-pullback.

The proof in the manuscript restricts a special bijection built on an ambient set. Here the ambient
special bijection is built on the `RV`-hull `B` of `A` (Corollary 3.5 in ambient form,
`Hyp34.sep`) and run on `A` with its loci cut down (`modChain_spec`). The points that are never
dropped end in polydiscs of the image of `B` that lie in the image of `A`; they form an
`RV`-pullback. The dropped points have fewer non-frozen coordinates; induction on that number
(`Hyp34.cor35`) makes them an `RV`-pullback too, by a special bijection acting on them alone
(`valid_restrictChain`).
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

/-! ### Padding and relabelling -/

theorem Saturated.padTo {K : ℕ} {X Y : Set (Fin K → M)} (h : D.Saturated X Y) (ℓ : ℕ) :
    D.Saturated (padTo ℓ X) (padTo ℓ Y) := by
  refine ⟨Set.image_mono h.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hl
  have hl' : D.lgv y = D.lgv x := by
    have := congrArg (unpad ℓ) hl
    simpa [lgv_padPt] using this
  exact ⟨y, h.2 x hx y hy hl', rfl⟩

theorem nfSet_padTo_card {K : ℕ} {X : Set (Fin K → M)} {x : Fin K → M} (hx : x ∈ X) (ℓ : ℕ) :
    (D.nfSet (padTo ℓ X) (D.lgv (padPt ℓ x))).card ≤ (D.nfSet X (D.lgv x)).card := by
  have hsub : D.nfSet (padTo ℓ X) (D.lgv (padPt ℓ x)) ⊆
      (D.nfSet X (D.lgv x)).map (Fin.castAddEmb ℓ) := by
    intro q hq
    simp only [nfSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    induction q using Fin.addCases with
    | left j =>
      refine Finset.mem_map.mpr ⟨j, ?_, rfl⟩
      simp only [nfSet, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hj
      apply hq
      rintro _ ⟨y, hy, rfl⟩ hl
      have hl' : D.lgv y = D.lgv x := by
        have := congrArg (unpad ℓ) hl
        simpa [lgv_padPt] using this
      rw [lgv_padPt]
      simpa [padPt] using hj y hy hl'
    | right k =>
      exfalso
      apply hq
      rintro _ ⟨y, -, rfl⟩ -
      rw [lgv_padPt]
      simp [padPt]
  exact (Finset.card_le_card hsub).trans (Finset.card_map _).le

theorem slot_padTo_eq_zero {K ℓ : ℕ} {cs : List (SComp M (K + ℓ))} (h : AppendForm cs)
    {X : Set (Fin K → M)} : ∀ z ∈ padTo ℓ X, ∀ c ∈ cs, z c.slot = 0 := by
  rintro _ ⟨x, -, rfl⟩ c hc
  obtain ⟨hlen, hslot⟩ := h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  rw [hslot k hk]
  exact padPt_natAdd ℓ x _

theorem isRVPullback_relabel {K K' : ℕ} (σ : Fin K ≃ Fin K') {Z : Set (Fin K' → M)}
    (h : D.IsRVPullback Z) : D.IsRVPullback ((fun y => y ∘ σ) '' Z) := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨F, hF⟩ := h y hy
  refine ⟨σ ⁻¹' F, ?_⟩
  ext z
  constructor
  · rintro ⟨⟨y', hy', rfl⟩, hl⟩
    have hl' : D.lgv y' = D.lgv y := by
      rw [lgv_comp, lgv_comp] at hl
      funext q
      have := congrFun hl (σ.symm q)
      simpa using this
    have : y' ∈ D.rvPolydisc (D.lgv y) F := hF ▸ ⟨hy', hl'⟩
    exact ⟨hl, fun i hi => this.2 (σ i) hi⟩
  · rintro ⟨hl, hfr⟩
    have hz : z ∘ σ.symm ∈ D.rvPolydisc (D.lgv y) F := by
      refine ⟨?_, fun i hi => ?_⟩
      · funext q
        have := congrFun hl (σ.symm q)
        simpa [lgv] using this
      · have := hfr (σ.symm i) (by simpa using hi)
        simpa [lgv] using this
    rw [← hF] at hz
    refine ⟨⟨z ∘ σ.symm, hz.1, by funext q; simp⟩, hl⟩

/-! ### Corollary 3.5 by induction on the number of non-frozen coordinates -/

/-- **Corollary 3.5**, as successive special bijections, by induction on the largest number of
non-frozen coordinates in a polydisc of `A`. -/
theorem Hyp34.cor35 (H : D.Hyp34 S) (n : ℕ) : ∀ {N : ℕ} {A : Set (Fin N → M)}, D.TKDef S A →
    (∀ x ∈ A, (D.nfSet A (D.lgv x)).card ≤ n) →
    ∃ (K' : ℕ) (Y : Set (Fin K' → M)) (φ : (Fin N → M) → (Fin K' → M)),
      D.Reach S A Y φ ∧ D.IsRVPullback Y := by
  induction n with
  | zero =>
    intro N A _ hnf
    refine ⟨N, A, id, Reach.refl, fun x hx => ⟨Set.univ, ?_⟩⟩
    have hfr : ∀ i, i ∈ D.frozen A (D.lgv x) := by
      intro i
      by_contra hi
      have : i ∈ D.nfSet A (D.lgv x) := by
        simp only [nfSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hi
      have h0 := hnf x hx
      rw [Nat.le_zero, Finset.card_eq_zero] at h0
      rw [h0] at this
      exact absurd this (Finset.notMem_empty i)
    ext y
    constructor
    · rintro ⟨hy, hl⟩
      exact ⟨hl, fun i _ => hfr i y hy hl⟩
    · rintro ⟨hl, hy⟩
      have hyx : y = x := by
        funext i
        exact (hy i trivial).trans (hfr i x hx rfl).symm
      exact ⟨hyx ▸ hx, hl⟩
  | succ n ih =>
    intro N A hAdef hnf
    -- the `RV`-hull and Corollary 3.5 in ambient form
    set B := D.rvHull A with hBdef
    have hBdef' : D.TKDef S B := tkDef_rvHull hAdef
    have hBpb : D.IsRVPullback B := D.isRVPullback_rvHull A
    have hAB : A ⊆ B := D.subset_rvHull A
    have hnfB : ∀ y ∈ B, (D.nfSet B (D.lgv y)).card ≤ n + 1 := by
      intro y hy
      obtain ⟨x, hx, hl, -⟩ := hy
      rw [hl, hBdef]
      simp only [nfSet, D.frozen_rvHull]
      exact hnf x hx
    obtain ⟨K₁, Yb, φb, hRb, hsepb⟩ := H.sep hBdef' hBpb hAdef
    obtain ⟨ℓ₁, Tb, σb, hAFb, hTb, hTbv⟩ := hRb.flatten
    have hsepT : ∀ z ∈ B, ∀ z' ∈ B, D.lgv (D.chainFun Tb (padPt ℓ₁ z)) =
        D.lgv (D.chainFun Tb (padPt ℓ₁ z')) → (z ∈ A ↔ z' ∈ A) := by
      intro z hz z' hz' hl
      rw [hTbv z hz, hTbv z' hz', lgv_comp_equiv_iff] at hl
      exact hsepb z hz z' hz' hl
    -- the modified chain on `A`
    have hA₀ : D.TKDef S (padTo ℓ₁ A) := tkDef_padTo hAdef ℓ₁
    have hB₀ : D.TKDef S (padTo ℓ₁ B) := tkDef_padTo hBdef' ℓ₁
    have hsat₀ : D.Saturated (padTo ℓ₁ A ∩ padTo ℓ₁ B) (padTo ℓ₁ A) :=
      ⟨Set.inter_subset_left, fun y hy y' hy' _ => ⟨hy', Set.image_mono hAB hy'⟩⟩
    have hslot₀ : ∀ z ∈ padTo ℓ₁ A ∪ padTo ℓ₁ B, ∀ c ∈ Tb, z c.slot = 0 := by
      rintro z (hz | hz) c hc
      · exact slot_padTo_eq_zero hAFb z hz c hc
      · exact slot_padTo_eq_zero hAFb z hz c hc
    have hnfB₀ : ∀ y ∈ padTo ℓ₁ B, (D.nfSet (padTo ℓ₁ B) (D.lgv y)).card ≤ n + 1 := by
      rintro _ ⟨y, hy, rfl⟩
      exact (nfSet_padTo_card hy ℓ₁).trans (hnfB y hy)
    obtain ⟨hTm, hsatf, hnff, hF, hP⟩ := modChain_spec (n := n) hTb hA₀ hB₀ hsat₀ hslot₀
      hAFb.pairwise_slot hnfB₀ (fun z hz hzB => absurd (Set.image_mono hAB hz) hzB)
    set Tm := D.modChain (padTo ℓ₁ A) (padTo ℓ₁ B) Tb with hTmdef
    set Af := D.chainFun Tm '' padTo ℓ₁ A with hAfdef
    set Bf := D.chainFun Tb '' padTo ℓ₁ B with hBfdef
    have hAFm : AppendForm Tm := appendForm_modChain _ _ hAFb
    have hAfdef' : D.TKDef S Af := TKFunV.image' hTm.tkFunV_chainFun hA₀
    have hBfpb : D.IsRVPullback Bf := hTb.geoValid.isRVPullback_image (isRVPullback_padTo hBpb ℓ₁)
    -- the points never dropped form an `RV`-pullback
    set N₁ := Af ∩ Bf with hN₁
    set D₁ := Af \ Bf with hD₁
    have hN₁pb : D.IsRVPullback N₁ := by
      intro y hy
      obtain ⟨⟨x, hx, rfl⟩, hyB⟩ := hy
      obtain ⟨hxB, hxe⟩ := hF x hx hyB
      obtain ⟨F, hFB⟩ := hBfpb _ hyB
      refine ⟨F, ?_⟩
      rw [← hFB]
      ext y'
      constructor
      · rintro ⟨⟨_, hy'B⟩, hl⟩; exact ⟨hy'B, hl⟩
      · rintro ⟨⟨x', hx'B, rfl⟩, hl⟩
        rw [hxe] at hl
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b', hb', rfl⟩ := hx'B
        have hb'A : b' ∈ A := (hsepT (padPt ℓ₁ a |> unpad ℓ₁) (by simpa using hAB ha) b' hb'
          (by simpa using hl.symm)).mp (by simpa using ha)
        have hx'A : padPt ℓ₁ b' ∈ padTo ℓ₁ A := ⟨b', hb'A, rfl⟩
        have := hP (padPt ℓ₁ a) ⟨⟨a, ha, rfl⟩, ⟨a, hAB ha, rfl⟩⟩ (padPt ℓ₁ b') ⟨hx'A, ⟨b', hb', rfl⟩⟩
          hl.symm hxe
        refine ⟨⟨⟨_, hx'A, this⟩, ⟨_, ⟨b', hb', rfl⟩, rfl⟩⟩, ?_⟩
        rw [hxe]
        exact hl
    have hN₁sat : D.Saturated N₁ Af := ⟨Set.inter_subset_left, hsatf.2⟩
    have hD₁sat : D.Saturated D₁ Af := by
      have h : D.Saturated (Af \ N₁) Af := SignedValuedData.Saturated.compl hN₁sat
      have e : Af \ N₁ = D₁ := by
        ext z; simp only [hN₁, hD₁, Set.mem_diff, Set.mem_inter_iff]; tauto
      rw [e] at h
      exact h
    have hD₁def : D.TKDef S D₁ := hAfdef'.diff (TKFunV.image' hTb.tkFunV_chainFun hB₀)
    have hnfD₁ : ∀ z ∈ D₁, (D.nfSet D₁ (D.lgv z)).card ≤ n := by
      intro z hz
      have e : D.nfSet D₁ (D.lgv z) = D.nfSet Af (D.lgv z) := by
        simp only [nfSet, hD₁sat.frozen_eq hz]
      rw [e]
      exact hnff z hz.1 hz.2
    -- the dropped points, by induction
    obtain ⟨K₂, Z, ψ, hRZ, hZpb⟩ := ih hD₁def hnfD₁
    obtain ⟨ℓ₂, T₂, σ₂, hAF₂, hT₂, hT₂v⟩ := hRZ.flatten
    have hslotAf : ∀ z ∈ padTo ℓ₂ Af, z ∉ padTo ℓ₂ D₁ → ∀ c ∈ T₂, z c.slot = 0 :=
      fun z hz _ c hc => slot_padTo_eq_zero hAF₂ z hz c hc
    obtain ⟨hTr, hact, hsatr, hQ⟩ := valid_restrictChain (Saturated.padTo hD₁sat ℓ₂)
      (tkDef_padTo hD₁def ℓ₂) hT₂ hslotAf hAF₂.pairwise_slot
    set Tr := D.restrictChain (padTo ℓ₂ D₁) T₂ with hTrdef
    have hAFr : AppendForm Tr := appendForm_restrictChain _ hAF₂
    refine ⟨_, _, _, (Reach.refl.step hAFm hTm).step hAFr hTr, ?_⟩
    -- the final image is the union of two `RV`-pullbacks, each a union of polydiscs
    have hunion : D.chainFun Tr '' padTo ℓ₂ Af =
        D.chainFun T₂ '' padTo ℓ₂ D₁ ∪ D.chainFun Tr '' padTo ℓ₂ N₁ := by
      have hAf : Af = D₁ ∪ N₁ := by
        ext z; simp only [hD₁, hN₁, Set.mem_union, Set.mem_diff, Set.mem_inter_iff]; tauto
      rw [hAf, padTo, Set.image_union, Set.image_union, ← padTo, ← padTo]
      congr 1
      exact Set.image_congr fun z hz => hact z hz
    have hQres := hQ (padTo ℓ₂ N₁) (Saturated.padTo hN₁sat ℓ₂)
      (by
        refine Set.eq_empty_iff_forall_notMem.mpr ?_
        rintro _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, he⟩⟩
        have : b = a := by simpa using congrArg (unpad ℓ₂) he
        exact hb.2 (this ▸ ha.2))
      (isRVPullback_padTo hN₁pb ℓ₂)
    have hP1 : D.IsRVPullback (D.chainFun T₂ '' padTo ℓ₂ D₁) := by
      have e : D.chainFun T₂ '' padTo ℓ₂ D₁ = (fun y => y ∘ σ₂) '' Z := by
        rw [hRZ.image]
        ext y
        simp only [padTo, Set.image_image, Set.mem_image]
        constructor
        · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, (hT₂v z hz).symm⟩
        · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, hT₂v z hz⟩
      rw [e]
      exact isRVPullback_relabel σ₂ hZpb
    show D.IsRVPullback (D.chainFun Tr '' padTo ℓ₂ Af)
    rw [hunion]
    refine isRVPullback_of_union ?_ ?_ hP1 hQres.1
    · rw [← hunion]; exact hsatr
    · rw [← hunion]; exact hQres.2

/-- **Corollary 3.5.** For any `S`-definable set `A ⊆ VF^n` there is a special bijection `T` on `A`,
in append form and valid over `S`, such that `T(A)` is an `RV`-pullback.

Assumes the cited [Yin I, Corollary 5.6] (`YinCor56`) and the cited hypotheses of Section 2
(`TConvexQE`, `ResidualStep`, `ValuationalStep`); the base `S` is closed under `L_TK` with `Γ(S)`
nontrivial, and the model is `κ`-saturated with `#S < κ`. -/
theorem cor_3_5 (hYin : D.YinCor56) {Tconvex : (convexLanguage L).Theory}
    (hTc : TConvexQE hT Tconvex) (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    (hS : TKClosed D S) (hSΓ : ∃ s ∈ S, s ≠ 0 ∧ |D.vv s| ≠ 1) {κ : Cardinal.{u}}
    (hsat : letI := D.toLTKStructure; SaturatedExtension.IsSat (L := LTK L) M κ)
    (hSκ : Cardinal.mk S < κ) {n : ℕ} {A : Set (Fin n → M)} (hA : D.TKDef S A) :
    ∃ (ℓ : ℕ) (Tc : List (SComp M (n + ℓ))), AppendForm Tc ∧ D.Valid S (padTo ℓ A) Tc ∧
      D.IsRVPullback (D.chainFun Tc '' padTo ℓ A) := by
  have H : D.Hyp34 S := ⟨hYin, ⟨Tconvex, hTc⟩, hres, hval, hS, hSΓ, ⟨κ, hsat, hSκ⟩⟩
  obtain ⟨K', Y, φ, hR, hY⟩ := H.cor35 n hA fun x _ => by
    simpa using (Finset.card_le_univ (D.nfSet A (D.lgv x)))
  obtain ⟨ℓ, Tc, σ, hAF, hTc', hTcv⟩ := hR.flatten
  refine ⟨ℓ, Tc, hAF, hTc', ?_⟩
  have e : D.chainFun Tc '' padTo ℓ A = (fun y => y ∘ σ) '' Y := by
    rw [hR.image]
    ext y
    simp only [padTo, Set.image_image, Set.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, (hTcv z hz).symm⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, hTcv z hz⟩
  rw [e]
  exact isRVPullback_relabel σ hY

end TKVFModel

end PseudoExp.Section2
