module

public import PseudoExpSection3.Lemma39Dtdp

/-!
# Lemma 3.9

**Lemma 3.9.** Let `A ⊆ VF × KΔ^m`, `B ⊆ VF × KΔ^{m'}` be `S`-definable sets and `f : A → B` an
`S`-definable bijection. Then there are special bijections `T_A : A → A♯`, `T_B : B → B♯` and a
bijection `f♯_↓ : lg(A♯) → lg(B♯)` such that `A♯`, `B♯` are `RV`-pullbacks and
`lg ∘ T_B ∘ f = f♯_↓ ∘ lg ∘ T_A` on `A` (the diagram (fub:one) commutes).

The proof follows the manuscript. Corollary 3.5 makes `A`, `B` `RV`-pullbacks (`Hyp34.cor35`);
Lemma 3.4 makes `f` `rv`-contractible and locally `L_TRV`-definable (`Hyp34.contractV`,
`Hyp34.defFun`); the cited [Yin I, Lemma 3.24], applied on each polydisc and made uniform by
compactness, and Lemma 3.4 again give the disc-to-disc property on polydiscs (`Hyp34.dtdpStep`);
Lemma 3.4 gives `T_B` with `(T_B ∘ f)⁻¹` `rv`-contractible; and the construction of
[Yin I, Lemma 5.10] gives `T_A` (`mirror`).

* `Hyp34.lemma39`: the statement for sets with one `VF`-coordinate in any position of index `0`,
  with the conclusion as an equivalence of `lg`-data.
* `lemma_3_9`: the statement of the paper.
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

/-- **Lemma 3.9**, for sets with one `VF`-coordinate (of index `0`), with the conclusion as an
equivalence of `lg`-data: `T_B ∘ f ∘ T_A⁻¹` and its inverse are `rv`-contractible. -/
theorem Hyp34.lemma39 (H : D.Hyp34 S) (hYin324 : D.YinLemma324) {K K' : ℕ}
    {A : Set (Fin K → M)} {B : Set (Fin K' → M)} {o : Fin K} {o' : Fin K'} (ho : o.val = 0)
    (ho' : o'.val = 0) (hA : D.TKDef S A) (hB : D.TKDef S B) (hAo : D.OneVFAt A o)
    (hBo : D.OneVFAt B o') {f : (Fin K → M) → (Fin K' → M)} (hf : D.TKFunV S f)
    (hbij : Set.BijOn f A B) :
    ∃ (ℓA : ℕ) (TA : List (SComp M (K + ℓA))) (ℓB : ℕ) (TB : List (SComp M (K' + ℓB))),
      AppendForm TA ∧ D.Valid S (padTo ℓA A) TA ∧ AppendForm TB ∧ D.Valid S (padTo ℓB B) TB ∧
      D.IsRVPullback (D.chainFun TA '' padTo ℓA A) ∧
      D.IsRVPullback (D.chainFun TB '' padTo ℓB B) ∧
      ∀ a ∈ A, ∀ a' ∈ A,
        (D.lgv (D.chainFun TA (padPt ℓA a)) = D.lgv (D.chainFun TA (padPt ℓA a')) ↔
          D.lgv (D.chainFun TB (padPt ℓB (f a))) = D.lgv (D.chainFun TB (padPt ℓB (f a')))) := by
  -- Corollary 3.5: `A` and `B` become `RV`-pullbacks
  obtain ⟨K₁, Y₁, φ₁, hR₁, hY₁pb⟩ := H.cor35 K hA fun x _ => by
    simpa using (Finset.card_le_univ (D.nfSet A (D.lgv x)))
  obtain ⟨K₁', Z₁, ψ₁, hS₁, hZ₁pb⟩ := H.cor35 K' hB fun x _ => by
    simpa using (Finset.card_le_univ (D.nfSet B (D.lgv x)))
  have hY₁def := hR₁.tkDef hA
  have hZ₁def := hS₁.tkDef hB
  -- the bijection on `Y₁ → Z₁`
  have hψf : D.TKFunV S fun a => ψ₁ (f a) := hf.comp hS₁.tkFunV
  choose f₁c hf₁c hf₁v using fun j => hR₁.tkFun1 hA (hψf.coord j)
  let f₁ : (Fin K₁ → M) → (Fin K₁' → M) := fun y j => f₁c j y
  have hf₁ : ∀ a ∈ A, f₁ (φ₁ a) = ψ₁ (f a) := fun a ha => funext fun j => hf₁v j a ha
  have hf₁def : D.TKFunV S f₁ := tkFunV_of_coords hf₁c
  have hbij₁ : Set.BijOn f₁ Y₁ Z₁ := by
    rw [hR₁.image, hS₁.image]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      rw [hf₁ a ha]
      exact ⟨f a, hbij.mapsTo ha, rfl⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ e
      rw [hf₁ a ha, hf₁ a' ha'] at e
      rw [hbij.injOn ha ha' (hS₁.injOn_lgv.1 (hbij.mapsTo ha) (hbij.mapsTo ha') e)]
    · rintro _ ⟨b, hb, rfl⟩
      obtain ⟨a, ha, rfl⟩ := hbij.surjOn hb
      exact ⟨φ₁ a, ⟨a, ha, rfl⟩, hf₁ a ha⟩
  -- Lemma 3.4: `f` becomes `rv`-contractible
  obtain ⟨K₂, Y₂, φ₂, hR₂, hc₂⟩ := H.contractV hY₁def hY₁pb hf₁def
  choose f₂c hf₂c hf₂v using fun j => hR₂.tkFun1 hY₁def (hf₁def.coord j)
  let f₂ : (Fin K₂ → M) → (Fin K₁' → M) := fun y j => f₂c j y
  have hf₂ : ∀ y ∈ Y₁, f₂ (φ₂ y) = f₁ y := fun y hy => funext fun j => hf₂v j y hy
  have hf₂def : D.TKFunV S f₂ := tkFunV_of_coords hf₂c
  have hY₂def := hR₂.tkDef hY₁def
  have hY₂pb := hR₂.isRVPullback hY₁pb
  have hbij₂ : Set.BijOn f₂ Y₂ Z₁ := by
    rw [hR₂.image]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      rw [hf₂ y hy]
      exact hbij₁.mapsTo hy
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ e
      rw [hf₂ y hy, hf₂ y' hy'] at e
      rw [hbij₁.injOn hy hy' e]
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := hbij₁.surjOn hz
      exact ⟨φ₂ y, ⟨y, hy, rfl⟩, hf₂ y hy⟩
  have hcontr₂ : ∀ y ∈ Y₂, ∀ y' ∈ Y₂, D.lgv y = D.lgv y' → D.lgv (f₂ y) = D.lgv (f₂ y') := by
    rw [hR₂.image]
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ hl
    rw [hf₂ y hy, hf₂ y' hy']
    exact hc₂ y hy y' hy' hl
  -- the `VF`-coordinates
  have hK₁' : 0 < K₁' := lt_of_lt_of_le (by have := o'.isLt; omega) hS₁.le
  let o'₁ : Fin K₁' := ⟨0, hK₁'⟩
  have hZ₁one : D.OneVFAt Z₁ o'₁ := hS₁.oneVFAt ho' hBo o'₁ rfl
  -- Lemma 3.4: the `VF`-coordinate of `f` becomes locally `L_TRV`-definable
  obtain ⟨K₃, Y₃, φ₃, hR₃, gl, hgl, hglv⟩ := H.defFun hY₂def hY₂pb (hf₂def.coord o'₁)
  choose f₃c hf₃c hf₃v using fun j => hR₃.tkFun1 hY₂def (hf₂def.coord j)
  let f₃ : (Fin K₃ → M) → (Fin K₁' → M) := fun y j => f₃c j y
  have hf₃ : ∀ y ∈ Y₂, f₃ (φ₃ y) = f₂ y := fun y hy => funext fun j => hf₃v j y hy
  have hf₃def : D.TKFunV S f₃ := tkFunV_of_coords hf₃c
  have hY₃def := hR₃.tkDef hY₂def
  have hY₃pb := hR₃.isRVPullback hY₂pb
  have hbij₃ : Set.BijOn f₃ Y₃ Z₁ := by
    rw [hR₃.image]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      rw [hf₃ y hy]
      exact hbij₂.mapsTo hy
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ e
      rw [hf₃ y hy, hf₃ y' hy'] at e
      rw [hbij₂.injOn hy hy' e]
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := hbij₂.surjOn hz
      exact ⟨φ₃ y, ⟨y, hy, rfl⟩, hf₃ y hy⟩
  have hcontr₃ : ∀ y ∈ Y₃, ∀ y' ∈ Y₃, D.lgv y = D.lgv y' → D.lgv (f₃ y) = D.lgv (f₃ y') := by
    rw [hR₃.image]
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ hl
    rw [hf₃ y hy, hf₃ y' hy']
    exact hcontr₂ y hy y' hy' (hR₃.injOn_lgv.2 y hy y' hy' hl)
  have hloc : D.LocL S Y₃ fun y => f₃ y o'₁ := by
    refine hgl.congr (fun y hy => ?_) (hf₃def.coord o'₁)
    rw [hR₃.image] at hy
    obtain ⟨y₂, hy₂, rfl⟩ := hy
    rw [hglv y₂ hy₂, hf₃ y₂ hy₂]
  have hRA3 := (hR₁.trans hR₂).trans hR₃
  have hK₃ : 0 < K₃ := lt_of_lt_of_le (by have := o.isLt; omega) hRA3.le
  have hY₃one : D.OneVFAt Y₃ ⟨0, hK₃⟩ := hRA3.oneVFAt ho hAo ⟨0, hK₃⟩ rfl
  -- the disc-to-disc reduction
  obtain ⟨K₄, Y₄, φ₄, F₄, o₄, ho₄, hR₄, hF₄, hMD⟩ := H.dtdpStep hYin324 (o := ⟨0, hK₃⟩) rfl
    hY₃def hY₃pb hY₃one hZ₁def hZ₁pb hZ₁one hf₃def hbij₃ hcontr₃ hloc
  have hK₄ : 0 < K₄ := by have := o₄.isLt; omega
  -- Lemma 3.4: `T_B` with `(T_B ∘ f)⁻¹` `rv`-contractible
  choose Gc hGc hGv using fun j =>
    tkFun1_transport hMD.defA hMD.defF hMD.bij.injOn (tkFun1_var (D := D) (P := S) j)
  let G : (Fin K₁' → M) → (Fin K₄ → M) := fun z j => Gc j z
  have hGF : ∀ y ∈ Y₄, G (F₄ y) = y := fun y hy => funext fun j => hGv j y hy
  obtain ⟨K₅, Z₂, ψ₂, hS₂, hc₅⟩ := H.contractV hZ₁def hZ₁pb (tkFunV_of_coords hGc)
  obtain ⟨ℓ₂, T₂, σ₂, hAF₂, hT₂, hT₂v⟩ := hS₂.flatten
  obtain ⟨hlen₂, hslot₂⟩ := hAF₂
  -- the construction of [Yin I, Lemma 5.10]
  let slotsA : List (Fin (K₄ + ℓ₂)) := List.ofFn fun k : Fin ℓ₂ => Fin.natAdd K₄ k
  obtain ⟨TA', hslots, hTA', hiff⟩ := mirror H (o := Fin.castAdd ℓ₂ o₄)
    (o' := Fin.castAdd ℓ₂ o'₁) (by simp [ho₄]) (by simp [o'₁]) T₂ slotsA (hMD.pad ℓ₂ ℓ₂) hT₂
    (fun c hc => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      rw [hslot₂ k hk]
      intro e
      have := congrArg Fin.val e
      simp [o'₁] at this
      omega)
    (by simp [slotsA, hlen₂])
    (fun s hs => by
      simp only [slotsA, List.mem_ofFn] at hs
      obtain ⟨k, rfl⟩ := hs
      intro e
      have := congrArg Fin.val e
      simp [ho₄] at this
      omega)
    (List.nodup_ofFn.mpr fun a b h => by simpa [Fin.ext_iff] using h)
    (by
      rintro _ ⟨y, -, rfl⟩ s hs
      simp only [slotsA, List.mem_ofFn] at hs
      obtain ⟨k, rfl⟩ := hs
      exact padPt_natAdd ℓ₂ y k)
    (by
      rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ hl
      simp only [unpad_padPt] at hl
      rw [hT₂v _ (hMD.bij.mapsTo hy), hT₂v _ (hMD.bij.mapsTo hy'), lgv_comp_equiv_iff] at hl
      have := hc₅ _ (hMD.bij.mapsTo hy) _ (hMD.bij.mapsTo hy') hl
      rw [show (fun j => Gc j (F₄ y)) = y from hGF y hy,
        show (fun j => Gc j (F₄ y')) = y' from hGF y' hy'] at this
      exact (lgv_padPt_eq_iff ℓ₂).mpr this)
  have hlenA : TA'.length = ℓ₂ := by
    have := congrArg List.length hslots
    simpa [slotsA] using this
  have hAFA' : AppendForm TA' := by
    refine ⟨hlenA, fun k hk => ?_⟩
    have := List.getElem_of_eq hslots (by simpa using hk)
    simpa [slotsA] using this
  -- the special bijections, assembled
  have hRA4 := hRA3.trans hR₄
  have hRA5 := hRA4.step hAFA' hTA'
  obtain ⟨ℓA, TA, σA, hAFA, hTA, hTAv⟩ := hRA5.flatten
  have hRB := hS₁.trans hS₂
  obtain ⟨ℓB, TB, σB, hAFB, hTB, hTBv⟩ := hRB.flatten
  refine ⟨ℓA, TA, ℓB, TB, hAFA, hTA, hAFB, hTB, ?_, ?_, ?_⟩
  · have hpb : D.IsRVPullback (D.chainFun TA' '' padTo ℓ₂ Y₄) :=
      (((hR₂.trans hR₃).trans hR₄).step hAFA' hTA').isRVPullback hY₁pb
    have e : D.chainFun TA '' padTo ℓA A = (fun y => y ∘ σA) '' (D.chainFun TA' '' padTo ℓ₂ Y₄) := by
      rw [hRA5.image]
      ext y
      simp only [padTo, Set.image_image, Set.mem_image]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, (hTAv z hz).symm⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, hTAv z hz⟩
    rw [e]
    exact isRVPullback_relabel σA hpb
  · have hpb : D.IsRVPullback Z₂ := hS₂.isRVPullback hZ₁pb
    have e : D.chainFun TB '' padTo ℓB B = (fun y => y ∘ σB) '' Z₂ := by
      rw [hRB.image]
      ext y
      simp only [padTo, Set.image_image, Set.mem_image]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, (hTBv z hz).symm⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, hTBv z hz⟩
    rw [e]
    exact isRVPullback_relabel σB hpb
  · intro a ha a' ha'
    have hFa : ∀ a ∈ A, F₄ (φ₄ (φ₃ (φ₂ (φ₁ a)))) = ψ₁ (f a) := fun a ha => by
      rw [hF₄ _ (hR₃.mem (hR₂.mem (hR₁.mem ha))), hf₃ _ (hR₂.mem (hR₁.mem ha)),
        hf₂ _ (hR₁.mem ha), hf₁ a ha]
    have hx : ∀ a ∈ A, padPt ℓ₂ (φ₄ (φ₃ (φ₂ (φ₁ a)))) ∈ padTo ℓ₂ Y₄ :=
      fun a ha => ⟨_, hR₄.mem (hR₃.mem (hR₂.mem (hR₁.mem ha))), rfl⟩
    have h1 := hiff _ (hx a ha) _ (hx a' ha')
    simp only [unpad_padPt, hFa a ha, hFa a' ha'] at h1
    rw [hT₂v _ (hS₁.mem (hbij.mapsTo ha)), hT₂v _ (hS₁.mem (hbij.mapsTo ha')),
      lgv_comp_equiv_iff] at h1
    rw [hTAv a ha, hTAv a' ha', hTBv _ (hbij.mapsTo ha), hTBv _ (hbij.mapsTo ha'),
      lgv_comp_equiv_iff, lgv_comp_equiv_iff]
    exact h1

/-- **Lemma 3.9.** Let `A ⊆ VF × KΔ^m`, `B ⊆ VF × KΔ^{m'}` be `S`-definable sets and `f : A → B`
an `S`-definable bijection. Then there are special bijections `T_A` on `A` and `T_B` on `B` (in
append form, valid over `S`) such that `A♯ = T_A(A)` and `B♯ = T_B(B)` are `RV`-pullbacks, and a
bijection `f♯_↓ : lg(A♯) → lg(B♯)` with `lg ∘ T_B ∘ f = f♯_↓ ∘ lg ∘ T_A` on `A`. Moreover `lg`-data
correspond exactly (`T_B ∘ f ∘ T_A⁻¹` and its inverse are `rv`-contractible), and a point of `A♯`
that is a degenerate polydisc is sent to a degenerate polydisc of `B♯`, and conversely (the
addendum at the end of the revised proof: `f♯_↓` respects the two degrees).

Assumes the cited [Yin I, Corollary 5.6] (`YinCor56`) and [Yin I, Lemma 3.24] (`YinLemma324`) and
the cited hypotheses of Section 2 (`TConvexQE`, `ResidualStep`, `ValuationalStep`); the base `S` is
closed under `L_TK` with `Γ(S)` nontrivial, and the model is `κ`-saturated with `#S < κ`. -/
theorem lemma_3_9 (hYin : D.YinCor56) (hYin324 : D.YinLemma324)
    {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp) (hS : TKClosed D S)
    (hSΓ : ∃ s ∈ S, s ≠ 0 ∧ |D.vv s| ≠ 1) {κ : Cardinal.{u}}
    (hsat : letI := D.toLTKStructure; SaturatedExtension.IsSat (L := LTK L) M κ)
    (hSκ : Cardinal.mk S < κ) {m m' : ℕ} {A : Set (Fin (m + 1) → M)}
    {B : Set (Fin (m' + 1) → M)} (hA : D.TKDef S A) (hB : D.TKDef S B)
    (hAK : ∀ x ∈ A, ∀ j : Fin (m + 1), j ≠ 0 → x j ∈ D.KΔ)
    (hBK : ∀ x ∈ B, ∀ j : Fin (m' + 1), j ≠ 0 → x j ∈ D.KΔ)
    {f : (Fin (m + 1) → M) → (Fin (m' + 1) → M)} (hf : D.TKFunV S f)
    (hbij : Set.BijOn f A B) :
    ∃ (ℓA : ℕ) (TA : List (SComp M (m + 1 + ℓA))) (ℓB : ℕ)
      (TB : List (SComp M (m' + 1 + ℓB))),
      AppendForm TA ∧ D.Valid S (padTo ℓA A) TA ∧ AppendForm TB ∧ D.Valid S (padTo ℓB B) TB ∧
      D.IsRVPullback (D.chainFun TA '' padTo ℓA A) ∧
      D.IsRVPullback (D.chainFun TB '' padTo ℓB B) ∧
      (∃ g : (Fin (m + 1 + ℓA) → M) → (Fin (m' + 1 + ℓB) → M),
        Set.BijOn g (D.lgv '' (D.chainFun TA '' padTo ℓA A))
          (D.lgv '' (D.chainFun TB '' padTo ℓB B)) ∧
        ∀ a ∈ A, D.lgv (D.chainFun TB (padPt ℓB (f a))) =
          g (D.lgv (D.chainFun TA (padPt ℓA a)))) ∧
      (∀ a ∈ A, ∀ a' ∈ A,
        (D.lgv (D.chainFun TA (padPt ℓA a)) = D.lgv (D.chainFun TA (padPt ℓA a')) ↔
          D.lgv (D.chainFun TB (padPt ℓB (f a))) = D.lgv (D.chainFun TB (padPt ℓB (f a'))))) ∧
      ∀ a ∈ A,
        ((∀ x ∈ D.chainFun TA '' padTo ℓA A, D.lgv x = D.lgv (D.chainFun TA (padPt ℓA a)) →
            x = D.chainFun TA (padPt ℓA a)) ↔
          (∀ y ∈ D.chainFun TB '' padTo ℓB B, D.lgv y = D.lgv (D.chainFun TB (padPt ℓB (f a))) →
            y = D.chainFun TB (padPt ℓB (f a)))) := by
  have H : D.Hyp34 S := ⟨hYin, ⟨Tconvex, hTc⟩, hres, hval, hS, hSΓ, ⟨κ, hsat, hSκ⟩⟩
  have hAo : D.OneVFAt A 0 := fun x hx j hj =>
    (D.toSignedValuedData.lg_of_mem_KΔ (hAK x hx j hj)).symm
  have hBo : D.OneVFAt B 0 := fun x hx j hj =>
    (D.toSignedValuedData.lg_of_mem_KΔ (hBK x hx j hj)).symm
  obtain ⟨ℓA, TA, ℓB, TB, hAFA, hTA, hAFB, hTB, hpbA, hpbB, hiff⟩ :=
    H.lemma39 hYin324 (by simp) (by simp) hA hB hAo hBo hf hbij
  refine ⟨ℓA, TA, ℓB, TB, hAFA, hTA, hAFB, hTB, hpbA, hpbB, ?_, hiff, fun a ha => ?_⟩
  swap
  · -- degenerate polydiscs correspond
    have hinjA := hTA.geoValid.injOn
    have hinjB := hTB.geoValid.injOn
    constructor
    · intro hsA y hy hyl
      obtain ⟨_, ⟨b, hb, rfl⟩, rfl⟩ := hy
      obtain ⟨a', ha', rfl⟩ := hbij.surjOn hb
      have h1 := hsA _ ⟨_, ⟨a', ha', rfl⟩, rfl⟩ ((hiff a' ha' a ha).mpr hyl)
      rw [padPt_injective _ (hinjA ⟨a', ha', rfl⟩ ⟨a, ha, rfl⟩ h1)]
    · intro hsB x hx hxl
      obtain ⟨_, ⟨a', ha', rfl⟩, rfl⟩ := hx
      have h1 := hsB _ ⟨_, ⟨f a', hbij.mapsTo ha', rfl⟩, rfl⟩ ((hiff a' ha' a ha).mp hxl)
      rw [hbij.injOn ha' ha (padPt_injective _
        (hinjB ⟨_, hbij.mapsTo ha', rfl⟩ ⟨_, hbij.mapsTo ha, rfl⟩ h1))]
  -- the contraction `f♯_↓`
  let g : (Fin (m + 1 + ℓA) → M) → (Fin (m' + 1 + ℓB) → M) := fun w =>
    if h : ∃ a ∈ A, D.lgv (D.chainFun TA (padPt ℓA a)) = w then
      D.lgv (D.chainFun TB (padPt ℓB (f h.choose))) else 0
  have hg : ∀ a ∈ A, g (D.lgv (D.chainFun TA (padPt ℓA a))) =
      D.lgv (D.chainFun TB (padPt ℓB (f a))) := by
    intro a ha
    have h : ∃ a' ∈ A, D.lgv (D.chainFun TA (padPt ℓA a')) = D.lgv (D.chainFun TA (padPt ℓA a)) :=
      ⟨a, ha, rfl⟩
    simp only [g, h, ↓reduceDIte]
    exact (hiff _ h.choose_spec.1 a ha).mp h.choose_spec.2
  refine ⟨g, ⟨?_, ?_, ?_⟩, fun a ha => (hg a ha).symm⟩
  · rintro _ ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
    rw [hg a ha]
    exact ⟨_, ⟨_, ⟨f a, hbij.mapsTo ha, rfl⟩, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩ _ ⟨_, ⟨_, ⟨a', ha', rfl⟩, rfl⟩, rfl⟩ e
    rw [hg a ha, hg a' ha'] at e
    exact (hiff a ha a' ha').mpr e
  · rintro _ ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨a, ha, rfl⟩ := hbij.surjOn hb
    exact ⟨_, ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩, hg a ha⟩

end TKVFModel

end PseudoExp.Section2
