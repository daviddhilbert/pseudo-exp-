module

public import PseudoExpSection3.Dtdp

/-!
# Preparations for Lemma 3.9

* `oneVFAt_padTo`, `GeoValid.oneVFAt_image`, `Reach.oneVFAt`: one `VF`-coordinate (the coordinate
  of index `0`) is kept by padding and by special bijections.
* `GeoValid.translate0`, `Reach.translate`: on the preimage of a polydisc, successive special
  bijections translate the `VF`-coordinate by a constant.
* `OneVF.polyd_iff_at`: the polydisc of a point whose `VF`-coordinate is not frozen.
* `MirrorData.pad`: the data of the construction survive padding with zero coordinates.
* `Hyp34.contractFun`, `Hyp34.contractV`: a definable function, or vector of functions, becomes
  `rv`-contractible after successive special bijections (Lemma 3.4 for functions).
* `Hyp34.sepType`: finitely many separations at once, with any finite index type.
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

@[simp] theorem padPt_castAdd {K : ℕ} (ℓ : ℕ) (x : Fin K → M) (i : Fin K) :
    padPt ℓ x (Fin.castAdd ℓ i) = x i := by
  simp [padPt]

theorem lgv_padPt_eq_iff {K : ℕ} (ℓ : ℕ) {x x' : Fin K → M} :
    D.lgv (padPt ℓ x) = D.lgv (padPt ℓ x') ↔ D.lgv x = D.lgv x' := by
  refine ⟨fun h => ?_, fun h => by rw [lgv_padPt, lgv_padPt, h]⟩
  rw [lgv_padPt, lgv_padPt] at h
  simpa using congrArg (unpad ℓ) h

theorem padPt_injective {K : ℕ} (ℓ : ℕ) : Function.Injective (padPt (M := M) (N := K) ℓ) :=
  fun x x' h => by simpa using congrArg (unpad ℓ) h

/-! ### One `VF`-coordinate -/

theorem oneVFAt_padTo {K : ℕ} {X : Set (Fin K → M)} {o : Fin K} (hX : D.OneVFAt X o) (ℓ : ℕ) :
    D.OneVFAt (padTo ℓ X) (Fin.castAdd ℓ o) := by
  rintro _ ⟨x, hx, rfl⟩ j hj
  induction j using Fin.addCases with
  | left i =>
    have hi : i ≠ o := fun e => hj (e ▸ rfl)
    simp only [padPt_castAdd]
    exact hX x hx i hi
  | right k => simp [D.lg_zero]

theorem GeoValid.oneVFAt_image {K : ℕ} {X : Set (Fin K → M)} {cs : List (SComp M K)}
    (h : D.GeoValid X cs) {o : Fin K} (ho : o.val = 0) (hX : D.OneVFAt X o) :
    D.OneVFAt (D.chainFun cs '' X) o := by
  obtain ⟨p, rfl⟩ : ∃ p, K = p + 1 := ⟨K - 1, by have := o.isLt; omega⟩
  obtain rfl : o = 0 := Fin.ext (by simp [ho])
  exact h.oneVF_image hX

theorem Reach.le {K K' : ℕ} {X : Set (Fin K → M)} {Y : Set (Fin K' → M)}
    {φ : (Fin K → M) → (Fin K' → M)} (h : D.Reach S X Y φ) : K ≤ K' := by
  induction h with
  | refl => exact le_rfl
  | step _ _ _ ih => exact ih.trans (Nat.le_add_right _ _)

theorem Reach.oneVFAt {K K' : ℕ} {X : Set (Fin K → M)} {Y : Set (Fin K' → M)}
    {φ : (Fin K → M) → (Fin K' → M)} (h : D.Reach S X Y φ) {o : Fin K} (ho : o.val = 0)
    (hX : D.OneVFAt X o) : ∀ o' : Fin K', o'.val = 0 → D.OneVFAt Y o' := by
  induction h with
  | refl =>
    intro o' ho'
    obtain rfl : o' = o := Fin.ext (ho'.trans ho.symm)
    exact hX
  | @step K₁ Y₁ φ₁ ℓ cs hR _ hcs ih =>
    intro o' ho'
    have hK₁ : 0 < K₁ := lt_of_lt_of_le (by have := o.isLt; omega) hR.le
    have h2 := oneVFAt_padTo (ih ⟨0, hK₁⟩ rfl) ℓ
    obtain rfl : o' = Fin.castAdd ℓ ⟨0, hK₁⟩ := Fin.ext (by simp [ho'])
    exact GeoValid.oneVFAt_image hcs.geoValid (by simp) h2

/-! ### Translations -/

theorem GeoValid.translate0 {K : ℕ} {X : Set (Fin K → M)} {cs : List (SComp M K)}
    (h : D.GeoValid X cs) {o : Fin K} (ho : o.val = 0) (hX : D.OneVFAt X o) {x y : Fin K → M}
    (hx : x ∈ X) (hy : y ∈ X) (he : D.lgv (D.chainFun cs x) = D.lgv (D.chainFun cs y)) :
    D.chainFun cs x o - D.chainFun cs y o = x o - y o := by
  obtain ⟨p, rfl⟩ : ∃ p, K = p + 1 := ⟨K - 1, by have := o.isLt; omega⟩
  obtain rfl : o = 0 := Fin.ext (by simp [ho])
  exact (h.translate hX hx hy he).1

/-- On the preimage of a polydisc, successive special bijections translate the `VF`-coordinate
by a constant. -/
theorem Reach.translate {K K' : ℕ} {X : Set (Fin K → M)} {Y : Set (Fin K' → M)}
    {φ : (Fin K → M) → (Fin K' → M)} (h : D.Reach S X Y φ) {o : Fin K} (ho : o.val = 0)
    (hX : D.OneVFAt X o) : ∀ {x x' : Fin K → M}, x ∈ X → x' ∈ X →
      D.lgv (φ x) = D.lgv (φ x') → ∀ o' : Fin K', o'.val = 0 → φ x o' - φ x' o' = x o - x' o := by
  induction h with
  | refl =>
    intro x x' _ _ _ o' ho'
    obtain rfl : o' = o := Fin.ext (ho'.trans ho.symm)
    rfl
  | @step K₁ Y₁ φ₁ ℓ cs hR _ hcs ih =>
    intro x x' hx hx' he o' ho'
    have hK₁ : 0 < K₁ := lt_of_lt_of_le (by have := o.isLt; omega) hR.le
    have hm : ∀ z ∈ X, padPt ℓ (φ₁ z) ∈ padTo ℓ Y₁ := fun z hz => ⟨_, hR.mem hz, rfl⟩
    have hl : D.lgv (padPt ℓ (φ₁ x)) = D.lgv (padPt ℓ (φ₁ x')) :=
      hcs.geoValid.lgv_eq_of_lgv_eq (hm x hx) (hm x' hx') he
    have h1 := ih hx hx' ((lgv_padPt_eq_iff ℓ).mp hl) ⟨0, hK₁⟩ rfl
    have hY₁ := hR.oneVFAt ho hX ⟨0, hK₁⟩ rfl
    obtain rfl : o' = Fin.castAdd ℓ ⟨0, hK₁⟩ := Fin.ext (by simp [ho'])
    have h2 := GeoValid.translate0 hcs.geoValid (by simp) (oneVFAt_padTo hY₁ ℓ) (hm x hx) (hm x' hx') he
    simp only [padPt_castAdd] at h2
    exact h2.trans h1

/-! ### Polydiscs -/

/-- The polydisc of a point whose `VF`-coordinate is not frozen: the `VF`-coordinate runs over
the `rv`-disc, the other coordinates are fixed. -/
theorem OneVF.polyd_iff_at {K : ℕ} {A : Set (Fin K → M)} {o : Fin K} (ho : o.val = 0)
    (hA : D.OneVFAt A o) (hApb : D.IsRVPullback A) {a : Fin K → M} (ha : a ∈ A)
    (hnf : o ∉ D.frozen A (D.lgv a)) (y : Fin K → M) :
    (y ∈ A ∧ D.lgv y = D.lgv a) ↔ (D.lg (y o) = D.lg (a o) ∧ ∀ j, j ≠ o → y j = a j) := by
  obtain ⟨p, rfl⟩ : ∃ p, K = p + 1 := ⟨K - 1, by have := o.isLt; omega⟩
  obtain rfl : o = 0 := Fin.ext (by simp [ho])
  exact OneVF.polyd_iff hA hApb ha hnf y

/-- In an `RV`-pullback with one `VF`-coordinate, a polydisc where it is frozen is a point. -/
theorem OneVF.eq_of_frozen_at {K : ℕ} {A : Set (Fin K → M)} {o : Fin K} (ho : o.val = 0)
    (hA : D.OneVFAt A o) {a y : Fin K → M} (ha : a ∈ A) (hy : y ∈ A) (hl : D.lgv y = D.lgv a)
    (h0 : o ∈ D.frozen A (D.lgv a)) : y = a := by
  obtain ⟨p, rfl⟩ : ∃ p, K = p + 1 := ⟨K - 1, by have := o.isLt; omega⟩
  obtain rfl : o = 0 := Fin.ext (by simp [ho])
  exact OneVF.eq_of_frozen hA ha hy hl h0

/-! ### Padding the data of the construction -/

theorem mem_frozen_padTo {K : ℕ} {X : Set (Fin K → M)} {i : Fin K} {a : Fin K → M} (ℓ : ℕ)
    (h : i ∈ D.frozen X (D.lgv a)) : Fin.castAdd ℓ i ∈ D.frozen (padTo ℓ X) (D.lgv (padPt ℓ a)) := by
  rintro _ ⟨y, hy, rfl⟩ hl
  rw [lgv_padPt_eq_iff] at hl
  rw [lgv_padPt]
  simp only [padPt_castAdd]
  exact h y hy hl

theorem MirrorData.pad {K K' : ℕ} {o : Fin K} {o' : Fin K'} {A : Set (Fin K → M)}
    {B : Set (Fin K' → M)} {F : (Fin K → M) → (Fin K' → M)} (h : D.MirrorData S o o' A B F)
    (ℓ ℓ' : ℕ) :
    D.MirrorData S (Fin.castAdd ℓ o) (Fin.castAdd ℓ' o') (padTo ℓ A) (padTo ℓ' B)
      (fun x => padPt ℓ' (F (unpad ℓ x))) := by
  have himg : ∀ a, (fun x => padPt ℓ' (F (unpad ℓ x))) (padPt ℓ a) = padPt ℓ' (F a) :=
    fun a => by simp
  refine ⟨oneVFAt_padTo h.oneA ℓ, oneVFAt_padTo h.oneB ℓ', isRVPullback_padTo h.pbA ℓ,
    isRVPullback_padTo h.pbB ℓ', tkDef_padTo h.defA ℓ, tkDef_padTo h.defB ℓ',
    ((tkFunV_comp_map (Fin.castAdd ℓ)).comp h.defF).comp (tkFunV_padPt ℓ'), ⟨?_, ?_, ?_⟩, ?_, ?_,
    ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    rw [himg]
    exact ⟨F a, h.bij.mapsTo ha, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ e
    rw [himg, himg] at e
    rw [h.bij.injOn ha ha' (padPt_injective ℓ' e)]
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨a, ha, rfl⟩ := h.bij.surjOn hb
    exact ⟨padPt ℓ a, ⟨a, ha, rfl⟩, himg a⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ hl
    simp only [unpad_padPt]
    rw [lgv_padPt_eq_iff]
    exact h.contr a ha a' ha' ((lgv_padPt_eq_iff ℓ).mp hl)
  · rintro _ ⟨a, ha, rfl⟩ hnf
    have hnf' : o ∉ D.frozen A (D.lgv a) := fun h' => hnf (mem_frozen_padTo ℓ h')
    obtain ⟨c, r, hr, hd⟩ := h.disc a ha hnf'
    refine ⟨c, r, hr, ?_⟩
    rintro _ ⟨b, hb, rfl⟩ hbl
    simp only [unpad_padPt] at hbl
    rw [lgv_padPt_eq_iff] at hbl
    have e : (padPt ℓ' b ∈ (fun x => padPt ℓ' (F (unpad ℓ x))) ''
        {a' | a' ∈ padTo ℓ A ∧ D.lgv a' = D.lgv (padPt ℓ a)}) ↔
        b ∈ F '' {a' | a' ∈ A ∧ D.lgv a' = D.lgv a} := by
      constructor
      · rintro ⟨_, ⟨⟨a', ha', rfl⟩, hl⟩, he⟩
        rw [himg] at he
        exact ⟨a', ⟨ha', (lgv_padPt_eq_iff ℓ).mp hl⟩, padPt_injective ℓ' he⟩
      · rintro ⟨a', ⟨ha', hl⟩, rfl⟩
        exact ⟨padPt ℓ a', ⟨⟨a', ha', rfl⟩, (lgv_padPt_eq_iff ℓ).mpr hl⟩, himg a'⟩
    rw [e, hd b hb hbl, padPt_castAdd]
  · rintro _ ⟨a, ha, rfl⟩ hnf _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩ _ ⟨x, hx, rfl⟩ hul hu'l hxl
    have hnf' : o ∉ D.frozen A (D.lgv a) := fun h' => hnf (mem_frozen_padTo ℓ h')
    simp only [unpad_padPt, padPt_castAdd]
    exact h.rvaff a ha hnf' u hu u' hu' x hx ((lgv_padPt_eq_iff ℓ).mp hul)
      ((lgv_padPt_eq_iff ℓ).mp hu'l) ((lgv_padPt_eq_iff ℓ).mp hxl)

/-! ### Contracting functions -/

/-- **Lemma 3.4 for a definable function**: after successive special bijections, a function
definable over `S` is `rv`-contractible. -/
theorem Hyp34.contractFun (H : D.Hyp34 S) {K : ℕ} {X : Set (Fin K → M)} (hX : D.TKDef S X)
    (hXpb : D.IsRVPullback X) {τ : (Fin K → M) → M} (hτ : D.TKFun1 S τ) :
    ∃ (K' : ℕ) (Y : Set (Fin K' → M)) (φ : (Fin K → M) → (Fin K' → M)), D.Reach S X Y φ ∧
      ∀ x ∈ X, ∀ x' ∈ X, D.lgv (φ x) = D.lgv (φ x') → D.lg (τ x) = D.lg (τ x') := by
  obtain ⟨K₁, Y₁, φ₁, hR₁, g, hg, hgv⟩ := H.defFun hX hXpb hτ
  obtain ⟨K₂, Y₂, φ₂, hR₂, hc⟩ := H.contract (hR₁.tkDef hX) (hR₁.isRVPullback hXpb) hg
  refine ⟨K₂, Y₂, φ₂ ∘ φ₁, hR₁.trans hR₂, fun x hx x' hx' hl => ?_⟩
  have := hc _ (hR₁.mem hx) _ (hR₁.mem hx') hl
  rwa [hgv x hx, hgv x' hx'] at this

/-- **Lemma 3.4 for a vector of definable functions.** -/
theorem Hyp34.contractV (H : D.Hyp34 S) {K n : ℕ} {X : Set (Fin K → M)} (hX : D.TKDef S X)
    (hXpb : D.IsRVPullback X) {F : (Fin K → M) → (Fin n → M)} (hF : D.TKFunV S F) :
    ∃ (K' : ℕ) (Y : Set (Fin K' → M)) (φ : (Fin K → M) → (Fin K' → M)), D.Reach S X Y φ ∧
      ∀ x ∈ X, ∀ x' ∈ X, D.lgv (φ x) = D.lgv (φ x') → D.lgv (F x) = D.lgv (F x') := by
  suffices h : ∀ m ≤ n, ∃ (K' : ℕ) (Y : Set (Fin K' → M)) (φ : (Fin K → M) → (Fin K' → M)),
      D.Reach S X Y φ ∧ ∀ x ∈ X, ∀ x' ∈ X, D.lgv (φ x) = D.lgv (φ x') →
        ∀ j : Fin n, j.val < m → D.lg (F x j) = D.lg (F x' j) by
    obtain ⟨K', Y, φ, hR, h⟩ := h n le_rfl
    exact ⟨K', Y, φ, hR, fun x hx x' hx' hl => funext fun j => h x hx x' hx' hl j j.isLt⟩
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨K, X, id, Reach.refl, fun _ _ _ _ _ j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm
    obtain ⟨K₁, Y₁, φ₁, hR₁, h₁⟩ := ih (by omega)
    obtain ⟨g, hg, hgv⟩ := hR₁.tkFun1 hX (hF.coord ⟨m, by omega⟩)
    obtain ⟨K₂, Y₂, φ₂, hR₂, h₂⟩ := H.contractFun (hR₁.tkDef hX) (hR₁.isRVPullback hXpb) hg
    refine ⟨K₂, Y₂, φ₂ ∘ φ₁, hR₁.trans hR₂, fun x hx x' hx' hl j hj => ?_⟩
    have hl₁ : D.lgv (φ₁ x) = D.lgv (φ₁ x') :=
      hR₂.injOn_lgv.2 _ (hR₁.mem hx) _ (hR₁.mem hx') hl
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · exact h₁ x hx x' hx' hl₁ j hj
    · have := h₂ _ (hR₁.mem hx) _ (hR₁.mem hx') hl
      rw [hgv x hx, hgv x' hx'] at this
      have e : j = ⟨m, by omega⟩ := Fin.ext hj
      rw [e]
      exact this

/-- **Finitely many separations at once**, with any finite index type. -/
theorem Hyp34.sepType (H : D.Hyp34 S) {K : ℕ} {B : Set (Fin K → M)} (hB : D.TKDef S B)
    (hBpb : D.IsRVPullback B) {ι : Type*} [Fintype ι] {Xs : ι → Set (Fin K → M)}
    (hXs : ∀ i, D.TKDef S (Xs i)) :
    ∃ (K' : ℕ) (Y : Set (Fin K' → M)) (φ : (Fin K → M) → (Fin K' → M)), D.Reach S B Y φ ∧
      ∀ i, ∀ z ∈ B, ∀ z' ∈ B, D.lgv (φ z) = D.lgv (φ z') → (z ∈ Xs i ↔ z' ∈ Xs i) := by
  let e := Fintype.equivFin ι
  obtain ⟨K', Y, φ, hR, h⟩ := H.sepFin hB hBpb (Xs := fun k => Xs (e.symm k)) fun k => hXs _
  refine ⟨K', Y, φ, hR, fun i z hz z' hz' hl => ?_⟩
  have := h (e i) z hz z' hz' hl
  simpa using this

end TKVFModel

end PseudoExp.Section2
