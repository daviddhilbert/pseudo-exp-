module

public import PseudoExpSection4.CompClass
public import PseudoExpSection3.Lemma39

/-!
# Lemma 4.19: the kernel with one `VF`-coordinate

* `Hyp4K.gcls_eq_of_span`: if `α : A → X` and `β : A → Y` are `S`-definable bijections onto
  `S`-definable sets, `α a`, `α a'` lie in the same `lg`-fiber iff `β a`, `β a'` do, and the
  numbers of coordinates not frozen agree, then the graded `lg`-data of `X` and `Y` have the same
  class.
* `Hyp4K.gcls_padTo`: padding by zero coordinates does not change that class.
* For an `RV`-pullback with one `VF`-coordinate, a polydisc has at most one coordinate not frozen,
  and none iff it is a point (`card_compl_frozenFS_le_one`, `card_compl_frozenFS_eq_zero_iff`).
* `Hyp4.toDE2_eq_of_bijOn`: an `S`-definable bijection between `S`-definable `RV`-pullbacks with one
  `VF`-coordinate preserves `τ = toDE2 ∘ gcls ∘ pullbackG` (Lemma 3.9, then Lemma 4.14).
* `Hyp4.lemma_4_19`: Lemma 4.19, for definable sets in `VF × KΔ^m` and arbitrary special
  bijections onto `RV`-pullbacks; by Remark 4.12 (`Hyp4K.isp_iff`) the conclusion is
  `(U, V) ∈ isp` for the two contractions, read in a common `Λ[≤ n]`.
-/

@[expose] public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 PseudoExp.Section4
  Polynomial SignedValuedData

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

variable {D : TKVFModel hT hexp M} {S : Set M}

theorem compl_frozenFS {N : ℕ} (X : Set (Fin N → M)) (x : Fin N → M) :
    (frozenFS D X x)ᶜ = D.nfSet X (D.lgv x) := by
  ext i; simp [mem_frozenFS, nfSet]

theorem codesOf_eq_empty {N : ℕ} {X A : Set (Fin N → M)} {k : ℕ} (hk : N < k) :
    codesOf D X A k = ∅ := by
  ext u
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨x, -, -, rfl, -⟩
  have := (Finset.card_le_univ (frozenFS D X x)ᶜ).trans (by simp : _ ≤ N)
  omega

theorem Hyp4K.coeff_gcls_pullbackG' (H : D.Hyp4K S) {N : ℕ} {X : Set (Fin N → M)}
    (hX : D.TKDef S X) (k : ℕ) :
    (H.gcls (pullbackG H.closed hX)).coeff k = H.vdd.cls (D.toK (codesOf D X X k)) := by
  rcases le_or_gt k N with hk | hk
  · exact H.coeff_gcls_pullbackG hX hk
  · rw [H.coeff_gcls_pullbackG_of_lt hX hk, codesOf_eq_empty hk]
    exact (H.cls_empty _).symm

/-- **Two `RV`-pullbacks parametrized compatibly have the same graded class.** -/
theorem Hyp4K.gcls_eq_of_span (H : D.Hyp4K S) {a N N' : ℕ} {A : Set (Fin a → M)}
    {X : Set (Fin N → M)} {Y : Set (Fin N' → M)} (hA : D.TKDef S A) (hX : D.TKDef S X)
    (hY : D.TKDef S Y) {α : (Fin a → M) → (Fin N → M)} {β : (Fin a → M) → (Fin N' → M)}
    (hα : D.TKFunV S α) (hβ : D.TKFunV S β) (hαb : Set.BijOn α A X) (hβb : Set.BijOn β A Y)
    (hlv : ∀ x ∈ A, ∀ x' ∈ A, D.lgv (α x) = D.lgv (α x') ↔ D.lgv (β x) = D.lgv (β x'))
    (hdeg : ∀ x ∈ A, (frozenFS D Y (β x))ᶜ.card = (frozenFS D X (α x))ᶜ.card) :
    H.gcls (pullbackG H.closed hX) = H.gcls (pullbackG H.closed hY) := by
  have hS := H.closed
  ext k
  rw [H.coeff_gcls_pullbackG', H.coeff_gcls_pullbackG']
  -- the graph of the correspondence of codes
  let G : Set (Fin (N + N + N + (N' + N' + N')) → M) :=
    {z | ∃ x ∈ A, (frozenFS D X (α x))ᶜ.card = k ∧
      Fin.append (codeF D (frozenFS D X (α x)) (α x)) (codeF D (frozenFS D Y (β x)) (β x)) = z}
  have hGeq : G = ⋃ F ∈ Finset.univ.filter (fun F : Finset (Fin N) => Fᶜ.card = k),
      ⋃ F' ∈ (Finset.univ : Finset (Finset (Fin N'))),
        (fun x => Fin.append (codeF D F (α x)) (codeF D F' (β x))) ''
          (A ∩ α ⁻¹' patSet (D := D) X F ∩ β ⁻¹' patSet (D := D) Y F') := by
    ext z
    simp only [G, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_image,
      Set.mem_inter_iff, Set.mem_preimage, mem_patSet_iff, exists_prop]
    constructor
    · rintro ⟨x, hx, hk, rfl⟩
      exact ⟨_, hk, _, x, ⟨⟨hx, hαb.mapsTo hx, rfl⟩, hβb.mapsTo hx, rfl⟩, rfl⟩
    · rintro ⟨F, hk, F', x, ⟨⟨hx, -, rfl⟩, -, rfl⟩, rfl⟩
      exact ⟨x, hx, hk, rfl⟩
  have hGdef : D.TKDef S G := by
    let _ := D.toLTKStructure
    rw [hGeq]
    refine Set.definable_biUnion_finset (fun F => ?_) _
    refine Set.definable_biUnion_finset (fun F' => ?_) _
    refine FirstOrder.Language.Calc.DefFun.image ?_
      ((hA.inter (hα.preimage (tkDef_patSet hX F))).inter (hβ.preimage (tkDef_patSet hY F')))
    refine tkFunV_of_coords fun j => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]
      exact (hα.comp (tkFunV_codeF hS F)).coord j
    · simp only [Fin.append_right]
      exact (hβ.comp (tkFunV_codeF hS F')).coord j
  have hGK : ∀ z ∈ G, ∀ j, z j ∈ D.K := by
    rintro _ ⟨x, -, -, rfl⟩ j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [Fin.append_left]; exact codeF_mem_K _ _ _
    · rw [Fin.append_right]; exact codeF_mem_K _ _ _
  have hX' : D.TKDef S (codesOf D X X k) := tkDef_codesOf hS hX hX k
  have hY' : D.TKDef S (codesOf D Y Y k) := tkDef_codesOf hS hY hY k
  -- the two projections are bijections
  have h1 : Set.BijOn (fun z : Fin (N + N + N + (N' + N' + N')) → M =>
      z ∘ Fin.castAdd (N' + N' + N')) G (codesOf D X X k) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, hk, rfl⟩
      refine ⟨α x, hαb.mapsTo hx, hαb.mapsTo hx, hk, ?_⟩
      funext j; exact (Fin.append_left _ _ j).symm
    · rintro _ ⟨x, hx, -, rfl⟩ _ ⟨x', hx', -, rfl⟩ e
      have e' : codeF D (frozenFS D X (α x)) (α x) = codeF D (frozenFS D X (α x')) (α x') := by
        funext j; have := congrFun e j; simpa using this
      obtain ⟨-, hl⟩ := codeF_inj e'
      have hl' := (hlv x hx x' hx').mp hl
      show Fin.append _ _ = Fin.append _ _
      rw [e', frozenFS_congr (X := Y) hl', codeF_congr _ hl']
    · rintro _ ⟨y, hy, -, hk, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hαb.surjOn hy
      exact ⟨_, ⟨x, hx, hk, rfl⟩, by funext j; exact Fin.append_left _ _ j⟩
  have h2 : Set.BijOn (fun z : Fin (N + N + N + (N' + N' + N')) → M =>
      z ∘ Fin.natAdd (N + N + N)) G (codesOf D Y Y k) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, hk, rfl⟩
      refine ⟨β x, hβb.mapsTo hx, hβb.mapsTo hx, (hdeg x hx).trans hk, ?_⟩
      funext j; exact (Fin.append_right _ _ j).symm
    · rintro _ ⟨x, hx, -, rfl⟩ _ ⟨x', hx', -, rfl⟩ e
      have e' : codeF D (frozenFS D Y (β x)) (β x) = codeF D (frozenFS D Y (β x')) (β x') := by
        funext j; have := congrFun e j; simpa using this
      obtain ⟨-, hl⟩ := codeF_inj e'
      have hl' := (hlv x hx x' hx').mpr hl
      show Fin.append _ _ = Fin.append _ _
      rw [e', frozenFS_congr (X := X) hl', codeF_congr _ hl']
    · rintro _ ⟨y, hy, -, hk, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hβb.surjOn hy
      exact ⟨_, ⟨x, hx, (hdeg x hx).symm.trans hk, rfl⟩,
        by funext j; exact Fin.append_right _ _ j⟩
  rw [← H.cls_eq_of_bijOn hGdef hX' hGK (fun u hu => codesOf_subK hu) _
    (tkFunV_comp_map _) h1,
    ← H.cls_eq_of_bijOn hGdef hY' hGK (fun u hu => codesOf_subK hu) _ (tkFunV_comp_map _) h2]

/-! ### Padding -/

theorem card_compl_frozenFS_padTo {N : ℕ} {X : Set (Fin N → M)} {x : Fin N → M} (hx : x ∈ X)
    (ℓ : ℕ) :
    (frozenFS D (padTo ℓ X) (padPt ℓ x))ᶜ.card = (frozenFS D X x)ᶜ.card := by
  rw [compl_frozenFS, compl_frozenFS]
  refine le_antisymm (nfSet_padTo_card hx ℓ) ?_
  have hsub : (D.nfSet X (D.lgv x)).map (Fin.castAddEmb ℓ) ⊆
      D.nfSet (padTo ℓ X) (D.lgv (padPt ℓ x)) := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hq
    simp only [nfSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    intro hfr
    apply hj
    intro y hy hl
    have := hfr (padPt ℓ y) ⟨y, hy, rfl⟩ (by rw [lgv_padPt, lgv_padPt, hl])
    rw [lgv_padPt] at this
    simpa [padPt] using this
  exact (Finset.card_map _).symm.le.trans (Finset.card_le_card hsub)

theorem Hyp4K.gcls_padTo (H : D.Hyp4K S) {N : ℕ} {X : Set (Fin N → M)} (hX : D.TKDef S X)
    (ℓ : ℕ) (hXp : D.TKDef S (padTo ℓ X)) :
    H.gcls (pullbackG H.closed hXp) = H.gcls (pullbackG H.closed hX) := by
  refine (H.gcls_eq_of_span hX hX hXp (α := id) (β := padPt ℓ) (tkFunV_comp_map id)
    (tkFunV_padPt ℓ) (Set.bijOn_id X) ((padPt_injective ℓ).injOn.bijOn_image) (fun x _ x' _ => ?_)
    (fun x hx => card_compl_frozenFS_padTo hx ℓ)).symm
  exact (lgv_padPt_eq_iff ℓ).symm

/-! ### One `VF`-coordinate -/

theorem card_compl_frozenFS_le_one {K : ℕ} {X : Set (Fin K → M)} {o : Fin K}
    (hXo : D.OneVFAt X o) (x : Fin K → M) : (frozenFS D X x)ᶜ.card ≤ 1 := by
  have hsub : (frozenFS D X x)ᶜ ⊆ {o} := by
    intro j hj
    by_contra hjo
    rw [Finset.mem_singleton] at hjo
    apply Finset.mem_compl.mp hj
    rw [mem_frozenFS]
    intro y hy hl
    rw [hXo y hy j hjo]
    exact congrFun hl j
  exact (Finset.card_le_card hsub).trans (Finset.card_singleton o).le

theorem card_compl_frozenFS_eq_zero_iff {K : ℕ} {X : Set (Fin K → M)} (hpb : D.IsRVPullback X)
    {x : Fin K → M} (hx : x ∈ X) :
    (frozenFS D X x)ᶜ.card = 0 ↔ ∀ x' ∈ X, D.lgv x' = D.lgv x → x' = x := by
  rw [Finset.card_eq_zero, Finset.compl_eq_empty_iff]
  constructor
  · intro h x' hx' hl
    funext j
    have hj : j ∈ frozenFS D X x := h ▸ Finset.mem_univ j
    rw [mem_frozenFS] at hj
    rw [hj x' hx' hl, hj x hx rfl]
  · intro h
    ext j
    simp only [Finset.mem_univ, iff_true]
    by_contra hj
    rw [mem_frozenFS] at hj
    have hxj : x j ≠ 0 := by
      intro h0; apply hj
      intro y hy hyx
      have : D.lg (y j) = D.lg (x j) := congrFun hyx j
      rw [h0, D.lg_zero] at this
      simp only [lgv, h0, D.lg_zero]
      exact D.lg_eq_zero_iff.mp this
    obtain ⟨t, ht, htx⟩ := D.toSignedValuedData.exists_ne_lg_eq hxj
    have hlv : D.lgv (Function.update x j t) = D.lgv x := by
      funext k
      by_cases hk : k = j
      · subst hk; simp [lgv, ht]
      · simp [lgv, Function.update_of_ne hk]
    have hx' : Function.update x j t ∈ X := hpb.hullPolydisc_subset hx ⟨hlv, fun k hk => by
      have hkj : k ≠ j := fun e => hj (e ▸ hk)
      rw [Function.update_of_ne hkj]
      exact hk x hx rfl⟩
    have := congrFun (h _ hx' hlv) j
    rw [Function.update_self] at this
    exact htx this


/-! ### `τ` with one `VF`-coordinate -/

/-- **`τ` is invariant with one `VF`-coordinate.** An `S`-definable bijection between `S`-definable
`RV`-pullbacks with one `VF`-coordinate (all other coordinates in `KΔ`) preserves the class in
`𝒪 ⌞ 𝒪` of the graded `lg`-data. -/
theorem Hyp4.toDE2_eq_of_bijOn (H : D.Hyp4 S) (h324 : D.YinLemma324) {K K' : ℕ}
    {X : Set (Fin K → M)} {Y : Set (Fin K' → M)} (hX : D.TKDef S X) (hY : D.TKDef S Y)
    (hXpb : D.IsRVPullback X) (hYpb : D.IsRVPullback Y) {o : Fin K} (ho : o.val = 0)
    (hXo : D.OneVFAt X o) {o' : Fin K'} (ho' : o'.val = 0) (hYo : D.OneVFAt Y o')
    {f : (Fin K → M) → (Fin K' → M)} (hf : D.TKFunV S f) (hbij : Set.BijOn f X Y) :
    toDE2 (H.gcls (pullbackG H.closed hX)) = toDE2 (H.gcls (pullbackG H.closed hY)) := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by have := o.isLt; omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', K' = k' + 1 := ⟨K' - 1, by have := o'.isLt; omega⟩
  obtain rfl : o = 0 := Fin.ext (by simp [ho])
  obtain rfl : o' = 0 := Fin.ext (by simp [ho'])
  have hXK : ∀ x ∈ X, ∀ j : Fin (k + 1), j ≠ 0 → x j ∈ D.KΔ := fun x hx j hj => by
    rw [hXo x hx j hj]; exact D.lg_mem_KΔ _
  have hYK : ∀ y ∈ Y, ∀ j : Fin (k' + 1), j ≠ 0 → y j ∈ D.KΔ := fun y hy j hj => by
    rw [hYo y hy j hj]; exact D.lg_mem_KΔ _
  obtain ⟨ℓA, TA, ℓB, TB, -, hvA, -, hvB, hpbA, hpbB, -, hfib, hdg⟩ :=
    lemma_3_9 H.yin h324 H.tconvex H.res H.val H.closed H.gamma H.sat H.card hX hY hXK hYK hf hbij
  have hα := tkFunV_chain_pad hvA
  have hαB := tkFunV_chain_pad hvB
  have eA : (fun x => D.chainFun TA (padPt ℓA x)) '' X = D.chainFun TA '' padTo ℓA X := by
    rw [padTo, Set.image_image]
  have eB : (fun y => D.chainFun TB (padPt ℓB y)) '' Y = D.chainFun TB '' padTo ℓB Y := by
    rw [padTo, Set.image_image]
  have hXA : D.TKDef S (D.chainFun TA '' padTo ℓA X) := eA ▸ tkDef_image hX hα
  have hYB : D.TKDef S (D.chainFun TB '' padTo ℓB Y) := eB ▸ tkDef_image hY hαB
  have hαb : Set.BijOn (fun x => D.chainFun TA (padPt ℓA x)) X (D.chainFun TA '' padTo ℓA X) :=
    eA ▸ (chain_pad_injOn hvA).bijOn_image
  have hαBb : Set.BijOn (fun y => D.chainFun TB (padPt ℓB y)) Y (D.chainFun TB '' padTo ℓB Y) :=
    eB ▸ (chain_pad_injOn hvB).bijOn_image
  have hoA : D.OneVFAt (D.chainFun TA '' padTo ℓA X) (Fin.castAdd ℓA 0) :=
    GeoValid.oneVFAt_image hvA.geoValid (by simp) (oneVFAt_padTo hXo ℓA)
  have hoB : D.OneVFAt (D.chainFun TB '' padTo ℓB Y) (Fin.castAdd ℓB 0) :=
    GeoValid.oneVFAt_image hvB.geoValid (by simp) (oneVFAt_padTo hYo ℓB)
  have e1 := H.gcls_eq_of_span hX hXA hYB hα (hf.comp hαB) hαb (hαBb.comp hbij) hfib
    (fun a ha => by
      have h1 := card_compl_frozenFS_le_one hoA (D.chainFun TA (padPt ℓA a))
      have h2 := card_compl_frozenFS_le_one hoB (D.chainFun TB (padPt ℓB (f a)))
      have h3 := card_compl_frozenFS_eq_zero_iff hpbA (hαb.mapsTo ha)
      have h4 := card_compl_frozenFS_eq_zero_iff hpbB (hαBb.mapsTo (hbij.mapsTo ha))
      have h5 := hdg a ha
      show (frozenFS D _ (D.chainFun TB (padPt ℓB (f a))))ᶜ.card =
        (frozenFS D _ (D.chainFun TA (padPt ℓA a)))ᶜ.card
      by_cases hz : (frozenFS D (D.chainFun TA '' padTo ℓA X)
          (D.chainFun TA (padPt ℓA a)))ᶜ.card = 0
      · rw [hz]; exact h4.mpr (h5.mp (h3.mp hz))
      · have : (frozenFS D (D.chainFun TB '' padTo ℓB Y)
            (D.chainFun TB (padPt ℓB (f a))))ᶜ.card ≠ 0 := fun h0 =>
          hz (h3.mpr (h5.mpr (h4.mp h0)))
        omega)
  rw [← H.gcls_padTo hX ℓA (tkDef_padTo hX ℓA),
    ← H.toDE2_chain TA (tkDef_padTo hX ℓA) (isRVPullback_padTo hXpb ℓA) hvA hXA, e1,
    H.toDE2_chain TB (tkDef_padTo hY ℓB) (isRVPullback_padTo hYpb ℓB) hvB hYB,
    H.gcls_padTo hY ℓB (tkDef_padTo hY ℓB)]

/-- **Lemma 4.19.** Let `A ⊆ VF × KΔ^m` and `B ⊆ VF × KΔ^{m'}` be `S`-definable and in
`S`-definable bijection. For special bijections `T_A`, `T_B` on `A`, `B` (after padding) whose images
are `RV`-pullbacks, the graded `lg`-data `U`, `V` of the images have the same class in `𝒪 ⌞ 𝒪`;
by Remark 4.12 (`Hyp4K.isp_iff`) this is `(U, V) ∈ isp`. -/
theorem Hyp4.lemma_4_19 (H : D.Hyp4 S) (h324 : D.YinLemma324) {m m' : ℕ}
    {A : Set (Fin (m + 1) → M)} {B : Set (Fin (m' + 1) → M)} (hA : D.TKDef S A)
    (hAK : ∀ x ∈ A, ∀ j : Fin (m + 1), j ≠ 0 → x j ∈ D.KΔ)
    (hBK : ∀ x ∈ B, ∀ j : Fin (m' + 1), j ≠ 0 → x j ∈ D.KΔ)
    {f : (Fin (m + 1) → M) → (Fin (m' + 1) → M)} (hf : D.TKFunV S f) (hbij : Set.BijOn f A B)
    {ℓA : ℕ} {TA : List (SComp M (m + 1 + ℓA))} (hvA : D.Valid S (padTo ℓA A) TA)
    (hpbA : D.IsRVPullback (D.chainFun TA '' padTo ℓA A))
    (hXA : D.TKDef S (D.chainFun TA '' padTo ℓA A))
    {ℓB : ℕ} {TB : List (SComp M (m' + 1 + ℓB))} (hvB : D.Valid S (padTo ℓB B) TB)
    (hpbB : D.IsRVPullback (D.chainFun TB '' padTo ℓB B))
    (hXB : D.TKDef S (D.chainFun TB '' padTo ℓB B)) :
    toDE2 (H.gcls (pullbackG H.closed hXA)) = toDE2 (H.gcls (pullbackG H.closed hXB)) := by
  have hAo : D.OneVFAt A 0 := fun x hx j hj => (D.lg_of_mem_KΔ (hAK x hx j hj)).symm
  have hBo : D.OneVFAt B 0 := fun x hx j hj => (D.lg_of_mem_KΔ (hBK x hx j hj)).symm
  have hα := tkFunV_chain_pad hvA
  have hαB := tkFunV_chain_pad hvB
  have eA : (fun x => D.chainFun TA (padPt ℓA x)) '' A = D.chainFun TA '' padTo ℓA A := by
    rw [padTo, Set.image_image]
  have eB : (fun y => D.chainFun TB (padPt ℓB y)) '' B = D.chainFun TB '' padTo ℓB B := by
    rw [padTo, Set.image_image]
  have hαb : Set.BijOn (fun x => D.chainFun TA (padPt ℓA x)) A (D.chainFun TA '' padTo ℓA A) :=
    eA ▸ (chain_pad_injOn hvA).bijOn_image
  have hαBb : Set.BijOn (fun y => D.chainFun TB (padPt ℓB y)) B (D.chainFun TB '' padTo ℓB B) :=
    eB ▸ (chain_pad_injOn hvB).bijOn_image
  obtain ⟨g, hg, hgb, -⟩ := tkFunV_invOn hA hXA H.zero_mem hα hαb
  exact H.toDE2_eq_of_bijOn h324 hXA hXB hpbA hpbB (o := Fin.castAdd ℓA 0) (by simp)
    (GeoValid.oneVFAt_image hvA.geoValid (by simp) (oneVFAt_padTo hAo ℓA)) (o' := Fin.castAdd ℓB 0)
    (by simp) (GeoValid.oneVFAt_image hvB.geoValid (by simp) (oneVFAt_padTo hBo ℓB))
    (hg.comp (hf.comp hαB)) ((hαBb.comp hbij).comp hgb)

end TKVFModel

end PseudoExp.Section2
