module

public import PseudoExpSection4.Pullback

/-!
# `X ≅ 𝕃(pullbackG X)` for an `RV`-pullback `X`

See `Pullback.lean` for the construction.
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

variable {D : TKVFModel hT hexp M} {S : Set M} {N : ℕ}

theorem nonfrozen_ne_zero {X : Set (Fin N → M)} {F : Finset (Fin N)} {x : Fin N → M}
    (hx : x ∈ patSet (D := D) X F) {i : Fin N} (hi : i ∉ F) : x i ≠ 0 := by
  intro h0
  apply hi
  rw [hx.2 i]
  intro y hy hyx
  have := congrFun hyx i
  simp only [lgv, h0, D.toSignedValuedData.lg_zero] at this ⊢
  exact D.toSignedValuedData.lg_eq_zero_iff.mp this

theorem ratio_oneAdd {x : M} (hx : x ≠ 0) : D.OneAddM (x / D.lg x) := by
  have hlg := D.abs_vv_lg_div_sub_one_lt hx
  have hlg0 := D.lg_ne_zero hx
  have hu : D.vv (D.lg x / x) = 1 := D.toSignedValuedData.vv_eq_one_of hlg
  have e : x / D.lg x - 1 = -(D.lg x / x - 1) / (D.lg x / x) := by field_simp; ring
  show |D.vv (x / D.lg x - 1)| < 1
  rw [e, D.vv_div (div_ne_zero hlg0 hx), hu, div_one, D.vv_neg, abs_neg]
  exact hlg

theorem lgv_eq_of_codeF {F : Finset (Fin N)} {x x' : Fin N → M}
    (h : codeF D F x = codeF D F x') : D.lgv x = D.lgv x' := by
  funext i
  have hac := congrFun h (Fin.castAdd N (Fin.natAdd N i))
  have hvv := congrFun h (Fin.natAdd (N + N) i)
  simp only [codeF, Fin.append_left, Fin.append_right] at hac hvv
  show D.lg (x i) = D.lg (x' i)
  rw [← D.toSignedValuedData.lg_lg (x i), ← D.toSignedValuedData.lg_lg (x' i)]
  conv_lhs => rw [lg]
  conv_rhs => rw [lg]
  rw [hac, hvv]

theorem codeF_eq_of_lgv {F : Finset (Fin N)} {x x' : Fin N → M} (h : D.lgv x = D.lgv x') :
    codeF D F x = codeF D F x' := by
  have h' : ∀ i, D.lg (x i) = D.lg (x' i) := fun i => congrFun h i
  simp only [codeF, h']

theorem tkFunV_psiF (hS : TKClosed D S) (F : Finset (Fin N)) :
    D.TKFunV S (psiF (M := M) D F) := by
  refine tkFunV_of_coords fun k => ?_
  refine Fin.addCases (fun r => ?_) (fun k => ?_) k
  · simp only [psiF, Fin.append_left]
    exact (tkFun1_var _).div (tkFun1_var _).lg
  · simp only [psiF, Fin.append_right]
    refine Fin.addCases (fun k => ?_) (fun i => ?_) k
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · simp only [codeF, Fin.append_left]
        by_cases hi : i ∈ F
        · simp only [hi, ite_true]
          exact tkFun1_const (D := D) (α := Fin N) (one_mem_of_closed hS)
        · simp only [hi, ite_false]
          exact tkFun1_const (D := D) (α := Fin N) (zero_mem_of_closed hS)
      · simp only [codeF, Fin.append_left, Fin.append_right]
        exact (tkFun1_var (D := D) (P := S) i).lg.ac
    · simp only [codeF, Fin.append_right]
      exact (tkFun1_var (D := D) (P := S) i).lg.vv

/-- `psiF` lands in the lift of the degree-`|Fᶜ|` part. -/
theorem psiF_mem (hS : TKClosed D S) {X : Set (Fin N → M)} (hX : D.TKDef S X)
    {F : Finset (Fin N)} {x : Fin N → M} (hx : x ∈ patSet (D := D) X F) :
    psiF D F x ∈ (liftOne hS Fᶜ.card (pullbackPart hS hX Fᶜ.card)).carrier := by
  refine ⟨fun r => ?_, ?_⟩
  · show D.OneAddM (psiF D F x (Fin.castAdd (N + N + N) r))
    simp only [psiF, Fin.append_left]
    exact ratio_oneAdd (D := D) (nonfrozen_ne_zero hx (enumC_mem F r))
  · show (fun j : Fin (N + N + N) => psiF D F x (Fin.natAdd Fᶜ.card j)) ∈
      (pullbackPart hS hX Fᶜ.card).carrier
    have : (fun j : Fin (N + N + N) => psiF D F x (Fin.natAdd Fᶜ.card j)) = codeF D F x := by
      funext j; simp [psiF]
    rw [this]
    exact Set.mem_iUnion₂_of_mem (i := F) (by simp) ⟨x, hx, rfl⟩

theorem psiF_injOn {X : Set (Fin N → M)} (F : Finset (Fin N)) :
    Set.InjOn (psiF D F) (patSet (D := D) X F) := by
  intro x hx x' hx' e
  have hc : codeF D F x = codeF D F x' := by
    funext j
    have := congrFun e (Fin.natAdd Fᶜ.card j)
    simpa [psiF] using this
  have hl := lgv_eq_of_codeF hc
  funext i
  by_cases hi : i ∈ F
  · have h1 := self_mem_frozen_iff hx.1 ((hx.2 i).mp hi)
    have h2 := self_mem_frozen_iff hx'.1 ((hx'.2 i).mp hi)
    rw [h1, h2, hl]
  · obtain ⟨r, rfl⟩ := exists_enumC F hi
    have hr := congrFun e (Fin.castAdd _ r)
    simp only [psiF, Fin.append_left] at hr
    have hli : D.lg (x (enumC F r)) = D.lg (x' (enumC F r)) := congrFun hl _
    have h0 := D.lg_ne_zero (nonfrozen_ne_zero hx hi)
    rw [hli] at hr h0
    have := (div_left_inj' h0).mp hr
    exact this

/-- The inverse construction: from a ratio vector `t` and a point `x₀` with frozen set `F`, the
point with the same `lg`-data and ratios `t`. -/
noncomputable def unpsi (F : Finset (Fin N)) (t : Fin Fᶜ.card → M) (x₀ : Fin N → M) :
    Fin N → M := fun i =>
  haveI := Classical.dec
  if h : i ∈ F then D.lg (x₀ i) else t (exists_enumC F h).choose * D.lg (x₀ i)

theorem unpsi_mem (hS : TKClosed D S) {X : Set (Fin N → M)} (hX : D.TKDef S X)
    (hpb : D.IsRVPullback X) {F : Finset (Fin N)} {t : Fin Fᶜ.card → M}
    (ht : ∀ r, D.OneAddM (t r)) {x₀ : Fin N → M} (hx₀ : x₀ ∈ patSet (D := D) X F) :
    unpsi (D := D) F t x₀ ∈ patSet (D := D) X F ∧
      psiF D F (unpsi (D := D) F t x₀) = Fin.append t (codeF D F x₀) := by
  classical
  set x := unpsi (D := D) F t x₀
  have hlgv : D.lgv x = D.lgv x₀ := by
    funext i
    simp only [lgv, x, unpsi]
    split_ifs with h
    · exact D.toSignedValuedData.lg_lg _
    · rw [D.lg_mul, D.toSignedValuedData.lg_eq_one_of (ht _), one_mul,
        D.toSignedValuedData.lg_lg]
  have hxX : x ∈ X := by
    refine hpb.hullPolydisc_subset hx₀.1 ⟨hlgv, fun i hi => ?_⟩
    have hiF : i ∈ F := (hx₀.2 i).mpr hi
    simp only [x, unpsi, dif_pos hiF]
    rfl
  refine ⟨⟨hxX, fun i => by rw [hlgv]; exact hx₀.2 i⟩, ?_⟩
  funext k
  refine Fin.addCases (fun r => ?_) (fun j => ?_) k
  · simp only [psiF, Fin.append_left]
    have hne : enumC F r ∉ F := enumC_mem F r
    have hch : (exists_enumC F hne).choose = r :=
      enumC_injective F (exists_enumC F hne).choose_spec
    have h0 := D.lg_ne_zero (nonfrozen_ne_zero hx₀ hne)
    have hlg : D.lg (x (enumC F r)) = D.lg (x₀ (enumC F r)) := congrFun hlgv _
    rw [hlg]
    simp only [x, unpsi, dif_neg hne, hch]
    field_simp
  · simp only [psiF, Fin.append_right]
    exact congrFun (codeF_eq_of_lgv hlgv) j

/-- **An `RV`-pullback is `𝕃` of its graded `lg`-data.** -/
theorem pullback_iso (hS : TKClosed D S) {X : Set (Fin N → M)} (hX : D.TKDef S X)
    (hpb : D.IsRVPullback X) :
    (⟨N, X, hX⟩ : D.VFObj S).Iso (liftG hS (pullbackG hS hX)) := by
  classical
  have hS0 := zero_mem_of_closed hS
  -- the tag embedding of degree `k`
  let A := maxArity fun k : Fin (N + 1) => (liftOne hS k ((pullbackG hS hX).part k)).m
  have hA : ∀ F : Finset (Fin N), Fᶜ.card + (N + N + N) ≤ A := fun F => by
    have := Finset.card_le_univ Fᶜ; simp only [Fintype.card_fin] at this
    exact le_maxArity (fun k : Fin (N + 1) => (liftOne hS k ((pullbackG hS hX).part k)).m)
      ⟨Fᶜ.card, by omega⟩
  let kF : Finset (Fin N) → Fin (N + 1) := fun F => ⟨Fᶜ.card, by
    have := Finset.card_le_univ Fᶜ; simp at this; omega⟩
  refine VFObj.iso_of_pieces' hS0 (fun F => patSet (D := D) X F)
    (fun F => (tagEmb (A := A) (Fᶜ.card + (N + N + N)) Fᶜ.card ∘ psiF D F) '' patSet (D := D) X F)
    (fun F => tkDef_patSet hX F) ?_ ?_ ?_ ?_ ?_
  · -- every point has its frozen set
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hx
      refine ⟨Finset.univ.filter (· ∈ D.frozen X (D.lgv x)), hx, fun i => ?_⟩
      simp
    · rintro ⟨F, hx⟩; exact hx.1
  · -- the lift is covered by the images
    ext z
    simp only [Set.mem_iUnion]
    constructor
    · intro hz
      obtain ⟨_, ⟨k, rfl⟩, hz⟩ := hz
      obtain ⟨w, hw, rfl⟩ := hz
      have hw1 : ∀ r : Fin k, D.OneAddM (w (Fin.castAdd _ r)) := hw.1
      have hw2 : (fun j => w (Fin.natAdd k j)) ∈ (pullbackPart hS hX k).carrier := hw.2
      obtain ⟨F, hFk, x₀, hx₀, hcode⟩ := Set.mem_iUnion₂.mp hw2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hFk
      obtain ⟨k, hk⟩ := k
      simp only at hFk
      subst hFk
      obtain ⟨hxF, hpsi⟩ := unpsi_mem hS hX hpb (t := fun r => w (Fin.castAdd _ r)) (fun r => hw1 r)
        hx₀
      refine ⟨F, _, hxF, ?_⟩
      show tagEmb (A := A) (Fᶜ.card + (N + N + N)) Fᶜ.card (psiF D F _) =
        tagEmb (A := A) (Fᶜ.card + (N + N + N)) Fᶜ.card w
      rw [hpsi, hcode]
      congr 1
      funext q
      refine Fin.addCases (fun r => ?_) (fun j => ?_) q
      · exact Fin.append_left _ _ r
      · exact Fin.append_right _ _ j
    · rintro ⟨F, z, hz, rfl⟩
      refine Set.mem_iUnion.mpr ⟨kF F, ?_⟩
      exact ⟨psiF D F z, psiF_mem hS hX hz, rfl⟩
  · -- the pieces of `X` are disjoint
    intro F F' hF
    refine Set.disjoint_left.mpr fun x hx hx' => hF ?_
    ext i
    rw [hx.2 i, hx'.2 i]
  · -- the images are disjoint
    intro F F' hF
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', e⟩
    have ht : tagEmb (A := A) (F'ᶜ.card + (N + N + N)) F'ᶜ.card (psiF D F' x') (Fin.last A) =
        tagEmb (A := A) (Fᶜ.card + (N + N + N)) Fᶜ.card (psiF D F x) (Fin.last A) :=
      congrFun e (Fin.last A)
    rw [tagEmb_last (hA F'), tagEmb_last (hA F)] at ht
    have hcard : F'ᶜ.card = Fᶜ.card := Nat.cast_injective ht
    apply hF
    ext i
    have hiN : (i : ℕ) < N := i.2
    have hAm : (liftG hS (pullbackG hS hX)).m = A + 1 := rfl
    -- compare the indicator coordinates
    have hi : psiF D F' x' ⟨F'ᶜ.card + i, by omega⟩ = psiF D F x ⟨F'ᶜ.card + i, by omega⟩ := by
      have h0 : tagEmb (A := A) (F'ᶜ.card + (N + N + N)) F'ᶜ.card (psiF D F' x')
          ⟨F'ᶜ.card + i, by have := hA F'; omega⟩ =
          tagEmb (A := A) (Fᶜ.card + (N + N + N)) Fᶜ.card (psiF D F x)
          ⟨F'ᶜ.card + i, by have := hA F'; omega⟩ := congrFun e _
      simp only [tagEmb, Fin.val_mk, show F'ᶜ.card + i.val < F'ᶜ.card + (N + N + N) by omega,
        show F'ᶜ.card + i.val < Fᶜ.card + (N + N + N) by omega, dite_true] at h0
      exact h0
    have e1 : psiF D F' x' ⟨F'ᶜ.card + i, by omega⟩ = if i ∈ F' then 1 else 0 := by
      have : (⟨F'ᶜ.card + i, by omega⟩ : Fin (F'ᶜ.card + (N + N + N))) =
          Fin.natAdd F'ᶜ.card (Fin.castAdd N (Fin.castAdd N i)) := Fin.ext rfl
      rw [this]; simp [psiF, codeF]
    have e2 : psiF D F x ⟨F'ᶜ.card + i, by omega⟩ = if i ∈ F then 1 else 0 := by
      have : (⟨F'ᶜ.card + i, by omega⟩ : Fin (Fᶜ.card + (N + N + N))) =
          Fin.natAdd Fᶜ.card (Fin.castAdd N (Fin.castAdd N i)) := Fin.ext (by simp [hcard])
      rw [this]; simp [psiF, codeF]
    rw [e1, e2] at hi
    by_cases h1 : i ∈ F <;> by_cases h2 : i ∈ F' <;> simp_all
  · -- the maps
    intro F
    refine ⟨tagEmb (A := A) (Fᶜ.card + (N + N + N)) Fᶜ.card ∘ psiF D F,
      (tkFunV_psiF hS F).comp (tkFunV_tagEmb hS _), ?_⟩
    exact ((tagEmb_injective (hA F) _).comp_injOn (psiF_injOn F)).bijOn_image

end TKVFModel

end PseudoExp.Section2
