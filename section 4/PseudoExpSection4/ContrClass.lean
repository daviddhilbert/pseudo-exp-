module

public import PseudoExpSection4.Contraction

/-!
# Classes of graded sets with one `VF`-coordinate

* `isRVPullback_gpart`, `tkDef_gpart`: the degree parts of an `RV`-pullback whose flags lie in
  `KΔ` are definable `RV`-pullbacks.
* `Hyp4X.τG_eq_of_bijOn`: **Lemma 4.19 with graded `KΔ`-coordinates.** A definable bijection
  between `RV`-pullbacks with one `VF`-coordinate that preserves the degree preserves `τG`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 PseudoExp.Section4
  Polynomial

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M} {S : Set M}

theorem deg_congr {N : ℕ} {Fl : Finset (Fin N)} {x y : Fin N → M} (h : ∀ l ∈ Fl, x l = y l) :
    deg Fl x = deg Fl y := by
  unfold deg
  congr 1
  exact Finset.filter_congr fun l hl => by rw [h l hl]

/-- Points in the same `rv`-fiber have the same degree when the flags lie in `KΔ`. -/
theorem deg_eq_of_lgv {N : ℕ} {Fl : Finset (Fin N)} {x y : Fin N → M}
    (hx : ∀ l ∈ Fl, x l ∈ D.KΔ) (hy : ∀ l ∈ Fl, y l ∈ D.KΔ) (h : D.lgv x = D.lgv y) :
    deg Fl x = deg Fl y := by
  refine deg_congr fun l hl => ?_
  have := congrFun h l
  simp only [lgv] at this
  rwa [D.lg_of_mem_KΔ (hx l hl), D.lg_of_mem_KΔ (hy l hl)] at this

/-- **The degree parts of an `RV`-pullback are `RV`-pullbacks** when the flags lie in `KΔ`. -/
theorem isRVPullback_gpart {N : ℕ} {Fl : Finset (Fin N)} {X : Set (Fin N → M)}
    (hX : D.IsRVPullback X) (hK : ∀ y ∈ X, ∀ l ∈ Fl, y l ∈ D.KΔ) (d : ℕ) :
    D.IsRVPullback (gpart Fl X d) := by
  rintro x ⟨hx, hxd⟩
  obtain ⟨F, hF⟩ := hX x hx
  refine ⟨F, ?_⟩
  rw [← hF]
  ext y
  constructor
  · rintro ⟨⟨hy, -⟩, hl⟩; exact ⟨hy, hl⟩
  · rintro ⟨hy, hl⟩
    exact ⟨⟨hy, (deg_eq_of_lgv (hK y hy) (hK x hx) hl).trans hxd⟩, hl⟩

theorem tkFun1_one' {P : Set M} {α : Type*} [Finite α] : D.TKFun1 P fun _ : α → M => (1 : M) := by
  refine (tkFun1_term (oneT hT.terms)).congr fun u => ?_
  let _ := D.toLTKStructure
  exact realize_oneT D.interprets_terms _

/-- The degree condition is definable. -/
theorem tkDef_deg_eq {N : ℕ} (Fl : Finset (Fin N)) (d : ℕ) :
    D.TKDef S {x : Fin N → M | deg Fl x = d} := by
  classical
  have e : {x : Fin N → M | deg Fl x = d} =
      ⋃ Tt ∈ (Fl.powerset.filter fun Tt => Tt.card = d),
        {x | ∀ l ∈ Fl, (x l = 1 ↔ l ∈ Tt)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
      exists_prop]
    constructor
    · intro hx
      refine ⟨Fl.filter fun l => x l = 1, ⟨Finset.filter_subset _ _, hx⟩, fun l hl => ?_⟩
      simp [hl]
    · rintro ⟨Tt, ⟨hsub, hcard⟩, hT⟩
      rw [← hcard]
      unfold deg
      congr 1
      ext l
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hl, h1⟩; exact (hT l hl).mp h1
      · intro hl; exact ⟨hsub hl, (hT l (hsub hl)).mpr hl⟩
  rw [e]
  let _ := D.toLTKStructure
  refine Set.definable_biUnion_finset (fun Tt => ?_) _
  have e2 : {x : Fin N → M | ∀ l ∈ Fl, (x l = 1 ↔ l ∈ Tt)} =
      ⋂ l ∈ Fl, {x | x l = 1 ↔ l ∈ Tt} := by
    ext x; simp
  rw [e2]
  refine Set.definable_biInter_finset (fun l => ?_) _
  by_cases hl : l ∈ Tt
  · simp only [hl, iff_true]
    exact tkDef_eq (tkFun1_var l) (tkFun1_one' (D := D))
  · simp only [hl, iff_false]
    exact (tkDef_eq (tkFun1_var l) (tkFun1_one' (D := D))).compl

theorem tkDef_gpart {N : ℕ} {Fl : Finset (Fin N)} {X : Set (Fin N → M)} (hX : D.TKDef S X)
    (d : ℕ) : D.TKDef S (gpart Fl X d) :=
  hX.inter (tkDef_deg_eq Fl d)

theorem gpart_subset {N : ℕ} (Fl : Finset (Fin N)) (A : Set (Fin N → M)) (d : ℕ) :
    gpart Fl A d ⊆ A := fun _ h => h.1

theorem gpart_eq_empty {N : ℕ} {Fl : Finset (Fin N)} {A : Set (Fin N → M)} {d : ℕ}
    (hd : N < d) : gpart Fl A d = ∅ := by
  ext x
  simp only [gpart, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ h
  have := deg_le Fl x
  omega

theorem gclsR_empty (H : D.Hyp4K S) {N : ℕ} : gclsR H.vdd (∅ : Set (Fin N → M)) = 0 := by
  unfold gclsR
  refine Finset.sum_eq_zero fun k _ => ?_
  have : codesOf D (∅ : Set (Fin N → M)) ∅ k = ∅ := by
    ext u; simp [codesOf]
  rw [this, show D.toK (∅ : Set (Fin (N + N + N) → M)) = ∅ from rfl, H.cls_empty, map_zero,
    zero_mul]

/-- `τG` as a sum over any range of degrees containing the possible ones. -/
theorem τG_eq_sum (H : D.Hyp4K S) {N B : ℕ} (hB : N ≤ B) (Fl : Finset (Fin N))
    (A : Set (Fin N → M)) :
    τG H.vdd Fl A = ∑ d ∈ Finset.range (B + 1), toDE2 X ^ d * toDE2 (gclsR H.vdd (gpart Fl A d)) := by
  unfold τG
  rw [map_sum]
  simp only [map_mul, map_pow]
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun d hd hd' => ?_
  · have : N < d := by simp at hd hd'; omega
    rw [gpart_eq_empty this, gclsR_empty H, map_zero, mul_zero]

/-- **Lemma 4.19 with graded `KΔ`-coordinates.** A definable bijection between definable
`RV`-pullbacks with one `VF`-coordinate (the first), preserving the degree, preserves `τG`. -/
theorem Hyp4X.τG_eq_of_bijOn (H : D.Hyp4X S) {K K' : ℕ} {X : Set (Fin K → M)}
    {Y : Set (Fin K' → M)} (hX : D.TKDef S X) (hY : D.TKDef S Y) (hXpb : D.IsRVPullback X)
    (hYpb : D.IsRVPullback Y) {o : Fin K} (ho : o.val = 0) (hXo : D.OneVFAt X o) {o' : Fin K'}
    (ho' : o'.val = 0) (hYo : D.OneVFAt Y o') {Fl : Finset (Fin K)} {Fl' : Finset (Fin K')}
    (hFl : ∀ l ∈ Fl, l ≠ o) (hFl' : ∀ l ∈ Fl', l ≠ o')
    {f : (Fin K → M) → (Fin K' → M)} (hf : D.TKFunV S f) (hbij : Set.BijOn f X Y)
    (hdeg : ∀ x ∈ X, deg Fl' (f x) = deg Fl x) :
    τG H.vdd Fl X = τG H.vdd Fl' Y := by
  rw [τG_eq_sum H.toHyp4K (le_max_left K K') Fl X,
    τG_eq_sum H.toHyp4K (le_max_right K K') Fl' Y]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  have hXK : ∀ y ∈ X, ∀ l ∈ Fl, y l ∈ D.KΔ := fun y hy l hl => by
    rw [hXo y hy l (hFl l hl)]; exact D.lg_mem_KΔ _
  have hYK : ∀ y ∈ Y, ∀ l ∈ Fl', y l ∈ D.KΔ := fun y hy l hl => by
    rw [hYo y hy l (hFl' l hl)]; exact D.lg_mem_KΔ _
  have hXd := tkDef_gpart (Fl := Fl) hX d
  have hYd := tkDef_gpart (Fl := Fl') hY d
  have hbd : Set.BijOn f (gpart Fl X d) (gpart Fl' Y d) := by
    refine ⟨fun x hx => ⟨hbij.mapsTo hx.1, (hdeg x hx.1).trans hx.2⟩,
      hbij.injOn.mono (gpart_subset _ _ _), fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy.1
    exact ⟨x, ⟨hx, (hdeg x hx).symm.trans hy.2⟩, rfl⟩
  have := H.toHyp4.toDE2_eq_of_bijOn H.y324 hXd hYd (isRVPullback_gpart hXpb hXK d)
    (isRVPullback_gpart hYpb hYK d) ho (fun x hx => hXo x hx.1) ho'
    (fun y hy => hYo y hy.1) hf hbd
  rwa [H.gcls_pullbackG_eq, H.gcls_pullbackG_eq] at this

/-! ### Codes along a parametrization -/

/-- **Codes along two compatible parametrizations have the same class.** If `α`, `β` are definable
on `P` and `α x`, `α x'` lie in the same `rv`-fiber exactly when `β x`, `β x'` do, then the codes
`codeF F (α x)` and `codeF F' (β x)`, `x ∈ P`, form sets with the same class. -/
theorem Hyp4K.cls_codes_eq (H : D.Hyp4K S) {a N N' : ℕ} {P : Set (Fin a → M)}
    (hP : D.TKDef S P) {α : (Fin a → M) → (Fin N → M)} {β : (Fin a → M) → (Fin N' → M)}
    (hα : D.TKFunV S α) (hβ : D.TKFunV S β) (F : Finset (Fin N)) (F' : Finset (Fin N'))
    (hlv : ∀ x ∈ P, ∀ x' ∈ P, D.lgv (α x) = D.lgv (α x') ↔ D.lgv (β x) = D.lgv (β x')) :
    H.vdd.cls (D.toK ((fun x => codeF D F (α x)) '' P)) =
      H.vdd.cls (D.toK ((fun x => codeF D F' (β x)) '' P)) := by
  have hS := H.closed
  let G : Set (Fin (N + N + N + (N' + N' + N')) → M) :=
    (fun x => Fin.append (codeF D F (α x)) (codeF D F' (β x))) '' P
  have hGdef : D.TKDef S G := by
    let _ := D.toLTKStructure
    refine FirstOrder.Language.Calc.DefFun.image ?_ hP
    refine tkFunV_of_coords fun j => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]
      exact (hα.comp (tkFunV_codeF hS F)).coord j
    · simp only [Fin.append_right]
      exact (hβ.comp (tkFunV_codeF hS F')).coord j
  have hGK : ∀ z ∈ G, ∀ j, z j ∈ D.K := by
    rintro _ ⟨x, -, rfl⟩ j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]; exact codeF_mem_K _ _ _
    · simp only [Fin.append_right]; exact codeF_mem_K _ _ _
  have hA : D.TKDef S ((fun x => codeF D F (α x)) '' P) := by
    let _ := D.toLTKStructure
    exact FirstOrder.Language.Calc.DefFun.image (hα.comp (tkFunV_codeF hS F)) hP
  have hB : D.TKDef S ((fun x => codeF D F' (β x)) '' P) := by
    let _ := D.toLTKStructure
    exact FirstOrder.Language.Calc.DefFun.image (hβ.comp (tkFunV_codeF hS F')) hP
  have hAK : ∀ u ∈ (fun x => codeF D F (α x)) '' P, ∀ j, u j ∈ D.K := by
    rintro _ ⟨x, -, rfl⟩ j; exact codeF_mem_K _ _ _
  have hBK : ∀ u ∈ (fun x => codeF D F' (β x)) '' P, ∀ j, u j ∈ D.K := by
    rintro _ ⟨x, -, rfl⟩ j; exact codeF_mem_K _ _ _
  have h1 : Set.BijOn (fun z : Fin (N + N + N + (N' + N' + N')) → M =>
      z ∘ Fin.castAdd (N' + N' + N')) G ((fun x => codeF D F (α x)) '' P) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, by funext j; exact (Fin.append_left _ _ j).symm⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ e
      have e' : codeF D F (α x) = codeF D F (α x') := by
        funext j; have := congrFun e j; simpa using this
      have hl := (hlv x hx x' hx').mp (codeF_inj e').2
      show Fin.append _ _ = Fin.append _ _
      rw [e', codeF_congr _ hl]
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, by funext j; exact Fin.append_left _ _ j⟩
  have h2 : Set.BijOn (fun z : Fin (N + N + N + (N' + N' + N')) → M =>
      z ∘ Fin.natAdd (N + N + N)) G ((fun x => codeF D F' (β x)) '' P) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, by funext j; exact (Fin.append_right _ _ j).symm⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ e
      have e' : codeF D F' (β x) = codeF D F' (β x') := by
        funext j; have := congrFun e j; simpa using this
      have hl := (hlv x hx x' hx').mpr (codeF_inj e').2
      show Fin.append _ _ = Fin.append _ _
      rw [e', codeF_congr _ hl]
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, by funext j; exact Fin.append_right _ _ j⟩
  rw [← H.cls_eq_of_bijOn hGdef hA hGK hAK _ (tkFunV_comp_map _) h1,
    ← H.cls_eq_of_bijOn hGdef hB hGK hBK _ (tkFunV_comp_map _) h2]

/-! ### Frozen coordinates with one `VF`-coordinate -/

theorem mem_frozen_of_oneVF {K : ℕ} {X : Set (Fin K → M)} {o : Fin K} (hXo : D.OneVFAt X o)
    {j : Fin K} (hj : j ≠ o) (w : Fin K → M) : j ∈ D.frozen X w := by
  intro y hy hl
  rw [hXo y hy j hj]
  exact congrFun hl j

open Classical in
theorem frozenFS_oneVF {K : ℕ} {X : Set (Fin K → M)} {o : Fin K} (hXo : D.OneVFAt X o)
    (y : Fin K → M) :
    frozenFS D X y = if o ∈ D.frozen X (D.lgv y) then Finset.univ else Finset.univ.erase o := by
  ext j
  rw [mem_frozenFS]
  by_cases hj : j = o
  · subst hj; split_ifs with h <;> simp [h]
  · have := mem_frozen_of_oneVF hXo hj (D.lgv y)
    split_ifs <;> simp [hj, this]

/-- The frozen coordinates of a degree part are those of the set, when the flags lie in `KΔ`. -/
theorem frozen_gpart {N : ℕ} {Fl : Finset (Fin N)} {X : Set (Fin N → M)}
    (hK : ∀ y ∈ X, ∀ l ∈ Fl, y l ∈ D.KΔ) {d : ℕ} {y : Fin N → M} (hy : y ∈ gpart Fl X d) :
    D.frozen (gpart Fl X d) (D.lgv y) = D.frozen X (D.lgv y) := by
  ext j
  constructor
  · intro h y' hy' hl
    exact h y' ⟨hy', (deg_eq_of_lgv (hK y' hy') (hK y hy.1) hl).trans hy.2⟩ hl
  · intro h y' hy' hl
    exact h y' hy'.1 hl

theorem frozenFS_gpart {N : ℕ} {Fl : Finset (Fin N)} {X : Set (Fin N → M)}
    (hK : ∀ y ∈ X, ∀ l ∈ Fl, y l ∈ D.KΔ) {d : ℕ} {y : Fin N → M} (hy : y ∈ gpart Fl X d) :
    frozenFS D (gpart Fl X d) y = frozenFS D X y := by
  ext j; rw [mem_frozenFS, mem_frozenFS, frozen_gpart hK hy]

/-- In a set in `KΔ` every coordinate is frozen. -/
theorem mem_frozen_of_KΔ {N : ℕ} {Z : Set (Fin N → M)} (hZ : ∀ z ∈ Z, ∀ j, z j ∈ D.KΔ)
    (j : Fin N) {z : Fin N → M} (hz : z ∈ Z) : j ∈ D.frozen Z (D.lgv z) := by
  intro y hy hl
  have := congrFun hl j
  simp only [lgv] at this
  rw [D.lg_of_mem_KΔ (hZ y hy j)] at this
  exact this

theorem frozenFS_of_KΔ {N : ℕ} {Z : Set (Fin N → M)} (hZ : ∀ z ∈ Z, ∀ j, z j ∈ D.KΔ)
    {z : Fin N → M} (hz : z ∈ Z) : frozenFS D Z z = Finset.univ := by
  ext j; simp only [Finset.mem_univ, iff_true]; rw [mem_frozenFS]; exact mem_frozen_of_KΔ hZ j hz

/-- For a set in `KΔ`, the codes are all in degree `0`. -/
theorem codesOf_KΔ {N : ℕ} {Z : Set (Fin N → M)} (hZ : ∀ z ∈ Z, ∀ j, z j ∈ D.KΔ) (k : ℕ) :
    codesOf D Z Z k = if k = 0 then codeF D Finset.univ '' Z else ∅ := by
  ext u
  constructor
  · rintro ⟨z, hz, -, hk, rfl⟩
    rw [frozenFS_of_KΔ hZ hz] at hk ⊢
    simp only [Finset.compl_univ, Finset.card_empty] at hk
    subst hk
    simp only [if_true]
    exact ⟨z, hz, rfl⟩
  · intro hu
    split_ifs at hu with hk
    · obtain ⟨z, hz, rfl⟩ := hu
      exact ⟨z, hz, hz, by rw [frozenFS_of_KΔ hZ hz]; simp [hk], by rw [frozenFS_of_KΔ hZ hz]⟩
    · exact absurd hu (Set.notMem_empty u)

theorem gclsR_KΔ (H : D.Hyp4K S) {N : ℕ} {Z : Set (Fin N → M)}
    (hZ : ∀ z ∈ Z, ∀ j, z j ∈ D.KΔ) :
    gclsR H.vdd Z = C (H.vdd.cls (D.toK (codeF D Finset.univ '' Z))) := by
  unfold gclsR
  rw [Finset.sum_eq_single 0]
  · rw [codesOf_KΔ hZ, if_pos rfl, pow_zero, mul_one]
  · intro k _ hk
    rw [codesOf_KΔ hZ, if_neg hk, show D.toK (∅ : Set (Fin (N + N + N) → M)) = ∅ from rfl,
      H.cls_empty, map_zero, zero_mul]
  · intro h; simp at h

/-! ### The class of a contracted set -/

section Contracted

variable {K : ℕ} {X : Set (Fin K → M)} {o : Fin K} {Fl : Finset (Fin K)}

/-- The points of degree `d` at which the `VF`-coordinate is frozen, resp. not frozen. -/
def pt0 (D : TKVFModel hT hexp M) (X : Set (Fin K → M)) (o : Fin K) (Fl : Finset (Fin K))
    (d : ℕ) : Set (Fin K → M) :=
  {y | y ∈ X ∧ deg Fl y = d ∧ o ∈ D.frozen X (D.lgv y)}

def pt1 (D : TKVFModel hT hexp M) (X : Set (Fin K → M)) (o : Fin K) (Fl : Finset (Fin K))
    (d : ℕ) : Set (Fin K → M) :=
  {y | y ∈ X ∧ deg Fl y = d ∧ o ∉ D.frozen X (D.lgv y)}

theorem tkDef_pt0 (hX : D.TKDef S X) (d : ℕ) : D.TKDef S (D.pt0 X o Fl d) :=
  (hX.inter (tkDef_deg_eq Fl d)).inter (tkDef_mem_frozen' hX o) |>.congr (by
    ext y; simp only [pt0, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc])

theorem tkDef_pt1 (hX : D.TKDef S X) (d : ℕ) : D.TKDef S (D.pt1 X o Fl d) :=
  (hX.inter (tkDef_deg_eq Fl d)).inter (tkDef_mem_frozen' hX o).compl |>.congr (by
    ext y; simp only [pt1, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, and_assoc])

theorem codesOf_gpart_zero (hXo : D.OneVFAt X o) (hFl : ∀ l ∈ Fl, l ≠ o) (d : ℕ) :
    codesOf D (gpart Fl X d) (gpart Fl X d) 0 = codeF D Finset.univ '' D.pt0 X o Fl d := by
  have hK : ∀ y ∈ X, ∀ l ∈ Fl, y l ∈ D.KΔ := fun y hy l hl => by
    rw [hXo y hy l (hFl l hl)]; exact D.lg_mem_KΔ _
  ext u
  constructor
  · rintro ⟨y, hy, -, hk, rfl⟩
    rw [frozenFS_gpart hK hy, frozenFS_oneVF hXo] at hk ⊢
    split_ifs at hk ⊢ with ho
    · exact ⟨y, ⟨hy.1, hy.2, ho⟩, rfl⟩
    · simp at hk
  · rintro ⟨y, ⟨hy, hd, ho⟩, rfl⟩
    refine ⟨y, ⟨hy, hd⟩, ⟨hy, hd⟩, ?_, ?_⟩ <;>
      rw [frozenFS_gpart hK ⟨hy, hd⟩, frozenFS_oneVF hXo, if_pos ho]
    simp

theorem codesOf_gpart_one (hXo : D.OneVFAt X o) (hFl : ∀ l ∈ Fl, l ≠ o) (d : ℕ) :
    codesOf D (gpart Fl X d) (gpart Fl X d) 1 =
      codeF D (Finset.univ.erase o) '' D.pt1 X o Fl d := by
  have hK : ∀ y ∈ X, ∀ l ∈ Fl, y l ∈ D.KΔ := fun y hy l hl => by
    rw [hXo y hy l (hFl l hl)]; exact D.lg_mem_KΔ _
  ext u
  constructor
  · rintro ⟨y, hy, -, hk, rfl⟩
    rw [frozenFS_gpart hK hy, frozenFS_oneVF hXo] at hk ⊢
    split_ifs at hk ⊢ with ho
    · simp at hk
    · exact ⟨y, ⟨hy.1, hy.2, ho⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hd, ho⟩, rfl⟩
    refine ⟨y, ⟨hy, hd⟩, ⟨hy, hd⟩, ?_, ?_⟩ <;>
      rw [frozenFS_gpart hK ⟨hy, hd⟩, frozenFS_oneVF hXo, if_neg ho]
    rw [Finset.compl_erase, Finset.compl_univ]
    simp

theorem codesOf_gpart_ge_two (hXo : D.OneVFAt X o) {d k : ℕ} (hk : 2 ≤ k) :
    codesOf D (gpart Fl X d) (gpart Fl X d) k = ∅ := by
  ext u
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨y, hy, -, hk', -⟩
  have := card_compl_frozenFS_le_one (X := gpart Fl X d) (o := o)
    (fun x hx => hXo x hx.1) y
  omega

/-- The graded class of a degree part, with one `VF`-coordinate. -/
theorem gclsR_gpart_oneVF (H : D.Hyp4K S) (hXo : D.OneVFAt X o) (hFl : ∀ l ∈ Fl, l ≠ o)
    (d : ℕ) :
    gclsR H.vdd (gpart Fl X d) =
      C (H.vdd.cls (D.toK (codeF D Finset.univ '' D.pt0 X o Fl d))) +
        C (H.vdd.cls (D.toK (codeF D (Finset.univ.erase o) '' D.pt1 X o Fl d))) * Polynomial.X := by
  obtain ⟨K₀, rfl⟩ : ∃ K₀, K = K₀ + 1 := ⟨K - 1, by have := o.isLt; omega⟩
  unfold gclsR
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : ∀ k ∈ Finset.range K₀, C (H.vdd.cls (D.toK (codesOf D (gpart Fl X d)
      (gpart Fl X d) (k + 1 + 1)))) * Polynomial.X ^ (k + 1 + 1) = 0 := fun k _ => by
    rw [codesOf_gpart_ge_two hXo (by omega : 2 ≤ k + 1 + 1),
      show D.toK (∅ : Set (Fin (K₀ + 1 + (K₀ + 1) + (K₀ + 1)) → M)) = ∅ from rfl, H.cls_empty,
      map_zero, zero_mul]
  rw [Finset.sum_eq_zero h0, zero_add, codesOf_gpart_zero hXo hFl, codesOf_gpart_one hXo hFl]
  simp only [zero_add, pow_zero, mul_one, pow_one]
  ring

end Contracted

section Contracted2

variable {K : ℕ} {X : Set (Fin K → M)} {o : Fin K} {Fl : Finset (Fin K)}

theorem cmap0_mem_KΔ (y : Fin K → M) (j : Fin (K + 1)) : D.cmap0 X o y j ∈ D.KΔ := by
  induction j using Fin.lastCases with
  | last => rw [cmap0_last]; exact flag0_mem_KΔ _ _ _
  | cast j => rw [cmap0_castSucc]; exact D.lg_mem_KΔ _

open Classical in
theorem deg_cmap0 (hFlK : ∀ l ∈ Fl, y l ∈ D.KΔ) :
    deg (insert (Fin.last K) (Fl.map Fin.castSuccEmb)) (D.cmap0 X o y) =
      deg Fl y + if o ∈ D.frozen X (D.lgv y) then 0 else 1 := by
  unfold deg
  have hnot : Fin.last K ∉ Fl.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    intro l _ h; exact Fin.castSucc_ne_last l h
  rw [Finset.filter_insert]
  have hmap : (Fl.map Fin.castSuccEmb).filter (fun l => D.cmap0 X o y l = 1) =
      (Fl.filter fun l => y l = 1).map Fin.castSuccEmb := by
    rw [Finset.filter_map]
    congr 1
    refine Finset.filter_congr fun l hl => ?_
    simp only [Function.comp_apply, Fin.castSuccEmb_apply, cmap0_castSucc,
      D.lg_of_mem_KΔ (hFlK l hl)]
  rw [cmap0_last]
  unfold flag0
  by_cases h1 : o ∈ D.frozen X (D.lgv y)
  · simp only [h1, if_true, zero_ne_one, if_false, add_zero]
    rw [hmap, Finset.card_map]
  · simp only [h1, if_false, if_true]
    rw [Finset.card_insert_of_notMem (by
      rw [hmap]; simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      intro l _ h; exact Fin.castSucc_ne_last l h), hmap, Finset.card_map]

theorem cmap0_of_frozen {y : Fin K → M} (h : o ∈ D.frozen X (D.lgv y)) :
    D.cmap0 X o y = Fin.snoc (D.lgv y) 0 := by
  simp [cmap0, flag0, h]

theorem cmap0_of_not_frozen {y : Fin K → M} (h : o ∉ D.frozen X (D.lgv y)) :
    D.cmap0 X o y = Fin.snoc (D.lgv y) 1 := by
  simp [cmap0, flag0, h]

theorem lgv_snoc_lgv (y : Fin K → M) (c : M) (hc : D.lg c = c) :
    D.lgv (Fin.snoc (D.lgv y) c : Fin (K + 1) → M) = Fin.snoc (D.lgv y) c := by
  funext j
  induction j using Fin.lastCases with
  | last => simp [lgv, hc]
  | cast j => simp [lgv, D.lg_lg]

theorem tkFunV_snoc_lgv (hS : TKClosed D S) (c : M) (hc : c ∈ S) :
    D.TKFunV S fun y : Fin K → M => (Fin.snoc (D.lgv y) c : Fin (K + 1) → M) := by
  refine tkFunV_of_coords fun j => ?_
  induction j using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact tkFun1_const hc
  | cast j => simp only [Fin.snoc_castSucc]; exact (tkFun1_var j).lg

/-- **Contraction does not change `τG`.** For a definable set with one `VF`-coordinate `o`, the
`lg`-contraction (all coordinates replaced by their `lg`, the flag of `o` appended) has the same
class in `𝒪 ⌞ 𝒪`. -/
theorem Hyp4K.τG_cmap0 (H : D.Hyp4K S) (hX : D.TKDef S X) (hXo : D.OneVFAt X o)
    (hFl : ∀ l ∈ Fl, l ≠ o) :
    τG H.vdd (insert (Fin.last K) (Fl.map Fin.castSuccEmb)) (D.cmap0 X o '' X) =
      τG H.vdd Fl X := by
  classical
  have hS := H.closed
  set Flc := insert (Fin.last K) (Fl.map Fin.castSuccEmb)
  set Cc := D.cmap0 X o '' X
  have hK : ∀ y ∈ X, ∀ l ∈ Fl, y l ∈ D.KΔ := fun y hy l hl => by
    rw [hXo y hy l (hFl l hl)]; exact D.lg_mem_KΔ _
  have hCK : ∀ z ∈ Cc, ∀ j, z j ∈ D.KΔ := by
    rintro _ ⟨y, -, rfl⟩ j; exact cmap0_mem_KΔ y j
  -- the classes of the codes
  let c0 : ℕ → DimEuler := fun d => H.vdd.cls (D.toK (codeF D Finset.univ '' D.pt0 X o Fl d))
  let c1 : ℕ → DimEuler := fun d =>
    H.vdd.cls (D.toK (codeF D (Finset.univ.erase o) '' D.pt1 X o Fl d))
  have hc1 : c1 (K + 1) = 0 := by
    have : D.pt1 X o Fl (K + 1) = ∅ := by
      ext y; simp only [pt1, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ h; have := deg_le Fl y; omega
    simp only [c1, this, Set.image_empty, show D.toK (∅ : Set (Fin (K + K + K) → M)) = ∅ from rfl,
      H.cls_empty]
  -- the codes of the contracted parts
  have himg0 : ∀ d, codeF D Finset.univ '' (D.cmap0 X o '' D.pt0 X o Fl d) =
      (fun y => codeF D Finset.univ (Fin.snoc (D.lgv y) 0 : Fin (K + 1) → M)) '' D.pt0 X o Fl d := by
    intro d; rw [Set.image_image]
    exact Set.image_congr fun y hy => by rw [cmap0_of_frozen hy.2.2]
  have himg1 : ∀ d, codeF D Finset.univ '' (D.cmap0 X o '' D.pt1 X o Fl d) =
      (fun y => codeF D Finset.univ (Fin.snoc (D.lgv y) 1 : Fin (K + 1) → M)) '' D.pt1 X o Fl d := by
    intro d; rw [Set.image_image]
    exact Set.image_congr fun y hy => by rw [cmap0_of_not_frozen hy.2.2]
  have hlv : ∀ (c : M), D.lg c = c → ∀ y y' : Fin K → M,
      D.lgv (Fin.snoc (D.lgv y) c : Fin (K + 1) → M) =
        D.lgv (Fin.snoc (D.lgv y') c : Fin (K + 1) → M) ↔ D.lgv y = D.lgv y' := by
    intro c hc y y'
    rw [lgv_snoc_lgv y c hc, lgv_snoc_lgv y' c hc]
    constructor
    · intro h; funext j; have := congrFun h j.castSucc; simpa using this
    · intro h; rw [h]
  have hcls0 : ∀ d, H.vdd.cls (D.toK (codeF D Finset.univ '' (D.cmap0 X o '' D.pt0 X o Fl d))) =
      c0 d := by
    intro d
    rw [himg0]
    have := H.cls_codes_eq (tkDef_pt0 (o := o) (Fl := Fl) hX d)
      (tkFunV_snoc_lgv hS 0 (zero_mem_of_closed hS)) (tkFunV_comp_map id) Finset.univ
      Finset.univ (fun y _ y' _ => (hlv 0 D.lg_zero y y').trans
        (by constructor <;> intro h <;> exact h))
    exact this
  have hcls1 : ∀ d, H.vdd.cls (D.toK (codeF D Finset.univ '' (D.cmap0 X o '' D.pt1 X o Fl d))) =
      c1 d := by
    intro d
    rw [himg1]
    exact H.cls_codes_eq (tkDef_pt1 (o := o) (Fl := Fl) hX d)
      (tkFunV_snoc_lgv hS 1 (one_mem_of_closed hS)) (tkFunV_comp_map id) Finset.univ
      (Finset.univ.erase o) (fun y _ y' _ => (hlv 1 D.lg_one y y').trans
        (by constructor <;> intro h <;> exact h))
  -- the degree parts of the contracted set
  have hdegc : ∀ y ∈ X, deg Flc (D.cmap0 X o y) =
      deg Fl y + if o ∈ D.frozen X (D.lgv y) then 0 else 1 := fun y hy =>
    deg_cmap0 (hK y hy)
  have hpart0 : gpart Flc Cc 0 = D.cmap0 X o '' D.pt0 X o Fl 0 := by
    ext z
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hd⟩
      rw [hdegc y hy] at hd
      by_cases ho : o ∈ D.frozen X (D.lgv y)
      · rw [if_pos ho] at hd; exact ⟨y, ⟨hy, by omega, ho⟩, rfl⟩
      · rw [if_neg ho] at hd; omega
    · rintro ⟨y, ⟨hy, hd, ho⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, by rw [hdegc y hy, if_pos ho, hd]⟩
  have hpartS : ∀ e, gpart Flc Cc (e + 1) =
      D.cmap0 X o '' D.pt0 X o Fl (e + 1) ∪ D.cmap0 X o '' D.pt1 X o Fl e := by
    intro e
    ext z
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hd⟩
      rw [hdegc y hy] at hd
      split_ifs at hd with ho
      · exact Or.inl ⟨y, ⟨hy, by omega, ho⟩, rfl⟩
      · exact Or.inr ⟨y, ⟨hy, by omega, ho⟩, rfl⟩
    · rintro (⟨y, ⟨hy, hd, ho⟩, rfl⟩ | ⟨y, ⟨hy, hd, ho⟩, rfl⟩)
      · exact ⟨⟨y, hy, rfl⟩, by rw [hdegc y hy, if_pos ho, hd]⟩
      · exact ⟨⟨y, hy, rfl⟩, by rw [hdegc y hy, if_neg ho, hd]⟩
  have hgC0 : gclsR H.vdd (gpart Flc Cc 0) = C (c0 0) := by
    rw [gclsR_KΔ H (fun z hz => hCK z hz.1), hpart0, hcls0]
  have hgCS : ∀ e, gclsR H.vdd (gpart Flc Cc (e + 1)) = C (c0 (e + 1) + c1 e) := by
    intro e
    rw [gclsR_KΔ H (fun z hz => hCK z hz.1), hpartS, Set.image_union]
    have hd1 : D.TKDef S (codeF D Finset.univ '' (D.cmap0 X o '' D.pt0 X o Fl (e + 1))) := by
      rw [himg0]; let _ := D.toLTKStructure
      exact FirstOrder.Language.Calc.DefFun.image
        ((tkFunV_snoc_lgv hS 0 (zero_mem_of_closed hS)).comp (tkFunV_codeF hS _)) (tkDef_pt0 hX _)
    have hd2 : D.TKDef S (codeF D Finset.univ '' (D.cmap0 X o '' D.pt1 X o Fl e)) := by
      rw [himg1]; let _ := D.toLTKStructure
      exact FirstOrder.Language.Calc.DefFun.image
        ((tkFunV_snoc_lgv hS 1 (one_mem_of_closed hS)).comp (tkFunV_codeF hS _)) (tkDef_pt1 hX _)
    have hdisj : Disjoint (codeF D Finset.univ '' (D.cmap0 X o '' D.pt0 X o Fl (e + 1)))
        (codeF D Finset.univ '' (D.cmap0 X o '' D.pt1 X o Fl e)) := by
      rw [himg0, himg1, Set.disjoint_left]
      rintro _ ⟨y, -, rfl⟩ ⟨y', -, h⟩
      have := congrFun h (iVv (Fin.last K))
      dsimp only at this
      rw [codeF_vv, codeF_vv] at this
      simp only [Fin.snoc_last, D.lg_zero, D.lg_one, D.vv_zero, D.vv_one] at this
      exact one_ne_zero this
    rw [H.cls_union hd1 hd2 hdisj, hcls0, hcls1, map_add]
  -- assembling
  rw [τG_eq_sum H (le_refl (K + 1)) Flc Cc, τG_eq_sum H (Nat.le_succ K) Fl X]
  simp only [← map_pow, ← map_mul, ← map_sum]
  congr 1
  rw [Finset.sum_range_succ' _ (K + 1)]
  simp only [hgCS, hgC0, gclsR_gpart_oneVF H hXo hFl]
  simp only [map_add, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' (fun d => Polynomial.X ^ d * C (c0 d)) (K + 1)]
  rw [Finset.sum_range_succ (fun d => Polynomial.X ^ d * (C (c1 d) * Polynomial.X)) (K + 1),
    show c1 (K + 1) = 0 from hc1]
  simp only [map_zero, zero_mul, mul_zero, add_zero, pow_zero, one_mul]
  have : ∀ d ∈ Finset.range (K + 1), Polynomial.X ^ (d + 1) * C (c1 d) =
      Polynomial.X ^ d * (C (c1 d) * Polynomial.X) := fun d _ => by ring
  rw [Finset.sum_congr rfl this]
  ring

end Contracted2

end TKVFModel

end PseudoExp.Section2
