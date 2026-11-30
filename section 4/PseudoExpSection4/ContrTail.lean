module

public import PseudoExpSection4.ContrGlue

/-!
# Appending `KΔ`-coordinates; shifted flags

* `appTail p y`: `y ∈ VF^{n₀+1} × KΔ^q` followed by the `KΔ`-coordinates `p y`.
  `Hyp4X.contrVal_appTail`: the class of a standard contraction does not change (the map keeps
  every `VF`-coordinate; Corollary 4.22).
* `Hyp4X.contrVal_flags_shift`: if the degrees for two sets of flags differ by a constant `δ` on
  the `KΔ`-coordinates of `Z`, the classes of the standard contractions differ by the factor `X^δ`.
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

/-! ### Appending `KΔ`-coordinates -/

section AppTail

variable {n q l : ℕ}

/-- `y` followed by the coordinates `p y`. -/
def appTail (p : (Fin (n + q) → M) → (Fin l → M)) (y : Fin (n + q) → M) :
    Fin (n + (q + l)) → M :=
  Fin.append (fun i => y (Fin.castAdd q i)) (Fin.append (fun j => y (Fin.natAdd n j)) (p y))

theorem appTail_castAdd (p : (Fin (n + q) → M) → (Fin l → M)) (y : Fin (n + q) → M)
    (i : Fin n) : appTail p y (Fin.castAdd (q + l) i) = y (Fin.castAdd q i) := by
  simp [appTail]

theorem appTail_natAdd_castAdd (p : (Fin (n + q) → M) → (Fin l → M)) (y : Fin (n + q) → M)
    (j : Fin q) : appTail p y (Fin.natAdd n (Fin.castAdd l j)) = y (Fin.natAdd n j) := by
  simp [appTail]

theorem appTail_natAdd_natAdd (p : (Fin (n + q) → M) → (Fin l → M)) (y : Fin (n + q) → M)
    (j : Fin l) : appTail p y (Fin.natAdd n (Fin.natAdd q j)) = p y j := by
  simp [appTail]

theorem tkFunV_appTail {P : Set M} {p : (Fin (n + q) → M) → (Fin l → M)} (hp : D.TKFunV P p) :
    D.TKFunV P (appTail p) := by
  refine tkFunV_of_coords fun z => ?_
  refine Fin.addCases (fun i => ?_) (fun j => ?_) z
  · simp only [appTail, Fin.append_left]; exact tkFun1_var _
  · simp only [appTail, Fin.append_right]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]; exact tkFun1_var _
    · simp only [Fin.append_right]; exact hp.coord j

theorem appTail_injective (p : (Fin (n + q) → M) → (Fin l → M)) :
    Function.Injective (appTail (n := n) (q := q) p) := by
  intro y y' e
  funext z
  refine Fin.addCases (fun i => ?_) (fun j => ?_) z
  · have := congrFun e (Fin.castAdd (q + l) i)
    rwa [appTail_castAdd, appTail_castAdd] at this
  · have := congrFun e (Fin.natAdd n (Fin.castAdd l j))
    rwa [appTail_natAdd_castAdd, appTail_natAdd_castAdd] at this

theorem kTail_appTail {p : (Fin (n + q) → M) → (Fin l → M)} {Y : Set (Fin (n + q) → M)}
    (hK : D.KTail Y) (hpK : ∀ y ∈ Y, ∀ i, p y i ∈ D.KΔ) : D.KTail (appTail p '' Y) := by
  rintro a c ⟨y, hy, hye⟩ j
  have hc : c = fun j => appTail p y (Fin.natAdd n j) := by
    funext j; rw [hye]; simp
  rw [hc]
  have h1 : Fin.append (fun i => y (Fin.castAdd q i)) (fun j => y (Fin.natAdd n j)) = y := by
    funext z; refine Fin.addCases (fun i => ?_) (fun j => ?_) z <;> simp
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · show appTail p y (Fin.natAdd n (Fin.castAdd l j)) ∈ D.KΔ
    rw [appTail_natAdd_castAdd]
    exact hK (fun i => y (Fin.castAdd q i)) (fun j => y (Fin.natAdd n j))
      (show Fin.append _ _ ∈ Y by rw [h1]; exact hy) j
  · show appTail p y (Fin.natAdd n (Fin.natAdd q j)) ∈ D.KΔ
    rw [appTail_natAdd_natAdd]; exact hpK y hy j

end AppTail

theorem deg_appTail {n q l : ℕ} (Fl : Finset (Fin q)) (p : (Fin (n + q) → M) → (Fin l → M))
    (y : Fin (n + q) → M) :
    deg (Fl.map (Fin.castAddEmb l)) (fun j => appTail p y (Fin.natAdd n j)) =
      deg Fl (fun j => y (Fin.natAdd n j)) := by
  unfold deg
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  refine Finset.filter_congr fun j _ => ?_
  simp only [Function.comp_apply, Fin.castAddEmb_apply, appTail_natAdd_castAdd]

/-- **Appending definable `KΔ`-coordinates** does not change the class of a standard
contraction. -/
theorem Hyp4X.contrVal_appTail (H : D.Hyp4X S) (hF : VdDFamily H.vdd) {n₀ q l : ℕ}
    {Fl : Finset (Fin q)} {Y : Set (Fin (n₀ + 1 + q) → M)} (hY : D.TKDef S Y) (hK : D.KTail Y)
    {p : (Fin (n₀ + 1 + q) → M) → (Fin l → M)} (hp : D.TKFunV S p)
    (hpK : ∀ y ∈ Y, ∀ i, p y i ∈ D.KΔ) {c c' : DimEuler2}
    (hc : ContrVal S H.vdd (n₀ + 1) q Fl Y c)
    (hc' : ContrVal S H.vdd (n₀ + 1) (q + l) (Fl.map (Fin.castAddEmb l)) (appTail p '' Y) c') :
    c = c' :=
  H.cor_4_22 hF hY (tkDef_image hY (tkFunV_appTail hp)) hK (kTail_appTail hK hpK)
    (tkFunV_appTail hp) (appTail_injective p).injOn.bijOn_image
    (fun x _ i => appTail_castAdd p x i.castSucc) (fun x _ => deg_appTail Fl p x) hc hc'

/-! ### Shifted flags -/

open Classical in
theorem deg_newFl_cfib {m r : ℕ} (Fl : Finset (Fin m)) {X : Set (Fin (m + 1 + r) → M)}
    (b : M) (hv : Fin r → M) (y : Fin (m + 1) → M) (hy : ∀ j, Fin.tail y j ∈ D.KΔ) :
    deg (newFl Fl r) (D.cmap0 X (Fin.castAdd r 0) (stepF b hv y)) =
      deg Fl (Fin.tail y) +
        if Fin.castAdd r 0 ∈ D.frozen X (D.lgv (stepF b hv y)) then 0 else 1 := by
  classical
  rw [newFl_eq, deg_cmap0, deg_stepF]
  intro l hl
  simp only [Finset.mem_map, Fin.castAddEmb_apply, Fin.coe_succEmb] at hl
  obtain ⟨_, ⟨l', -, rfl⟩, rfl⟩ := hl
  simp only [stepF, Fin.append_left, Fin.cons_succ]
  exact hy l'

theorem Hyp4K.τG_flags_shift (H : D.Hyp4K S) {m : ℕ} {Fl Fl' : Finset (Fin m)} {δ : ℕ}
    {Y : Set (Fin m → M)} (hδ : ∀ t ∈ Y, deg Fl t = δ + deg Fl' t) :
    τG H.vdd Fl Y = toDE2 (X ^ δ) * τG H.vdd Fl' Y := by
  unfold τG
  rw [← map_mul]
  congr 1
  have hFd : ∀ d, m < d → X ^ d * gclsR H.vdd (gpart Fl Y d) = 0 := fun d hd => by
    rw [gpart_eq_empty hd, gclsR_empty H, mul_zero]
  rw [Finset.sum_subset (Finset.range_subset_range.mpr (show m + 1 ≤ δ + (m + 1) by omega))
    (fun d hd hd' => hFd d (by simp at hd hd'; omega)), Finset.sum_range_add, Finset.mul_sum]
  have h0 : ∑ d ∈ Finset.range δ, X ^ d * gclsR H.vdd (gpart Fl Y d) = 0 := by
    refine Finset.sum_eq_zero fun d hd => ?_
    have : gpart Fl Y d = ∅ := by
      ext t
      simp only [gpart, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro ht h
      have := hδ t ht
      simp at hd; omega
    rw [this, gclsR_empty H, mul_zero]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun e _ => ?_
  have : gpart Fl Y (δ + e) = gpart Fl' Y e := by
    ext t
    simp only [gpart, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ht, h⟩; exact ⟨ht, by have := hδ t ht; omega⟩
    · rintro ⟨ht, h⟩; exact ⟨ht, by rw [hδ t ht, h]⟩
  rw [this, pow_add]
  ring

/-- **Shifted flags**: if `deg Fl = δ + deg Fl'` on the `KΔ`-coordinates of `Z`, then a standard
contraction of `Z` with the flags `Fl` has the class `X^δ` times that of one with the flags
`Fl'` (with the same steps). -/
theorem Hyp4X.contrVal_flags_shift (H : D.Hyp4X S) {n m : ℕ} {Fl : Finset (Fin m)}
    {Z : Set (Fin (n + m) → M)} {c : DimEuler2} (hc : ContrVal S H.vdd n m Fl Z c) :
    D.KTail Z → ∀ (Fl' : Finset (Fin m)) (δ : ℕ),
      (∀ a, ∀ t ∈ vfib Z a, deg Fl t = δ + deg Fl' t) →
      ∃ c', ContrVal S H.vdd n m Fl' Z c' ∧ c = toDE2 (X ^ δ) * c' := by
  induction hc with
  | @nil m Fl Z =>
    intro _ Fl' δ hδ
    exact ⟨_, ContrVal.nil Fl' Z, H.toHyp4K.τG_flags_shift (hδ Fin.elim0)⟩
  | @cons n₀ m r Fl Z g h c hstep hrest ih =>
    intro hK Fl' δ hδ
    have hδ' : ∀ a, ∀ t ∈ vfib (D.contr Z g h) a,
        deg (newFl Fl r) t = δ + deg (newFl Fl' r) t := by
      intro a t ht
      rw [vfib_contr] at ht
      obtain ⟨w, ⟨y, hy, rfl⟩, rfl⟩ := ht
      have hyK : ∀ j, Fin.tail y j ∈ D.KΔ := fun j => hK _ _ hy j
      rw [stepMap, deg_newFl_cfib Fl _ _ y hyK, deg_newFl_cfib Fl' _ _ y hyK, hδ _ _ hy]
      omega
    obtain ⟨c', hc', e⟩ := ih (kTail_contr Z g h) (newFl Fl' r) δ hδ'
    exact ⟨c', ContrVal.cons hstep hc', e⟩

end TKVFModel

end PseudoExp.Section2
