module

public import PseudoExpSection3.Thm38Prelim
public import PseudoExpSection3.Lemma36

/-!
# Theorem 3.8, base case: slices and focus points

In the base case `n = 1` of Theorem 3.8, one special bijection `T'` on `𝔭 × KΔ^m` is made from
Lemma 3.7 (with the parameters `c ∈ KΔ^m` as frozen coordinates). Its slice at `c` is a special
bijection on `𝔭 × {c}`, which plays the role of `T_c` in the paper; it is uniform in `c` by
construction.

* `sliceK X c`: the slice `X × {c}`; it is a union of polydiscs of `X × KΔ^m`
  (`saturated_padTo_sliceK`).
* `eSl m L`: the permutation of coordinates from `𝔭 × {c}` with `L` slots to the layout of
  Lemma 3.6 (`padSet`: the `VF`-coordinate first, then the constant `KΔ`-coordinates).
* `valid_slice`: the slice of `T'` at `c`, relabelled, is valid on `padSet (c, 0) w`.
* `focusSet w T'`: the union over `c ∈ KΔ^m` and over the components of the sets `A_i` of
  Lemma 3.6 (`ran λ` in the paper); it is definable over `S` (`tkDef_focusSet`) and contains the
  focus points of every slice (`focusPts_subset_focusSet`).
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

/-- From `𝔭 × {c}` with `L` slots, `Fin (1 + m + L)`, to Lemma 3.6's layout `Fin (m + L + 1)`. -/
@[expose] def eSl (m L : ℕ) : Fin (1 + m + L) ≃ Fin (m + L + 1) := finCongr (by omega)

theorem pad_append_comp {m L : ℕ} (c : Fin m → M) (a : M) :
    SignedValuedData.pad (M := M) (Fin.append c (0 : Fin L → M)) a ∘ eSl m L =
      padPt L (Fin.append (fun _ : Fin 1 => a) c) := by
  funext q
  induction q using Fin.addCases with
  | left q' =>
    induction q' using Fin.addCases with
    | left i =>
      have e : eSl m L (Fin.castAdd L (Fin.castAdd m i)) = 0 :=
        Fin.ext (by simp [eSl])
      simp only [Function.comp_apply, e, SignedValuedData.pad_zero]
      simp [padPt]
    | right j =>
      have e : eSl m L (Fin.castAdd L (Fin.natAdd 1 j)) = Fin.succ (Fin.castAdd L j) :=
        Fin.ext (by simp [eSl]; omega)
      simp only [Function.comp_apply, e]
      simp [SignedValuedData.pad, padPt]
  | right j =>
    have e : eSl m L (Fin.natAdd (1 + m) j) = Fin.succ (Fin.natAdd m j) :=
      Fin.ext (by simp [eSl]; omega)
    simp only [Function.comp_apply, e]
    simp [SignedValuedData.pad, padPt]

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M}

open Classical

variable {S : Set M}

/-! ### Prefixes of a valid chain -/

theorem Valid.take {N : ℕ} {A : Set (Fin N → M)} {cs : List (SComp M N)} (h : D.Valid S A cs)
    (j : ℕ) : D.Valid S A (cs.take j) := by
  rw [← List.take_append_drop j cs, valid_append] at h
  exact h.1

theorem Valid.getElem {N : ℕ} {A : Set (Fin N → M)} {cs : List (SComp M N)}
    (h : D.Valid S A cs) {j : ℕ} (hj : j < cs.length) :
    D.IsComp S (D.chainFun (cs.take j) '' A) cs[j] := by
  have h1 := h.take (j + 1)
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, valid_append] at h1
  exact h1.2.1

/-! ### Slices -/

/-- The slice `X × {c}`. -/
@[expose] def sliceK {K m : ℕ} (X : Set (Fin K → M)) (c : Fin m → M) : Set (Fin (K + m) → M) :=
  (fun x => Fin.append x c) '' X

theorem append_left_right {K m : ℕ} (v : Fin (K + m) → M) :
    Fin.append (fun i => v (Fin.castAdd m i)) (fun j => v (Fin.natAdd K j)) = v := by
  funext q
  induction q using Fin.addCases with
  | left i => simp
  | right j => simp

theorem saturated_padTo_sliceK {K m L : ℕ} {X : Set (Fin K → M)} {c : Fin m → M}
    (hc : ∀ j, D.lg (c j) = c j) :
    D.Saturated (padTo L (sliceK X c)) (padTo L (D.prodK X m)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨by simpa using hx, fun j => by simpa using hc j⟩, rfl⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ _ ⟨v, ⟨hvX, hvK⟩, rfl⟩ hl
    have hvc : (fun j => v (Fin.natAdd K j)) = c := by
      funext j
      have := congrFun hl (Fin.castAdd L (Fin.natAdd K j))
      simp only [lgv, padPt, Fin.append_left, Fin.append_right] at this
      rw [← hvK j, this, hc j]
    refine ⟨v, ⟨_, hvX, ?_⟩, rfl⟩
    rw [← hvc]
    exact append_left_right v

/-- The slice of a chain on `𝔭 × KΔ^m` at `c`, relabelled to the layout of Lemma 3.6, is valid on
`padSet (c, 0) w`, and it acts as the chain (also on prefixes). -/
theorem valid_slice {m L : ℕ} {Xd : Set (Fin 1 → M)} {w : M}
    (hXd : ∀ x, x ∈ Xd ↔ D.lg (x 0) = w) {Tc : List (SComp M (1 + m + L))}
    (hT : D.Valid S (padTo L (D.prodK Xd m)) Tc) {c : Fin m → M} (hc : ∀ j, D.lg (c j) = c j)
    (j : ℕ) :
    D.Valid S (D.padSet (Fin.append c (0 : Fin L → M)) w)
      ((Tc.take j).map (liftComp (eSl m L))) ∧
    ∀ a ∈ D.disc w, D.chainFun ((Tc.take j).map (liftComp (eSl m L)))
        (pad (Fin.append c (0 : Fin L → M)) a) ∘ eSl m L =
      D.chainFun (Tc.take j) (padPt L (Fin.append (fun _ : Fin 1 => a) c)) := by
  have hcorr : D.Corresp (eSl m L) (D.padSet (Fin.append c (0 : Fin L → M)) w)
      (padTo L (sliceK Xd c)) := by
    refine corresp_of_equiv (eSl m L) ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩
      rw [pad_append_comp]
      exact ⟨_, ⟨fun _ => a, (hXd _).mpr ha, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hx1 : x = fun _ : Fin 1 => x 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
      refine ⟨x 0, (hXd x).mp hx, ?_⟩
      have h1 := pad_append_comp (L := L) c (x 0)
      rw [← hx1] at h1
      show pad _ (x 0) = padPt L (Fin.append x c) ∘ (eSl m L).symm
      rw [← h1]
      funext q
      simp
  obtain ⟨h1, h2⟩ := Corresp.valid_liftChain hcorr ((hT.take j).restrict (saturated_padTo_sliceK hc))
  refine ⟨h1, fun a ha => ?_⟩
  rw [h2 _ ⟨a, ha, rfl⟩, pad_append_comp]

/-! ### The focus points of all slices -/

variable (D) in
/-- The points `a` of the disc such that, for some `c ∈ KΔ^m` and some component `j` of `Tc`, the
`j`-th intermediate image of `(a, c)` lies in the locus of the component and on the graph of its
focus: `ran λ` in the paper's proof of the base case of Theorem 3.8. -/
@[expose] def focusSet {m L : ℕ} (w : M) (Tc : List (SComp M (1 + m + L))) : Set M :=
  {a | D.lg a = w ∧ ∃ c : Fin m → M, (∀ j, D.lg (c j) = c j) ∧ ∃ j, ∃ h : j < Tc.length,
    D.chainFun (Tc.take j) (padPt L (Fin.append (fun _ : Fin 1 => a) c)) ∈ Tc[j].locus ∧
    D.chainFun (Tc.take j) (padPt L (Fin.append (fun _ : Fin 1 => a) c)) Tc[j].coord =
      Tc[j].focus (D.chainFun (Tc.take j) (padPt L (Fin.append (fun _ : Fin 1 => a) c)))}

theorem focusPts_subset_focusSet {m L : ℕ} {Xd : Set (Fin 1 → M)} {w : M}
    (hXd : ∀ x, x ∈ Xd ↔ D.lg (x 0) = w) {Tc : List (SComp M (1 + m + L))}
    (hT : D.Valid S (padTo L (D.prodK Xd m)) Tc) {c : Fin m → M} (hc : ∀ j, D.lg (c j) = c j)
    (j : ℕ) :
    D.focusPts (Fin.append c (0 : Fin L → M)) w (Tc.map (liftComp (eSl m L))) j ⊆
      D.focusSet w Tc := by
  rintro a ⟨ha, hj, hloc, hfoc⟩
  have hj' : j < Tc.length := by simpa using hj
  have hrel := (valid_slice hXd hT hc j).2 a ha
  rw [← List.map_take] at hloc hfoc
  refine ⟨ha, c, hc, j, hj', ?_, ?_⟩
  · have : D.chainFun ((Tc.take j).map (liftComp (eSl m L)))
        (pad (Fin.append c (0 : Fin L → M)) a) ∘ eSl m L ∈ Tc[j].locus := by
      simpa [liftComp] using hloc
    rwa [hrel] at this
  · have h1 := hfoc
    simp only [List.getElem_map, liftComp] at h1
    have e1 := congrFun hrel Tc[j].coord
    simp only [Function.comp_apply] at e1
    rw [← e1, h1, ← hrel]

/-- A finite union of definable sets is definable. -/
theorem tkDef_iUnion_fin {P : Set M} {α : Type*} [Finite α] {k : ℕ} {X : Fin k → Set (α → M)}
    (h : ∀ i, D.TKDef P (X i)) : D.TKDef P (⋃ i, X i) := by
  have := (tkDef_iInter fun i => (h i).compl).compl
  refine this.congr ?_
  ext v
  simp

theorem tkDef_focusSet {m L : ℕ} {Xd : Set (Fin 1 → M)} {w : M} (hXdS : D.TKDef S Xd)
    (hXd : ∀ x, x ∈ Xd ↔ D.lg (x 0) = w) {Tc : List (SComp M (1 + m + L))}
    (hT : D.Valid S (padTo L (D.prodK Xd m)) Tc) :
    D.TKDef S {x : Fin 1 → M | x 0 ∈ D.focusSet w Tc} := by
  -- the condition at stage `j`, for `v = (x, c)`
  let F : ℕ → (Fin 1 ⊕ Fin m → M) → (Fin (1 + m + L) → M) := fun j v =>
    D.chainFun (Tc.take j) (padPt L (Fin.append (v ∘ Sum.inl) (v ∘ Sum.inr)))
  have hap : D.TKFunV S fun v : Fin 1 ⊕ Fin m → M => Fin.append (v ∘ Sum.inl) (v ∘ Sum.inr) := by
    refine tkFunV_of_coords fun q => ?_
    induction q using Fin.addCases with
    | left i => exact (tkFun1_var (Sum.inl i)).congr fun v => by simp
    | right j => exact (tkFun1_var (Sum.inr j)).congr fun v => by simp
  have hF : ∀ j, D.TKFunV S (F j) := fun j =>
    (hap.comp (tkFunV_padPt L)).comp (hT.take j).tkFunV_chainFun
  let Pj : Fin Tc.length → Set (Fin 1 ⊕ Fin m → M) := fun j =>
    {v | F j v ∈ Tc[j.1].locus ∧ F j v Tc[j.1].coord = Tc[j.1].focus (F j v)}
  have hPj : ∀ j, D.TKDef S (Pj j) := by
    intro j
    have hc := hT.getElem j.2
    exact ((hF j).preimage hc.def_locus).inter
      (tkDef_eq ((hF j).coord _) (hc.tkFun1_focus.comp_vecV (hF j)))
  have hK : D.TKDef S {v : Fin 1 ⊕ Fin m → M | ∀ j, D.lg (v (Sum.inr j)) = v (Sum.inr j)} :=
    (tkDef_iInter fun j => tkDef_eq (tkFun1_var (Sum.inr j)).lg
      (tkFun1_var (Sum.inr j))).congr (by ext v; simp)
  have hE := tkDef_exists (R := fun (x : Fin 1 → M) (c : Fin m → M) =>
    (∀ j, D.lg (c j) = c j) ∧ Sum.elim x c ∈ ⋃ j, Pj j) ((hK.inter (tkDef_iUnion_fin hPj)).congr (by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have e : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by
          funext z; rcases z with z | z <;> rfl
        rw [e]; exact h2
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have e : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by
          funext z; rcases z with z | z <;> rfl
        rw [e] at h2; exact h2))
  refine (hXdS.inter hE).congr ?_
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, focusSet, Pj, F]
  have hx1 : (fun _ : Fin 1 => x 0) = x := funext fun i => by rw [Fin.fin_one_eq_zero i]
  rw [hx1, hXd]
  constructor
  · rintro ⟨hw, c, hc, j, hj⟩
    exact ⟨hw, c, hc, j.1, j.2, by simpa using hj⟩
  · rintro ⟨hw, c, hc, j, hj, hj'⟩
    exact ⟨hw, c, hc, ⟨j, hj⟩, by simpa using hj'⟩

end TKVFModel

end PseudoExp.Section2
