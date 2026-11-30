module

public import PseudoExpSection4.Lemma424

/-!
# Independence of the order of contraction

A standard contraction of `A ⊆ VF^n × KΔ^m` in the order `σ` is a standard contraction, in the
order from the last coordinate to the first, of `permV σ A`, the set `A` with its
`VF`-coordinates permuted by `σ`. This file shows that its class does not depend on `σ`
(`Hyp4X.contrVal_perm`), as in the proof of Proposition 4.25:

* the case of a permutation that keeps the last coordinate follows by induction on `n`, carrying
  the first step along the permutation (`Hyp4X.ordInv_permLast`);
* the exchange of the last two coordinates is Lemma 4.24;
* the transpositions generate the symmetric group.

`Hyp4X.contrVal_unique`: for a fixed order the class is unique (Lemma 4.21 with `A' = A''`).
`Hyp4X.lemma_4_21_perm`: Lemma 4.21 for any common order `σ`.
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

open SignedValuedData Equiv

variable {D : TKVFModel hT hexp M} {S : Set M}

/-! ### Permuting the `VF`-coordinates -/

section Perm

/-- A permutation of the `VF`-coordinates of `VF^n × KΔ^m`. -/
def vfPerm {n m : ℕ} (σ : Perm (Fin n)) : Perm (Fin (n + m)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr σ (Equiv.refl (Fin m)))

@[simp] theorem vfPerm_castAdd {n m : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    vfPerm (m := m) σ (Fin.castAdd m i) = Fin.castAdd m (σ i) := by
  simp [vfPerm, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd]

@[simp] theorem vfPerm_natAdd {n m : ℕ} (σ : Perm (Fin n)) (l : Fin m) :
    vfPerm σ (Fin.natAdd n l) = Fin.natAdd n l := by
  simp [vfPerm, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd]

theorem vfPerm_mul {n m : ℕ} (σ τ : Perm (Fin n)) :
    vfPerm (m := m) (σ * τ) = vfPerm σ * vfPerm τ := by
  ext j : 1
  refine Fin.addCases (fun i => ?_) (fun l => ?_) j <;> simp

theorem vfPerm_one {n m : ℕ} : vfPerm (m := m) (1 : Perm (Fin n)) = 1 := by
  ext j : 1
  refine Fin.addCases (fun i => ?_) (fun l => ?_) j <;> simp

/-- `A` with its `VF`-coordinates permuted by `σ`. -/
def permV {n m : ℕ} (σ : Perm (Fin n)) (A : Set (Fin (n + m) → M)) : Set (Fin (n + m) → M) :=
  (fun x => x ∘ vfPerm σ) ⁻¹' A

theorem permV_mul {n m : ℕ} (σ τ : Perm (Fin n)) (A : Set (Fin (n + m) → M)) :
    permV (σ * τ) A = permV σ (permV τ A) := by
  ext x
  simp only [permV, Set.mem_preimage, vfPerm_mul, Perm.coe_mul]
  rfl

theorem permV_one {n m : ℕ} (A : Set (Fin (n + m) → M)) : permV 1 A = A := by
  ext x
  simp only [permV, Set.mem_preimage, vfPerm_one, Perm.coe_one, Function.comp_id]

theorem tkDef_permV {n m : ℕ} {σ : Perm (Fin n)} {A : Set (Fin (n + m) → M)}
    (hA : D.TKDef S A) : D.TKDef S (permV σ A) :=
  (tkFunV_comp_map (D := D) (P := S) (vfPerm σ)).preimage hA

theorem append_comp_vfPerm {n m : ℕ} (σ : Perm (Fin n)) (a : Fin n → M) (c : Fin m → M) :
    (Fin.append a c : Fin (n + m) → M) ∘ vfPerm σ = Fin.append (a ∘ σ) c := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun l => ?_) j <;> simp

theorem vfib_permV {n m : ℕ} (σ : Perm (Fin n)) (A : Set (Fin (n + m) → M)) (a : Fin n → M) :
    vfib (permV σ A) a = vfib A (a ∘ σ) := by
  ext c
  simp only [vfib, permV, Set.mem_preimage, Set.mem_setOf_eq, append_comp_vfPerm]

theorem kTail_permV {n m : ℕ} {σ : Perm (Fin n)} {A : Set (Fin (n + m) → M)} (hK : D.KTail A) :
    D.KTail (permV σ A) := by
  intro a c hc l
  rw [vfib_permV] at hc
  exact hK _ c hc l

/-- The permutation of `Fin (n₀ + 1)` that acts as `τ` on the first `n₀` and keeps the last. -/
def permLast {n₀ : ℕ} (τ : Perm (Fin n₀)) : Perm (Fin (n₀ + 1)) where
  toFun := Fin.lastCases (Fin.last n₀) fun i => (τ i).castSucc
  invFun := Fin.lastCases (Fin.last n₀) fun i => (τ.symm i).castSucc
  left_inv j := by induction j using Fin.lastCases <;> simp
  right_inv j := by induction j using Fin.lastCases <;> simp

@[simp] theorem permLast_last {n₀ : ℕ} (τ : Perm (Fin n₀)) : permLast τ (Fin.last n₀) =
    Fin.last n₀ := by
  simp [permLast]

@[simp] theorem permLast_castSucc {n₀ : ℕ} (τ : Perm (Fin n₀)) (i : Fin n₀) :
    permLast τ i.castSucc = (τ i).castSucc := by
  simp [permLast]

theorem permLast_mul {n₀ : ℕ} (σ τ : Perm (Fin n₀)) :
    permLast (σ * τ) = permLast σ * permLast τ := by
  ext j : 1
  induction j using Fin.lastCases <;> simp [Perm.mul_apply]

theorem permLast_one {n₀ : ℕ} : permLast (1 : Perm (Fin n₀)) = 1 := by
  ext j : 1
  induction j using Fin.lastCases <;> simp

theorem permLast_swap {n₀ : ℕ} (i j : Fin n₀) :
    permLast (swap i j) = swap i.castSucc j.castSucc := by
  ext k : 1
  induction k using Fin.lastCases with
  | last =>
    rw [permLast_last, swap_apply_of_ne_of_ne (Fin.castSucc_lt_last i).ne'
      (Fin.castSucc_lt_last j).ne']
  | cast k =>
    rw [permLast_castSucc, (Fin.castSucc_injective n₀).swap_apply]

theorem snoc_comp_permLast {n₀ : ℕ} (τ : Perm (Fin n₀)) (a : Fin n₀ → M) (t : M) :
    (Fin.snoc a t : Fin (n₀ + 1) → M) ∘ permLast τ = Fin.snoc (a ∘ τ) t := by
  funext j
  induction j using Fin.lastCases <;> simp

theorem fib1_permV {n₀ m : ℕ} (τ : Perm (Fin n₀)) (A : Set (Fin (n₀ + 1 + m) → M))
    (a : Fin n₀ → M) : fib1 (permV (permLast τ) A) a = fib1 A (a ∘ τ) := by
  ext y
  simp only [fib1, permV, Set.mem_preimage, Set.mem_setOf_eq, append_comp_vfPerm,
    snoc_comp_permLast]

/-- A step carried along a permutation of the other `VF`-coordinates. -/
theorem isStep_permV {n₀ m r : ℕ} (τ : Perm (Fin n₀)) {A : Set (Fin (n₀ + 1 + m) → M)}
    {g : (Fin n₀ → M) → (Fin (m + 1) → M) → M}
    {h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin r → M)} (hstep : D.IsStep S A g h) :
    D.IsStep S (permV (permLast τ) A) (fun a => g (a ∘ τ)) (fun a => h (a ∘ τ)) := by
  refine ⟨?_, fun a => ?_, fun a y hy => ?_, fun a => ?_⟩
  · convert (tkFunV_comp_map (D := D) (P := S) (vfPerm (m := m + 1) τ)).comp hstep.tkFun using 1
    funext x
    simp only [Function.comp_apply, vfPerm_castAdd, vfPerm_natAdd]
    rfl
  · rw [fib1_permV]; exact hstep.inj (a ∘ τ)
  · rw [fib1_permV] at hy; exact hstep.hK (a ∘ τ) y hy
  · rw [fib1_permV]; exact hstep.pb (a ∘ τ)

theorem cfib_permV {n₀ m r : ℕ} (τ : Perm (Fin n₀)) (A : Set (Fin (n₀ + 1 + m) → M))
    (g : (Fin n₀ → M) → (Fin (m + 1) → M) → M)
    (h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin r → M)) (a : Fin n₀ → M) :
    D.cfib (permV (permLast τ) A) (fun a => g (a ∘ τ)) (fun a => h (a ∘ τ)) a =
      D.cfib A g h (a ∘ τ) := by
  simp only [cfib, fib1_permV]
  rfl

theorem contr_permV {n₀ m r : ℕ} (τ : Perm (Fin n₀)) (A : Set (Fin (n₀ + 1 + m) → M))
    (g : (Fin n₀ → M) → (Fin (m + 1) → M) → M)
    (h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin r → M)) :
    D.contr (permV (permLast τ) A) (fun a => g (a ∘ τ)) (fun a => h (a ∘ τ)) =
      permV τ (D.contr A g h) := by
  ext x
  show _ ∈ D.cfib (permV (permLast τ) A) _ _ _ ↔ (x ∘ vfPerm τ) ∈ D.contr A g h
  rw [cfib_permV]
  simp only [contr, Set.mem_setOf_eq, Function.comp_apply, vfPerm_castAdd, vfPerm_natAdd]
  rfl

theorem swapLast_eq_permV {k m : ℕ} (A : Set (Fin (k + 1 + 1 + m) → M)) :
    swapLast A = permV (swap (Fin.last k).castSucc (Fin.last (k + 1))) A := by
  have e : (vfPerm (m := m) (swap (Fin.last k).castSucc (Fin.last (k + 1))) :
      Fin (k + 1 + 1 + m) → Fin (k + 1 + 1 + m)) = swp2 k m := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun l => ?_) j
    · rw [vfPerm_castAdd, swp2, (Fin.castAdd_injective (k + 1 + 1) m).swap_apply]
    · rw [vfPerm_natAdd, swp2_natAdd]
  ext x
  simp only [swapLast, permV, Set.mem_preimage, e]

end Perm

/-! ### The class does not depend on the order -/

section Order

/-- For a fixed order the class of a standard contraction is unique. -/
theorem Hyp4X.contrVal_unique (H : D.Hyp4X S) (hF : VdDFamily H.vdd) {n m : ℕ}
    {Fl : Finset (Fin m)} {A : Set (Fin (n + m) → M)} (hA : D.TKDef S A) (hK : D.KTail A)
    {c c' : DimEuler2} (hc : ContrVal S H.vdd n m Fl A c) (hc' : ContrVal S H.vdd n m Fl A c') :
    c = c' :=
  H.lemma_4_21 hF n hA hA hK hK (fun _ => rfl) hc hc'

/-- The permutation `σ` of the `VF`-coordinates does not change the class of a standard
contraction. -/
def Hyp4X.OrdInv (H : D.Hyp4X S) (n : ℕ) (σ : Perm (Fin n)) : Prop :=
  ∀ (m : ℕ) (Fl : Finset (Fin m)) (A : Set (Fin (n + m) → M)), D.TKDef S A → D.KTail A →
    ∀ {c c' : DimEuler2}, ContrVal S H.vdd n m Fl A c → ContrVal S H.vdd n m Fl (permV σ A) c' →
      c = c'

theorem Hyp4X.ordInv_one (H : D.Hyp4X S) (hF : VdDFamily H.vdd) (n : ℕ) : H.OrdInv n 1 := by
  intro m Fl A hA hK c c' hc hc'
  rw [permV_one] at hc'
  exact H.contrVal_unique hF hA hK hc hc'

theorem Hyp4X.OrdInv.mul {H : D.Hyp4X S} {n : ℕ} {σ τ : Perm (Fin n)} (hσ : H.OrdInv n σ)
    (hτ : H.OrdInv n τ) : H.OrdInv n (σ * τ) := by
  intro m Fl A hA hK c c' hc hc'
  obtain ⟨c₁, hc₁⟩ := H.exists_contrVal n Fl (tkDef_permV (σ := τ) hA) (kTail_permV hK)
  have e1 := hτ m Fl A hA hK hc hc₁
  rw [permV_mul] at hc'
  have e2 := hσ m Fl (permV τ A) (tkDef_permV hA) (kTail_permV hK) hc₁ hc'
  rw [e1, e2]

/-- A permutation that keeps the last coordinate: the first step is carried along it, and the
rest follows from the case of one coordinate less. -/
theorem Hyp4X.ordInv_permLast (H : D.Hyp4X S) (hF : VdDFamily H.vdd) {n₀ : ℕ}
    (ih : ∀ τ : Perm (Fin n₀), H.OrdInv n₀ τ) (τ : Perm (Fin n₀)) :
    H.OrdInv (n₀ + 1) (permLast τ) := by
  intro m Fl A hA hK c c' hc hc'
  obtain ⟨r, g', h', hs', hrest'⟩ := hc'.cons_inv
  have hB : D.TKDef S (permV (permLast τ) A) := tkDef_permV hA
  have hBA : permV (permLast τ⁻¹) (permV (permLast τ) A) = A := by
    rw [← permV_mul, ← permLast_mul, inv_mul_cancel, permLast_one, permV_one]
  have hs := isStep_permV τ⁻¹ hs'
  have hc2 := contr_permV (D := D) τ⁻¹ (permV (permLast τ) A) g' h'
  rw [hBA] at hs hc2
  obtain ⟨c'', hc''⟩ := H.exists_contrVal n₀ (newFl Fl r) (tkDef_contr hA hs) (kTail_contr _ _ _)
  have e1 : c = c'' := H.contrVal_unique hF hA hK hc (ContrVal.cons hs hc'')
  rw [hc2] at hc''
  have e2 : c' = c'' := ih τ⁻¹ _ (newFl Fl r) _ (tkDef_contr hB hs') (kTail_contr _ _ _) hrest' hc''
  rw [e1, e2]

/-- The exchange of the last two coordinates: Lemma 4.24. -/
theorem Hyp4X.ordInv_swap_pen (H : D.Hyp4X S) (hF : VdDFamily H.vdd)
    (hin : Lemma423Input D S H.vdd) (k : ℕ) :
    H.OrdInv (k + 1 + 1) (swap (Fin.last k).castSucc (Fin.last (k + 1))) := by
  intro m Fl A hA hK c c' hc hc'
  rw [← swapLast_eq_permV] at hc'
  exact H.lemma_4_24 hF hin hA hK hc hc'

theorem Hyp4X.ordInv_swap (H : D.Hyp4X S) (hF : VdDFamily H.vdd) (hin : Lemma423Input D S H.vdd)
    {n₀ : ℕ} (hl : ∀ τ : Perm (Fin n₀), H.OrdInv (n₀ + 1) (permLast τ))
    {σ : Perm (Fin (n₀ + 1))} (hσ : σ.IsSwap) : H.OrdInv (n₀ + 1) σ := by
  obtain ⟨x, y, hxy, rfl⟩ := hσ
  have hfix : ∀ x y : Fin (n₀ + 1), x ≠ Fin.last n₀ → y ≠ Fin.last n₀ →
      H.OrdInv (n₀ + 1) (swap x y) := by
    intro x y hx hy
    rw [← Fin.castSucc_castPred x hx, ← Fin.castSucc_castPred y hy, ← permLast_swap]
    exact hl _
  have hlast : ∀ x : Fin (n₀ + 1), x ≠ Fin.last n₀ → H.OrdInv (n₀ + 1) (swap x (Fin.last n₀)) := by
    intro x hx
    cases n₀ with
    | zero => exact absurd (Fin.ext (by have := x.isLt; simp only [Fin.val_last]; omega)) hx
    | succ k =>
      by_cases hxp : x = (Fin.last k).castSucc
      · subst hxp; exact H.ordInv_swap_pen hF hin k
      · have hp : (Fin.last k).castSucc ≠ Fin.last (k + 1) := (Fin.castSucc_lt_last _).ne
        have e := swap_apply_apply (swap x (Fin.last k).castSucc) (Fin.last k).castSucc
          (Fin.last (k + 1))
        rw [swap_apply_right, swap_apply_of_ne_of_ne hx.symm hp.symm, swap_inv] at e
        rw [e]
        exact Hyp4X.OrdInv.mul (Hyp4X.OrdInv.mul (hfix _ _ hx hp) (H.ordInv_swap_pen hF hin k))
          (hfix _ _ hx hp)
  by_cases hx : x = Fin.last n₀
  · subst hx
    rw [swap_comm]
    exact hlast y hxy.symm
  · by_cases hy : y = Fin.last n₀
    · subst hy; exact hlast x hx
    · exact hfix x y hx hy

/-- **Independence of the order of contraction.** -/
theorem Hyp4X.ordInv (H : D.Hyp4X S) (hF : VdDFamily H.vdd) (hin : Lemma423Input D S H.vdd) :
    ∀ (n : ℕ) (σ : Perm (Fin n)), H.OrdInv n σ
  | 0, σ => by rw [Subsingleton.elim σ 1]; exact H.ordInv_one hF 0
  | n₀ + 1, σ => by
    have hl := H.ordInv_permLast hF (H.ordInv hF hin n₀)
    have hmem : σ ∈ Submonoid.closure {σ : Perm (Fin (n₀ + 1)) | σ.IsSwap} := by
      rw [Perm.mclosure_isSwap]; trivial
    exact Submonoid.closure_induction (motive := fun σ _ => H.OrdInv (n₀ + 1) σ)
      (fun σ hσ => H.ordInv_swap hF hin hl hσ) (H.ordInv_one hF _)
      (fun _ _ _ _ h1 h2 => Hyp4X.OrdInv.mul h1 h2) hmem

/-- **Independence of the order of contraction**, stated for two orders: the standard
contractions of `A` in the orders `σ` and `σ'` have the same class. -/
theorem Hyp4X.contrVal_perm (H : D.Hyp4X S) (hF : VdDFamily H.vdd)
    (hin : Lemma423Input D S H.vdd) {n m : ℕ} {Fl : Finset (Fin m)} {A : Set (Fin (n + m) → M)}
    (hA : D.TKDef S A) (hK : D.KTail A) (σ σ' : Perm (Fin n)) {c c' : DimEuler2}
    (hc : ContrVal S H.vdd n m Fl (permV σ A) c) (hc' : ContrVal S H.vdd n m Fl (permV σ' A) c') :
    c = c' := by
  have e : permV σ' A = permV (σ' * σ⁻¹) (permV σ A) := by
    rw [← permV_mul, inv_mul_cancel_right]
  rw [e] at hc'
  exact H.ordInv hF hin n _ m Fl _ (tkDef_permV hA) (kTail_permV hK) hc hc'

/-- **Lemma 4.21** for any common order `σ`. -/
theorem Hyp4X.lemma_4_21_perm (H : D.Hyp4X S) (hF : VdDFamily H.vdd) {n m m' : ℕ}
    {Fl : Finset (Fin m)} {Fl' : Finset (Fin m')} {A : Set (Fin (n + m) → M)}
    {A' : Set (Fin (n + m') → M)} (hA : D.TKDef S A) (hA' : D.TKDef S A') (hK : D.KTail A)
    (hK' : D.KTail A') (hfib : ∀ a, τG H.vdd Fl (vfib A a) = τG H.vdd Fl' (vfib A' a))
    (σ : Perm (Fin n)) {c c' : DimEuler2} (hc : ContrVal S H.vdd n m Fl (permV σ A) c)
    (hc' : ContrVal S H.vdd n m' Fl' (permV σ A') c') : c = c' :=
  H.lemma_4_21 hF n (tkDef_permV hA) (tkDef_permV hA') (kTail_permV hK) (kTail_permV hK')
    (fun a => by rw [vfib_permV, vfib_permV]; exact hfib _) hc hc'

end Order

end TKVFModel

end PseudoExp.Section2
