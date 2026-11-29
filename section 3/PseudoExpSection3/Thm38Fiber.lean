module

public import PseudoExpSection3.Thm38Glue

/-!
# Theorem 3.8: the inductive statement, and fibers over one coordinate

* `Thm38Prop n`: Theorem 3.8 for an `S`-definable `RV`-polydisc with at most `n` coordinates not
  frozen (and `R` the identity), over every base satisfying `Hyp38`. Theorem 3.8 for a general `R`
  follows (see `Thm38`).
* `thm38Prop_zero`: the case `n = 0`.
* `mem_rvPolydisc_insertNth`: an `RV`-polydisc is the product of the `rv`-disc of a coordinate
  `i` that is not frozen and the polydisc of the other coordinates.
* `fiber_chain`: the inductive hypothesis, over the base `𝕊⟨a⟩`, on the fiber over `a`.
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

/-- The number of coordinates outside `F`. -/
@[expose] noncomputable def nfCount {N : ℕ} (F : Set (Fin N)) : ℕ :=
  (Finset.univ.filter fun j => j ∉ F).card

variable (D) in
/-- **The inductive statement of Theorem 3.8.** Over every base `S` with the hypotheses `Hyp38`,
for every `S`-definable `RV`-polydisc `𝔭` with at most `n` coordinates not frozen and every
function `τ(x, c)` definable over `S`, `x ∈ VF^N`, `c ∈ KΔ^m`, there are successive special bijections
`φ` on `𝔭` after which every `τ(-, c)` is `rv`-contractible. -/
@[expose] def Thm38Prop (n : ℕ) : Prop :=
  ∀ (S : Set M), D.Hyp38 S → ∀ {N : ℕ} (w : Fin N → M) (F : Set (Fin N)), (∀ j, w j ∈ D.KΔ) →
    D.TKDef S (D.rvPolydisc w F) → nfCount F ≤ n →
    ∀ {m : ℕ} (τ : (Fin N → M) → (Fin m → M) → M),
      D.TKFun1 S (fun v : Fin N ⊕ Fin m → M => τ (v ∘ Sum.inl) (v ∘ Sum.inr)) →
      ∃ (K' : ℕ) (Y : Set (Fin K' → M)) (φ : (Fin N → M) → (Fin K' → M)),
        D.Reach S (D.rvPolydisc w F) Y φ ∧
        ∀ c : Fin m → M, (∀ j, c j ∈ D.KΔ) → ∀ x ∈ D.rvPolydisc w F, ∀ x' ∈ D.rvPolydisc w F,
          D.lgv (φ x) = D.lgv (φ x') → D.lg (τ x c) = D.lg (τ x' c)

theorem Thm38Prop.mono {n n' : ℕ} (h : D.Thm38Prop n') (hn : n ≤ n') : D.Thm38Prop n := by
  intro S H N w F hw hP hc
  exact h S H w F hw hP (hc.trans hn)

/-- **The case `n = 0`**: all coordinates are frozen, so the polydisc is a point. -/
theorem thm38Prop_zero : D.Thm38Prop 0 := by
  intro S H N w F hw hP hc m τ hτ
  have hF : ∀ j, j ∈ F := by
    intro j
    by_contra hj
    have : j ∈ Finset.univ.filter (fun j => j ∉ F) := by simp [hj]
    have h0 : nfCount F = 0 := Nat.le_zero.mp hc
    rw [nfCount, Finset.card_eq_zero] at h0
    rw [h0] at this
    exact absurd this (Finset.notMem_empty j)
  refine ⟨N, _, id, Reach.refl, fun c _ x hx x' hx' _ => ?_⟩
  have : x = x' := funext fun j => (hx.2 j (hF j)).trans (hx'.2 j (hF j)).symm
  rw [this]

/-! ### Fibers over one coordinate -/

section Fiber

variable {N : ℕ} (i : Fin (N + 1)) {w : Fin (N + 1) → M} {F : Set (Fin (N + 1))}

/-- **A polydisc as a product.** For a coordinate `i` that is not frozen, a point lies in the
polydisc if and only if its coordinate `i` lies in the `rv`-disc of `w i` and the other coordinates
lie in the polydisc of the other coordinates. -/
theorem mem_rvPolydisc_insertNth (hi : i ∉ F) (a : M) (y : Fin N → M) :
    Fin.insertNth i a y ∈ D.rvPolydisc w F ↔
      D.lg a = w i ∧ y ∈ D.rvPolydisc (w ∘ i.succAbove) (i.succAbove ⁻¹' F) := by
  constructor
  · rintro ⟨hl, hfr⟩
    refine ⟨by simpa [lgv] using congrFun hl i, funext fun j => ?_, fun j hj => ?_⟩
    · simpa [lgv] using congrFun hl (i.succAbove j)
    · simpa using hfr _ hj
  · rintro ⟨ha, hl, hfr⟩
    refine ⟨funext fun j => ?_, fun j hj => ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · simpa [lgv] using ha
      · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
        simpa [lgv] using congrFun hl j'
    · have hji : j ≠ i := fun e => hi (e ▸ hj)
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hji
      simpa using hfr j' hj

theorem mem_rvPolydisc_iff_removeNth (hi : i ∉ F) (x : Fin (N + 1) → M) :
    x ∈ D.rvPolydisc w F ↔
      D.lg (x i) = w i ∧ Fin.removeNth i x ∈ D.rvPolydisc (w ∘ i.succAbove) (i.succAbove ⁻¹' F) := by
  conv_lhs => rw [← Fin.insertNth_self_removeNth i x]
  exact mem_rvPolydisc_insertNth i hi _ _

theorem nfCount_succAbove (hi : i ∉ F) : nfCount (i.succAbove ⁻¹' F) + 1 = nfCount F := by
  unfold nfCount
  rw [Fin.univ_succAbove N i, Finset.filter_cons, if_pos hi, Finset.card_cons,
    Finset.filter_map, Finset.card_map]
  rfl

theorem tkFunV_insertNth {α : Type*} [Finite α] {P : Set M} {g : (α → M) → M}
    (hg : D.TKFun1 P g) {G : (α → M) → (Fin N → M)} (hG : D.TKFunV P G) :
    D.TKFunV P fun u => Fin.insertNth i (g u) (G u) := by
  refine tkFunV_of_coords fun j => ?_
  rcases eq_or_ne j i with rfl | hj
  · exact hg.congr fun u => by simp
  · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
    exact (hG.coord j').congr fun u => by simp

/-- The polydisc of the other coordinates is definable over the same base. -/
theorem tkDef_rvPolydisc_succAbove {P : Set M} (hi : i ∉ F) (hwi : w i ∈ D.KΔ)
    (hP : D.TKDef P (D.rvPolydisc w F)) :
    D.TKDef P (D.rvPolydisc (w ∘ i.succAbove) (i.succAbove ⁻¹' F)) := by
  have hins : D.TKFunV P fun v : Fin N ⊕ Fin 1 → M =>
      Fin.insertNth i (v (Sum.inr 0)) (v ∘ Sum.inl) :=
    tkFunV_insertNth i (tkFun1_var _) (tkFunV_comp_map Sum.inl)
  refine (tkDef_exists1 (R := fun y a => Fin.insertNth i a y ∈ D.rvPolydisc w F)
    (hins.preimage hP)).congr ?_
  ext y
  simp only [Set.mem_ofPred_eq, mem_rvPolydisc_insertNth i hi]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨w i, D.toSignedValuedData.lg_of_mem_KΔ hwi, h⟩⟩

/-- The `rv`-disc of the coordinate `i` is definable over the same base. -/
theorem tkDef_disc_coord {P : Set M} (hi : i ∉ F) (hw : ∀ j, w j ∈ D.KΔ)
    (hP : D.TKDef P (D.rvPolydisc w F)) :
    D.TKDef P {v : Fin 1 → M | D.lg (v 0) = w i} := by
  have hins : D.TKFunV P fun v : Fin 1 ⊕ Fin N → M =>
      Fin.insertNth i (v (Sum.inl 0)) (v ∘ Sum.inr) :=
    tkFunV_insertNth i (tkFun1_var _) (tkFunV_comp_map Sum.inr)
  refine (tkDef_exists (R := fun (a : Fin 1 → M) y => Fin.insertNth i (a 0) y ∈ D.rvPolydisc w F)
    (hins.preimage hP)).congr ?_
  ext v
  simp only [Set.mem_ofPred_eq, mem_rvPolydisc_insertNth i hi]
  refine ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨w ∘ i.succAbove, h, ?_, fun j _ => rfl⟩⟩
  funext j
  exact D.toSignedValuedData.lg_of_mem_KΔ (hw _)

/-- **The inductive hypothesis on a fiber.** Over the base `𝕊⟨a⟩ = tkClosure (S ∪ {a})`, there is a
special bijection `R_a` on the polydisc of the other coordinates after which every
`τ(insertNth i a -, c)` is `rv`-contractible. -/
theorem fiber_chain {n : ℕ} (IH : D.Thm38Prop n) (H : D.Hyp38 S) (hi : i ∉ F)
    (hw : ∀ j, w j ∈ D.KΔ) (hP : D.TKDef S (D.rvPolydisc w F)) (hc : nfCount F ≤ n + 1)
    {m : ℕ} {τ : (Fin (N + 1) → M) → (Fin m → M) → M}
    (hτ : D.TKFun1 S (fun v : Fin (N + 1) ⊕ Fin m → M => τ (v ∘ Sum.inl) (v ∘ Sum.inr)))
    (a : M) :
    ∃ (ℓ : ℕ) (R : List (SComp M (N + ℓ))), AppendForm R ∧
      D.Valid (tkClosure D (S ∪ {a}))
        (padTo ℓ (D.rvPolydisc (w ∘ i.succAbove) (i.succAbove ⁻¹' F))) R ∧
      ∀ c : Fin m → M, (∀ j, c j ∈ D.KΔ) →
        ∀ y ∈ D.rvPolydisc (w ∘ i.succAbove) (i.succAbove ⁻¹' F),
        ∀ y' ∈ D.rvPolydisc (w ∘ i.succAbove) (i.succAbove ⁻¹' F),
          D.lgv (D.chainFun R (padPt ℓ y)) = D.lgv (D.chainFun R (padPt ℓ y')) →
          D.lg (τ (Fin.insertNth i a y) c) = D.lg (τ (Fin.insertNth i a y') c) := by
  set Sa := tkClosure D (S ∪ {a})
  have Ha := H.change (Set.finite_singleton a)
  have hSSa : S ⊆ Sa := Hyp38.subset_change
  have haSa : a ∈ Sa := subset_tkClosure _ (Or.inr rfl)
  have hP' := (tkDef_rvPolydisc_succAbove i hi (hw i) hP).mono hSSa
  have hc' : nfCount (i.succAbove ⁻¹' F) ≤ n := by
    have := nfCount_succAbove i hi (F := F); omega
  -- the function on the fiber
  have hτa : D.TKFun1 Sa (fun v : Fin N ⊕ Fin m → M =>
      τ (Fin.insertNth i a (v ∘ Sum.inl)) (v ∘ Sum.inr)) := by
    have hmap : D.TKFunV Sa fun v : Fin N ⊕ Fin m → M =>
        (Sum.elim (Fin.insertNth i a (v ∘ Sum.inl)) (v ∘ Sum.inr) : Fin (N + 1) ⊕ Fin m → M) := by
      refine tkFunV_of_coords fun q => ?_
      rcases q with j | j
      · exact ((tkFunV_insertNth i (tkFun1_const haSa) (tkFunV_comp_map Sum.inl)).coord j).congr
          fun v => rfl
      · exact tkFun1_var (Sum.inr j)
    have hτ' : D.TKFun1 Sa (fun v : Fin (N + 1) ⊕ Fin m → M => τ (v ∘ Sum.inl) (v ∘ Sum.inr)) :=
      TKDef.mono hτ hSSa
    exact hτ'.comp_fun hmap
  obtain ⟨K', Y, φ, hR, hcontr⟩ := IH Sa Ha _ _ (fun j => hw _) hP' hc'
    (fun y c => τ (Fin.insertNth i a y) c) hτa
  obtain ⟨ℓ, R, σ, hAF, hRv, hRf⟩ := hR.flatten
  refine ⟨ℓ, R, hAF, hRv, fun c hc y hy y' hy' hl => ?_⟩
  rw [hRf y hy, hRf y' hy', lgv_comp_equiv_iff] at hl
  exact hcontr c hc y hy y' hy' hl

end Fiber

end TKVFModel

end PseudoExp.Section2
