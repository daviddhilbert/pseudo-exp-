module

public import PseudoExpSection4.RelUnary

/-!
# Example 4.16 for `RV`-pullbacks

**Statement proved** (`example_4_16`): let `A ⊆ VF^(k+1) × KΔ^(N − k − 1)` be an `S`-definable
`RV`-pullback and `T` a special bijection of length `1` on `A` (a component valid on `A × {0}`
whose slot is the appended coordinate) that targets the `VF`-coordinate `i`. Then `T` is
relatively special in the `(i, i)`-coordinate (Definition 4.15).

**For `RV`-pullbacks** (author's decision of 29 November 2026 for the formalization; the paper was
corrected accordingly with the author's approval on 30 November 2026, and now gives the
counterexample below). The statement was made for every definable `A`. That fails when `A` is not
an `RV`-pullback: if a fiber `A_a` meets an `rv`-fiber in
the single point `sn(t)` in the coordinate `i`, then `i` is frozen in the `RV`-hull of `A_a`, so no
special bijection on `A_a` moves it, while `T` may move it because `i` is not frozen in `RVH(A)`.
For example, the diagonal of `rv⁻¹(t)²` with the focus map `λ(x₂) = x₂`: over `x₂ = sn(t)`, `T`
sends `sn(t)` to `0`. See the section README.

**Proof.** The fiber of `A` over `a` is the preimage of `A` under the slice embedding `sliceEmb`
(the other `VF`-coordinates fixed at `a`). A component on `A` restricts to a component on the slice
(`IsComp.slice`): the locus and the focus are pulled back, the definability over `S` becomes
definability over `S⟨a⟩`, and the local condition is pulled back polydisc by polydisc. The one
place where `A` must be an `RV`-pullback is that a coordinate not frozen in `A` stays not frozen
in the fiber (`frozen_slice_iff`), which gives the hull of the fiber as the slice of the hull
(`hullPolydisc_slice`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 PseudoExp.Section4

universe u

/-! ### Slice embeddings -/

section Slice

variable {M : Type*} {n₁ n₂ : ℕ}

open Classical in
/-- The slice embedding: `z` at the positions `p`, the constants `b` elsewhere. -/
noncomputable def sliceEmb (p : Fin n₁ ↪ Fin n₂) (b : Fin n₂ → M) (z : Fin n₁ → M) :
    Fin n₂ → M :=
  fun j => if h : ∃ r, p r = j then z h.choose else b j

variable (p : Fin n₁ ↪ Fin n₂) (b : Fin n₂ → M)

theorem sliceEmb_apply_p (z : Fin n₁ → M) (r : Fin n₁) : sliceEmb p b z (p r) = z r := by
  have h : ∃ r', p r' = p r := ⟨r, rfl⟩
  simp only [sliceEmb, dif_pos h]
  exact congrArg z (p.injective h.choose_spec)

theorem sliceEmb_apply_of_not_mem (z : Fin n₁ → M) {j : Fin n₂} (hj : j ∉ Set.range p) :
    sliceEmb p b z j = b j := by
  have h : ¬ ∃ r, p r = j := hj
  simp only [sliceEmb, dif_neg h]

theorem sliceEmb_eq_off (z z' : Fin n₁ → M) {j : Fin n₂} (hj : j ∉ Set.range p) :
    sliceEmb p b z j = sliceEmb p b z' j := by
  rw [sliceEmb_apply_of_not_mem p b _ hj, sliceEmb_apply_of_not_mem p b _ hj]

theorem sliceEmb_comp (z : Fin n₁ → M) : sliceEmb p b z ∘ p = z :=
  funext fun r => sliceEmb_apply_p p b z r

theorem sliceEmb_comp_eq {y : Fin n₂ → M} (hy : ∀ j, j ∉ Set.range p → y j = b j) :
    sliceEmb p b (y ∘ p) = y := by
  funext j
  by_cases hj : j ∈ Set.range p
  · obtain ⟨r, rfl⟩ := hj
    rw [sliceEmb_apply_p]
    rfl
  · rw [sliceEmb_apply_of_not_mem p b _ hj, hy j hj]

theorem sliceEmb_map (f : M → M) (z : Fin n₁ → M) :
    (fun j => f (sliceEmb p b z j)) = sliceEmb p (f ∘ b) (f ∘ z) := by
  funext j
  by_cases hj : j ∈ Set.range p
  · obtain ⟨r, rfl⟩ := hj
    simp only [sliceEmb_apply_p, Function.comp_apply]
  · simp only [sliceEmb_apply_of_not_mem p _ _ hj, Function.comp_apply]

theorem sliceEmb_update (z : Fin n₁ → M) (r : Fin n₁) (v : M) :
    sliceEmb p b (Function.update z r v) = Function.update (sliceEmb p b z) (p r) v := by
  funext j
  by_cases hj : j ∈ Set.range p
  · obtain ⟨r', rfl⟩ := hj
    rw [sliceEmb_apply_p]
    by_cases h : r' = r
    · subst h
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne (p.injective.ne h), sliceEmb_apply_p]
  · have hne : j ≠ p r := fun h => hj ⟨r, h.symm⟩
    rw [sliceEmb_apply_of_not_mem p b _ hj, Function.update_of_ne hne,
      sliceEmb_apply_of_not_mem p b _ hj]

/-- `p` extended by the last coordinate. -/
def snocEmb : Fin (n₁ + 1) ↪ Fin (n₂ + 1) :=
  ⟨Fin.lastCases (Fin.last n₂) (fun r => (p r).castSucc), by
    intro u v h
    induction u using Fin.lastCases with
    | last =>
      induction v using Fin.lastCases with
      | last => rfl
      | cast v =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact absurd h.symm (Fin.castSucc_ne_last _)
    | cast u =>
      induction v using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact absurd h (Fin.castSucc_ne_last _)
      | cast v =>
        simp only [Fin.lastCases_castSucc] at h
        exact congrArg _ (p.injective (Fin.castSucc_injective _ h))⟩

theorem snocEmb_last : snocEmb p (Fin.last n₁) = Fin.last n₂ := by
  simp [snocEmb]

theorem snocEmb_castSucc (r : Fin n₁) : snocEmb p r.castSucc = (p r).castSucc := by
  simp [snocEmb]

theorem castSucc_not_mem_range_snocEmb {j : Fin n₂} (hj : j ∉ Set.range p) :
    j.castSucc ∉ Set.range (snocEmb p) := by
  rintro ⟨u, hu⟩
  induction u using Fin.lastCases with
  | last =>
    rw [snocEmb_last] at hu
    exact Fin.castSucc_ne_last _ hu.symm
  | cast u =>
    rw [snocEmb_castSucc] at hu
    exact hj ⟨u, Fin.castSucc_injective _ hu⟩

theorem snoc_mem_of_not_mem_range {Q : Set M} (hb : ∀ j, j ∉ Set.range p → b j ∈ Q) (v₀ : M) :
    ∀ j, j ∉ Set.range (snocEmb p) → (Fin.snoc b v₀ : Fin (n₂ + 1) → M) j ∈ Q := by
  intro j hj
  induction j using Fin.lastCases with
  | last => exact absurd ⟨Fin.last n₁, snocEmb_last p⟩ hj
  | cast j =>
    by_cases hjp : j ∈ Set.range p
    · obtain ⟨r, rfl⟩ := hjp
      exact absurd ⟨r.castSucc, snocEmb_castSucc p r⟩ hj
    · simp only [Fin.snoc_castSucc]
      exact hb j hjp

theorem sliceEmb_snoc (v₀ : M) (w : Fin (n₁ + 1) → M) :
    sliceEmb (snocEmb p) (Fin.snoc b v₀) w =
      Fin.snoc (sliceEmb p b (Fin.init w)) (w (Fin.last n₁)) := by
  funext j
  induction j using Fin.lastCases with
  | last =>
    have := sliceEmb_apply_p (snocEmb p) (Fin.snoc b v₀) w (Fin.last n₁)
    rw [snocEmb_last] at this
    rw [this, Fin.snoc_last]
  | cast j =>
    by_cases hj : j ∈ Set.range p
    · obtain ⟨r, rfl⟩ := hj
      have := sliceEmb_apply_p (snocEmb p) (Fin.snoc b v₀) w r.castSucc
      rw [snocEmb_castSucc] at this
      rw [this, Fin.snoc_castSucc, sliceEmb_apply_p]
      rfl
    · rw [sliceEmb_apply_of_not_mem _ _ _ (castSucc_not_mem_range_snocEmb p hj),
        Fin.snoc_castSucc, Fin.snoc_castSucc, sliceEmb_apply_of_not_mem p b _ hj]

/-- The preimage of a set definable over `P` under a slice embedding is definable over `P` and the
constants of the slice. -/
theorem definable_preimage_sliceEmb {L' : Language} [L'.Structure M] {P Q : Set M}
    {X : Set (Fin n₂ → M)} (hX : P.Definable L' X) (hPQ : P ⊆ Q)
    (hb : ∀ j, j ∉ Set.range p → b j ∈ Q) : Q.Definable L' (sliceEmb p b ⁻¹' X) := by
  classical
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hX
  subst hφ
  let g : P ⊕ Fin n₂ → Q ⊕ Fin n₁ := Sum.elim (fun s => Sum.inl ⟨s, hPQ s.2⟩)
    (fun j => if h : ∃ r, p r = j then Sum.inr h.choose
      else Sum.inl ⟨b j, hb j (by rintro ⟨r, hr⟩; exact h ⟨r, hr⟩)⟩)
  refine Set.definable_iff_exists_formula_sum.mpr ⟨φ.relabel g, ?_⟩
  ext z
  simp only [Set.mem_preimage, Set.mem_setOf_eq, Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext x
  rcases x with s | j
  · rfl
  · simp only [Function.comp_apply, g, Sum.elim_inr, sliceEmb]
    split_ifs with h <;> rfl

end Slice

/-- A component restricted to a slice: the locus and the focus pulled back. -/
noncomputable def SComp.slice {M : Type*} {n₁ n₂ : ℕ} (c : SComp M n₂) (p : Fin n₁ ↪ Fin n₂)
    (b : Fin n₂ → M) (r₀ s₀ : Fin n₁) : SComp M n₁ :=
  ⟨r₀, s₀, sliceEmb p b ⁻¹' c.locus, c.focus ∘ sliceEmb p b⟩

/-! ### Polydiscs and hulls of a slice -/

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] {D : SignedValuedData M}
  {n₁ n₂ : ℕ} (p : Fin n₁ ↪ Fin n₂) (b : Fin n₂ → M)

theorem lgv_sliceEmb (z : Fin n₁ → M) :
    D.lgv (sliceEmb p b z) = sliceEmb p (D.lg ∘ b) (D.lgv z) :=
  sliceEmb_map p b D.lg z

theorem lgv_sliceEmb_p (z : Fin n₁ → M) (r : Fin n₁) :
    D.lgv (sliceEmb p b z) (p r) = D.lgv z r := by
  show D.lg (sliceEmb p b z (p r)) = D.lg (z r)
  rw [sliceEmb_apply_p]

theorem lgv_sliceEmb_congr {z z' : Fin n₁ → M} (h : D.lgv z = D.lgv z') :
    D.lgv (sliceEmb p b z) = D.lgv (sliceEmb p b z') := by
  rw [lgv_sliceEmb, lgv_sliceEmb, h]

variable {P : Set (Fin n₂ → M)}

/-- A coordinate frozen in `P` is frozen in the slice. -/
theorem frozen_of_slice {z : Fin n₁ → M} {r : Fin n₁}
    (h : p r ∈ D.frozen P (D.lgv (sliceEmb p b z))) :
    r ∈ D.frozen (sliceEmb p b ⁻¹' P) (D.lgv z) := by
  intro y hy hyz
  have := h _ hy (lgv_sliceEmb_congr p b hyz)
  rwa [sliceEmb_apply_p, lgv_sliceEmb_p] at this

/-- **For an `RV`-pullback**, a coordinate is frozen in the slice exactly when it is frozen in
`P`. -/
theorem frozen_slice_iff (hP : D.IsRVPullback P) {z : Fin n₁ → M} (hz : sliceEmb p b z ∈ P)
    {r : Fin n₁} :
    r ∈ D.frozen (sliceEmb p b ⁻¹' P) (D.lgv z) ↔ p r ∈ D.frozen P (D.lgv (sliceEmb p b z)) := by
  refine ⟨fun h => ?_, frozen_of_slice p b⟩
  by_contra hn
  simp only [frozen, Set.mem_setOf_eq, not_forall] at hn
  obtain ⟨y, hyP, hyw, hne⟩ := hn
  obtain ⟨F, hF⟩ := hP _ hz
  have hyF : y ∈ D.rvPolydisc (D.lgv (sliceEmb p b z)) F := by
    rw [← hF]; exact ⟨hyP, hyw⟩
  have hzF : sliceEmb p b z ∈ D.rvPolydisc (D.lgv (sliceEmb p b z)) F := by
    rw [← hF]; exact ⟨hz, rfl⟩
  have hrF : p r ∉ F := fun hr => hne (hyF.2 _ hr)
  have hlg : D.lg (y (p r)) = D.lg (z r) := by
    have := congrFun hyw (p r)
    rwa [lgv_sliceEmb_p] at this
  have hz'w : D.lgv (Function.update z r (y (p r))) = D.lgv z := by
    funext s
    by_cases hs : s = r
    · subst hs
      simp only [lgv, Function.update_self, hlg]
    · simp only [lgv, Function.update_of_ne hs]
  have hz'P : sliceEmb p b (Function.update z r (y (p r))) ∈ P := by
    have : sliceEmb p b (Function.update z r (y (p r))) ∈
        D.lgFiber P (D.lgv (sliceEmb p b z)) := by
      rw [hF]
      refine ⟨lgv_sliceEmb_congr p b hz'w, fun j hj => ?_⟩
      have hjr : j ≠ p r := fun h => hrF (h ▸ hj)
      rw [sliceEmb_update, Function.update_of_ne hjr]
      exact hzF.2 j hj
    exact this.1
  have := h _ hz'P hz'w
  rw [Function.update_self] at this
  apply hne
  rw [lgv_sliceEmb_p]
  exact this

/-- The slice of the hull polydisc through a point of the slice. -/
theorem slice_mem_hullPolydisc {z : Fin n₁ → M} (hz : sliceEmb p b z ∈ P) {y : Fin n₁ → M}
    (hy : y ∈ D.hullPolydisc (sliceEmb p b ⁻¹' P) z) :
    sliceEmb p b y ∈ D.hullPolydisc P (sliceEmb p b z) := by
  refine ⟨lgv_sliceEmb_congr p b hy.1, fun j hj => ?_⟩
  by_cases hjr : j ∈ Set.range p
  · obtain ⟨r, rfl⟩ := hjr
    rw [sliceEmb_apply_p, lgv_sliceEmb_p]
    exact hy.2 r (frozen_of_slice p b hj)
  · rw [sliceEmb_eq_off p b y z hjr]
    exact hj _ hz rfl

/-- **For an `RV`-pullback**, the hull polydisc of the slice is the slice of the hull polydisc. -/
theorem hullPolydisc_slice (hP : D.IsRVPullback P) {z : Fin n₁ → M} (hz : sliceEmb p b z ∈ P) :
    D.hullPolydisc (sliceEmb p b ⁻¹' P) z = sliceEmb p b ⁻¹' D.hullPolydisc P (sliceEmb p b z) := by
  ext y
  refine ⟨slice_mem_hullPolydisc (P := P) p b hz, fun hy => ⟨funext fun r => ?_, fun r hr => ?_⟩⟩
  · have := congrFun hy.1 (p r)
    rwa [lgv_sliceEmb_p, lgv_sliceEmb_p] at this
  · have := hy.2 (p r) ((frozen_slice_iff p b hP hz).mp hr)
    rwa [sliceEmb_apply_p, lgv_sliceEmb_p] at this

theorem slice_mem_rvHull {z : Fin n₁ → M} (h : z ∈ D.rvHull (sliceEmb p b ⁻¹' P)) :
    sliceEmb p b z ∈ D.rvHull P := by
  obtain ⟨x, hx, hlg, hfr⟩ := h
  exact hullPolydisc_subset (A := P) hx (slice_mem_hullPolydisc (P := P) p b hx ⟨hlg, hfr⟩)

/-- The map of a component commutes with the slice. -/
theorem compFun_slice {c : SComp M n₂} {r₀ s₀ : Fin n₁} (hr₀ : p r₀ = c.coord)
    (hs₀ : p s₀ = c.slot) (z : Fin n₁ → M) :
    D.compFun c (sliceEmb p b z) = sliceEmb p b (D.compFun (c.slice p b r₀ s₀) z) := by
  unfold compFun
  rw [sliceEmb_update, sliceEmb_update]
  simp only [SComp.slice, Function.comp_apply, ← hr₀, ← hs₀, sliceEmb_apply_p]
  rfl

/-- **A component on an `RV`-pullback restricts to a component on a slice** (geometric
conditions). -/
theorem GeoComp.slice {c : SComp M n₂} (hc : D.GeoComp P c) (hP : D.IsRVPullback P)
    {r₀ s₀ : Fin n₁} (hr₀ : p r₀ = c.coord) (hs₀ : p s₀ = c.slot) :
    D.GeoComp (sliceEmb p b ⁻¹' P) (c.slice p b r₀ s₀) where
  slot_ne := fun h => hc.slot_ne (by rw [← hr₀, ← hs₀]; exact congrArg p h)
  slot_zero := fun z hz => by
    have := hc.slot_zero _ hz
    rwa [← hs₀, sliceEmb_apply_p] at this
  locus_sat := fun z hzL hzH y hy => by
    obtain ⟨x, hx, hlg, hfr⟩ := hzH
    have hιz : sliceEmb p b z ∈ D.rvHull P :=
      hullPolydisc_subset (A := P) hx (slice_mem_hullPolydisc (P := P) p b hx ⟨hlg, hfr⟩)
    have hsub := hc.locus_sat _ hzL hιz
    rw [hullPolydisc_congr _ hlg] at hy
    have h1 := slice_mem_hullPolydisc (P := P) p b hx hy
    rw [← hullPolydisc_congr _ (lgv_sliceEmb_congr p b hlg)] at h1
    exact hsub h1
  not_frozen := fun z hzL hzH hfr => by
    have hιz := slice_mem_rvHull p b hzH
    obtain ⟨x, hx, hlg, -⟩ := hzH
    change r₀ ∈ D.frozen _ (D.lgv z) at hfr
    rw [hlg] at hfr
    have := (frozen_slice_iff p b hP hx).mp hfr
    rw [hr₀, ← lgv_sliceEmb_congr p b hlg] at this
    exact hc.not_frozen _ hzL hιz this
  focus_dep := fun z z' hoff hlg => by
    show c.focus (sliceEmb p b z) = c.focus (sliceEmb p b z')
    refine hc.focus_dep _ _ (fun j hjc hjs => ?_) ?_
    · by_cases hj : j ∈ Set.range p
      · obtain ⟨r, rfl⟩ := hj
        rw [sliceEmb_apply_p, sliceEmb_apply_p]
        exact hoff r (fun h => hjc (by rw [h]; exact hr₀)) (fun h => hjs (by rw [h]; exact hs₀))
      · exact sliceEmb_eq_off p b z z' hj
    · rw [← hr₀, sliceEmb_apply_p, sliceEmb_apply_p]
      exact hlg
  focus_mem := fun z hzL hzH => by
    show D.lg (c.focus (sliceEmb p b z)) = D.lg (z r₀)
    rw [hc.focus_mem _ hzL (slice_mem_rvHull p b hzH), ← hr₀, sliceEmb_apply_p]

end SignedValuedData

namespace TKVFModel

open SignedValuedData

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

variable {D : TKVFModel hT hexp M} {S : Set M}

section SliceComp

variable {n₁ n₂ : ℕ} (p : Fin n₁ ↪ Fin n₂) (b : Fin n₂ → M)

/-- `KΔ` of a polydisc over `S` is contained in `KΔ` of its slice over `S'`, when `S'` contains
`S` and the constants of the slice. -/
theorem KΔof_slice_subset {S' : Set M} (hSS : S ⊆ S') (hb : ∀ j, j ∉ Set.range p → b j ∈ S')
    (z : Fin n₁ → M) : D.KΔof S (D.lgv (sliceEmb p b z)) ⊆ D.KΔof S' (D.lgv z) := by
  have key : ∀ u ∈ S ∪ Set.range (D.lgv (sliceEmb p b z)),
      D.vv u ∈ dclK D (S' ∪ Set.range (D.lgv z)) ∧ D.ac u ∈ dclK D (S' ∪ Set.range (D.lgv z)) := by
    rintro u (hu | ⟨j, rfl⟩)
    · exact ⟨subset_dclK _ (Or.inl ⟨u, Or.inl (hSS hu), rfl⟩),
        subset_dclK _ (Or.inr ⟨u, Or.inl (hSS hu), rfl⟩)⟩
    · by_cases hj : j ∈ Set.range p
      · obtain ⟨r, rfl⟩ := hj
        rw [lgv_sliceEmb_p]
        exact ⟨subset_dclK _ (Or.inl ⟨_, Or.inr ⟨r, rfl⟩, rfl⟩),
          subset_dclK _ (Or.inr ⟨_, Or.inr ⟨r, rfl⟩, rfl⟩)⟩
      · have e : D.lgv (sliceEmb p b z) j = D.lg (b j) := by
          show D.lg (sliceEmb p b z j) = D.lg (b j)
          rw [sliceEmb_apply_of_not_mem p b z hj]
        rw [e, D.vv_lg, D.ac_lg]
        exact ⟨subset_dclK _ (Or.inl ⟨_, Or.inl (hb j hj), rfl⟩),
          subset_dclK _ (Or.inr ⟨_, Or.inl (hb j hj), rfl⟩)⟩
  have hd : dclK D (S ∪ Set.range (D.lgv (sliceEmb p b z))) ⊆
      dclK D (S' ∪ Set.range (D.lgv z)) := by
    refine dclK_le ?_ (expClosed_dclK _)
    rintro _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact (key u hu).1
    · exact (key u hu).2
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact ⟨x, hd hx, y, hd hy, rfl⟩

/-- **A component on an `S`-definable `RV`-pullback restricts to a component on a slice**, over
any base `S'` containing `S` and the constants of the slice. -/
theorem IsComp.slice {S' : Set M} {P : Set (Fin n₂ → M)} {c : SComp M n₂}
    (hc : D.IsComp S P c) (hP : D.IsRVPullback P) {r₀ s₀ : Fin n₁} (hr₀ : p r₀ = c.coord)
    (hs₀ : p s₀ = c.slot) (hSS : S ⊆ S') (hb : ∀ j, j ∉ Set.range p → b j ∈ S') :
    D.IsComp S' (sliceEmb p b ⁻¹' P) (c.slice p b r₀ s₀) where
  toGeoComp := hc.toGeoComp.slice p b hP hr₀ hs₀
  def_locus := by
    let _ := D.toLTKStructure
    exact definable_preimage_sliceEmb p b hc.def_locus hSS hb
  def_focus := by
    have e : {w : Fin (n₁ + 1) → M | w (Fin.last n₁) = (c.slice p b r₀ s₀).focus (Fin.init w)} =
        sliceEmb (snocEmb p) (Fin.snoc b 0) ⁻¹'
          {w | w (Fin.last n₂) = c.focus (Fin.init w)} := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_preimage, sliceEmb_snoc, Fin.snoc_last, Fin.init_snoc]
      rfl
    rw [e]
    let _ := D.toLTKStructure
    exact definable_preimage_sliceEmb _ _ hc.def_focus hSS (snoc_mem_of_not_mem_range p b hb 0)
  local_def := fun z hzL hzH => by
    have hιz := slice_mem_rvHull p b hzH
    obtain ⟨x, hx, hlg, -⟩ := hzH
    obtain ⟨μ, h1, h2, h3, h4⟩ := hc.local_def _ hzL hιz
    have hX : D.hullPolydisc (sliceEmb p b ⁻¹' P) z =
        sliceEmb p b ⁻¹' D.hullPolydisc P (sliceEmb p b z) := by
      rw [hullPolydisc_congr _ hlg, hullPolydisc_slice p b hP hx,
        hullPolydisc_congr _ (lgv_sliceEmb_congr p b hlg)]
    refine ⟨μ ∘ sliceEmb p b, fun y hy => ?_, fun y hy => ?_, fun y hy y' hy' hoff => ?_, ?_⟩
    · have hy1 := hy.1
      rw [hX] at hy1
      exact h1 _ ⟨hy1, hy.2⟩
    · rw [hX] at hy
      show D.lg (μ (sliceEmb p b y)) = D.lg (y r₀)
      rw [h2 _ hy, ← hr₀, sliceEmb_apply_p]
    · rw [hX] at hy hy'
      show μ (sliceEmb p b y) = μ (sliceEmb p b y')
      refine h3 _ hy _ hy' fun j hj => ?_
      by_cases hjr : j ∈ Set.range p
      · obtain ⟨r, rfl⟩ := hjr
        rw [sliceEmb_apply_p, sliceEmb_apply_p]
        exact hoff r fun h => hj (by rw [h]; exact hr₀)
      · exact sliceEmb_eq_off p b y y' hjr
    · have e : {w : Fin (n₁ + 1) → M | Fin.init w ∈ D.hullPolydisc (sliceEmb p b ⁻¹' P) z ∧
            w (Fin.last n₁) = (μ ∘ sliceEmb p b) (Fin.init w)} =
          sliceEmb (snocEmb p) (Fin.snoc b 0) ⁻¹' {w | Fin.init w ∈
            D.hullPolydisc P (sliceEmb p b z) ∧ w (Fin.last n₂) = μ (Fin.init w)} := by
        ext w
        simp only [Set.mem_setOf_eq, Set.mem_preimage, sliceEmb_snoc, Fin.snoc_last,
          Fin.init_snoc, hX, Function.comp_apply]
      rw [e]
      let _ := convexStructure D.valuationSubring L
      exact definable_preimage_sliceEmb _ _ h4
        (Set.union_subset_union hSS (KΔof_slice_subset p b hSS hb z))
        fun j hj => Or.inl (snoc_mem_of_not_mem_range p b hb 0 j hj)

end SliceComp

/-! ### The fiber chart as a slice -/

section Chart

variable {N k : ℕ}

/-- The positions read by `vfChart`: `0 ↦ i`, `u ↦ k + u` for `u ≥ 1`. -/
def chartPos (hk : k + 1 ≤ N) (i : Fin (k + 1)) (u : Fin (1 + (N - (k + 1)))) : Fin N :=
  if u.val = 0 then Fin.castLE hk i else ⟨k + u.val, by have := u.isLt; omega⟩

theorem chartPos_val (hk : k + 1 ≤ N) (i : Fin (k + 1)) (u : Fin (1 + (N - (k + 1)))) :
    (chartPos hk i u).val = if u.val = 0 then i.val else k + u.val := by
  unfold chartPos
  split_ifs <;> rfl

theorem vfChart_eq_comp (hk : k + 1 ≤ N) (i : Fin (k + 1)) (x : Fin N → M) :
    vfChart hk i x = x ∘ chartPos hk i := by
  funext u
  refine Fin.addCases (fun v => ?_) (fun t => ?_) u
  · have hv : v = 0 := Subsingleton.elim _ _
    subst hv
    simp only [vfChart, Fin.append_left, Function.comp_apply]
    congr 1
  · simp only [vfChart, Fin.append_right, Function.comp_apply]
    congr 1
    ext
    rw [chartPos_val]
    simp only [Fin.val_natAdd]
    rw [if_neg (by omega)]
    omega

theorem chartPos_injective (hk : k + 1 ≤ N) (i : Fin (k + 1)) :
    Function.Injective (chartPos hk i) := by
  intro u v h
  have h' := congrArg Fin.val h
  rw [chartPos_val, chartPos_val] at h'
  have := i.isLt
  ext
  split_ifs at h' <;> omega

/-- The fiber chart as an embedding into the padded coordinates. -/
def chartEmb (hk : k + 1 ≤ N) (i : Fin (k + 1)) : Fin (1 + (N - (k + 1)) + 1) ↪ Fin (N + 1) :=
  ⟨chartPos (Nat.le_succ_of_le hk) i ∘ Fin.cast (by omega),
    (chartPos_injective _ i).comp (Fin.cast_injective _)⟩

theorem chartEmb_val (hk : k + 1 ≤ N) (i : Fin (k + 1)) (u : Fin (1 + (N - (k + 1)) + 1)) :
    (chartEmb hk i u).val = if u.val = 0 then i.val else k + u.val := by
  show (chartPos _ i _).val = _
  rw [chartPos_val]
  rfl

theorem chartEmb_zero (hk : k + 1 ≤ N) (i : Fin (k + 1)) :
    chartEmb hk i 0 = (Fin.castLE hk i).castSucc := by
  ext
  rw [chartEmb_val]
  simp

theorem chartEmb_last (hk : k + 1 ≤ N) (i : Fin (k + 1)) :
    chartEmb hk i (Fin.last _) = Fin.last N := by
  ext
  rw [chartEmb_val]
  simp only [Fin.val_last]
  rw [if_neg (by omega)]
  omega

theorem chartEmb_castSucc (hk : k + 1 ≤ N) (i : Fin (k + 1)) (u : Fin (1 + (N - (k + 1)))) :
    chartEmb hk i u.castSucc = (chartPos hk i u).castSucc := by
  ext
  rw [chartEmb_val]
  simp only [Fin.val_castSucc]
  rw [chartPos_val]

theorem castSucc_succAbove_not_mem (hk : k + 1 ≤ N) (i : Fin (k + 1)) (r : Fin k) :
    (Fin.castLE hk (i.succAbove r)).castSucc ∉ Set.range (chartEmb hk i) := by
  rintro ⟨u, hu⟩
  have h := congrArg Fin.val hu
  rw [chartEmb_val] at h
  simp only [Fin.val_castSucc, Fin.val_castLE] at h
  have := (i.succAbove r).isLt
  split_ifs at h with hu0
  · exact Fin.succAbove_ne i r (Fin.ext h.symm)
  · omega

theorem exists_of_not_mem_range_chartEmb (hk : k + 1 ≤ N) (i : Fin (k + 1)) {j : Fin (N + 1)}
    (hj : j ∉ Set.range (chartEmb hk i)) :
    ∃ r : Fin k, j = (Fin.castLE hk (i.succAbove r)).castSucc := by
  have hjN := j.isLt
  have hi := i.isLt
  by_cases hji : j.val = i.val
  · exact absurd ⟨0, by rw [chartEmb_zero]; ext; simp [hji]⟩ hj
  by_cases hjk : k + 1 ≤ j.val
  · refine absurd ⟨⟨j.val - k, by omega⟩, ?_⟩ hj
    ext
    rw [chartEmb_val]
    simp only
    rw [if_neg (by omega)]
    omega
  · have hne : (⟨j.val, by omega⟩ : Fin (k + 1)) ≠ i := fun h => hji (congrArg Fin.val h)
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne
    exact ⟨r, by ext; simp [hr]⟩

theorem padPt_one_castSucc (x : Fin N → M) (j : Fin N) : padPt 1 x j.castSucc = x j := by
  show Fin.append x 0 (Fin.castAdd 1 j) = x j
  rw [Fin.append_left]

theorem padPt_one_last (x : Fin N → M) : padPt 1 x (Fin.last N) = 0 := by
  show Fin.append x 0 (Fin.natAdd N (0 : Fin 1)) = 0
  rw [Fin.append_right]
  rfl

theorem padPt_one_of_lt (x : Fin N → M) (j : Fin (N + 1)) (h : j.val < N) :
    padPt 1 x j = x ⟨j.val, h⟩ := by
  obtain ⟨j, hj⟩ := j
  exact padPt_one_castSucc x ⟨j, h⟩

theorem padPt_vfChart (hk : k + 1 ≤ N) (i : Fin (k + 1)) (x : Fin N → M) :
    padPt 1 (vfChart hk i x) = padPt 1 x ∘ chartEmb hk i := by
  funext u
  induction u using Fin.lastCases with
  | last => rw [Function.comp_apply, chartEmb_last, padPt_one_last, padPt_one_last]
  | cast u =>
    rw [Function.comp_apply, chartEmb_castSucc, padPt_one_castSucc, padPt_one_castSucc,
      vfChart_eq_comp]
    rfl

theorem vfChart_succ (hk : k + 1 ≤ N) (hk' : k + 1 ≤ N + 1) (i : Fin (k + 1))
    (y : Fin (N + 1) → M) :
    vfChart hk' i y = fun t => y (chartEmb hk i (Fin.cast (by omega) t)) := by
  rw [vfChart_eq_comp]
  funext t
  simp only [Function.comp_apply, chartEmb, Function.Embedding.coeFn_mk, Fin.cast_cast,
    Fin.cast_eq_self]

end Chart

/-! ### Example 4.16 -/

/-- **Example 4.16, for `RV`-pullbacks**, as the paper states it since its correction of
30 November 2026 (for an arbitrary definable `A` it fails; see the module docstring). A special bijection `T` of length `1` on an
`S`-definable `RV`-pullback `A ⊆ VF^(k+1) × KΔ^(N − k − 1)`, targeting the `VF`-coordinate `i`, is
relatively special in the `(i, i)`-coordinate. `T` is the component `c`, valid over `S` on
`A × {0}`, with slot the appended coordinate. -/
theorem example_4_16 {N k : ℕ} (hk : k + 1 ≤ N) (hk' : k + 1 ≤ N + 1) {A : Set (Fin N → M)}
    (hA : D.TKDef S A) (htail : D.KDTail k A) (hpb : D.IsRVPullback A) (i : Fin (k + 1))
    {c : SComp M (N + 1)} (hc : D.IsComp S (padTo 1 A) c)
    (hcoord : c.coord = (Fin.castLE hk i).castSucc) (hslot : c.slot = Fin.last N) :
    D.RelSpecial S hk hk' A ((D.compFun c ∘ padPt 1) '' A) i i (D.compFun c ∘ padPt 1) := by
  have hi := i.isLt
  have hinj : Set.InjOn (D.compFun c ∘ padPt 1) A := fun x hx y hy h => by
    have := hc.toGeoComp.injOn ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ h
    simpa using congrArg (unpad 1) this
  refine ⟨⟨subset_rfl, subset_rfl, htail, ?_, hA, hA,
    (tkFunV_padPt 1).comp (tkFunV_compFun hc.def_locus hc.tkFun1_focus), hinj.bijOn_image, rfl,
    fun x hx => absurd hx.1 hx.2, ?_⟩, ?_⟩
  · -- the image is in `VF^(k+1) × KΔ^(N − k)`
    rintro _ ⟨x, hx, rfl⟩ l hl
    show D.compFun c (padPt 1 x) l ∈ D.KΔ
    by_cases hls : l = c.slot
    · rw [hls, compFun_slot]
      exact D.lg_mem_KΔ _
    · have hlc : l ≠ c.coord := by
        rw [hcoord]
        intro h
        rw [h] at hl
        simp only [Fin.val_castSucc, Fin.val_castLE] at hl
        omega
      rw [compFun_of_ne c _ hlc hls]
      have hlN : l.val < N := by
        rw [hslot] at hls
        have := l.isLt
        have : l.val ≠ N := fun h => hls (Fin.ext h)
        omega
      rw [padPt_one_of_lt x l hlN]
      exact htail x hx _ hl
  · -- relatively unary: the other `VF`-coordinates are kept
    intro x hx
    funext r
    have hr := (i.succAbove r).isLt
    have hne1 : Fin.castLE hk' (i.succAbove r) ≠ c.coord := by
      rw [hcoord]
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castLE, Fin.val_castSucc] at this
      exact Fin.succAbove_ne i r (Fin.ext this)
    have hne2 : Fin.castLE hk' (i.succAbove r) ≠ c.slot := by
      rw [hslot]
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castLE, Fin.val_last] at this
      omega
    show D.compFun c (padPt 1 x) (Fin.castLE hk' (i.succAbove r)) = x (Fin.castLE hk (i.succAbove r))
    rw [compFun_of_ne c _ hne1 hne2,
      padPt_one_of_lt x _ (by simp only [Fin.val_castLE]; omega)]
    rfl
  · -- relatively special: on each fiber, the slice of `c`
    rintro a ⟨x₀, hx₀, rfl⟩
    set p := chartEmb hk i with hp
    set S' := tkClosure D (S ∪ Set.range (prOther hk i x₀))
    have hb : ∀ j, j ∉ Set.range p → padPt 1 x₀ j ∈ S' := fun j hj => by
      obtain ⟨r, rfl⟩ := exists_of_not_mem_range_chartEmb hk i hj
      rw [padPt_one_castSucc]
      exact subset_tkClosure _ (Or.inr ⟨r, rfl⟩)
    have hfib : ∀ y : Fin N → M, prOther hk i y = prOther hk i x₀ ↔
        ∀ j, j ∉ Set.range p → padPt 1 y j = padPt 1 x₀ j := by
      intro y
      constructor
      · intro h j hj
        obtain ⟨r, rfl⟩ := exists_of_not_mem_range_chartEmb hk i hj
        rw [padPt_one_castSucc, padPt_one_castSucc]
        exact congrFun h r
      · intro h
        funext r
        have := h _ (castSucc_succAbove_not_mem hk i r)
        rwa [padPt_one_castSucc, padPt_one_castSucc] at this
    have hι : ∀ x ∈ vfFiber hk i A (prOther hk i x₀),
        sliceEmb p (padPt 1 x₀) (padPt 1 (vfChart hk i x)) = padPt 1 x := by
      intro x hx
      rw [padPt_vfChart]
      exact sliceEmb_comp_eq p _ ((hfib x).mp hx.2)
    have hset : padTo 1 (vfChart hk i '' vfFiber hk i A (prOther hk i x₀)) =
        sliceEmb p (padPt 1 x₀) ⁻¹' padTo 1 A := by
      ext z
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        show sliceEmb p (padPt 1 x₀) (padPt 1 (vfChart hk i x)) ∈ padTo 1 A
        rw [hι x hx]
        exact ⟨x, hx.1, rfl⟩
      · rintro ⟨y, hy, hyz⟩
        have hy' : prOther hk i y = prOther hk i x₀ := (hfib y).mpr fun j hj => by
          rw [hyz, sliceEmb_apply_of_not_mem p _ z hj]
        refine ⟨vfChart hk i y, ⟨y, ⟨hy, hy'⟩, rfl⟩, ?_⟩
        rw [padPt_vfChart, hyz, sliceEmb_comp]
    have hr₀ : p 0 = c.coord := by rw [hp, chartEmb_zero, hcoord]
    have hs₀ : p (Fin.last _) = c.slot := by rw [hp, chartEmb_last, hslot]
    refine ⟨[c.slice p (padPt 1 x₀) 0 (Fin.last _)], ?_, fun x hx => ?_⟩
    · rw [hset]
      exact ⟨hc.slice p _ (isRVPullback_padTo hpb 1) hr₀ hs₀
        (fun s hs => subset_tkClosure _ (Or.inl hs)) hb, trivial⟩
    · funext t
      rw [chainFun_cons, chainFun_nil, vfChart_succ hk hk' i, Function.comp_apply]
      have := compFun_slice (D := D.toSignedValuedData) p (padPt 1 x₀) hr₀ hs₀
        (padPt 1 (vfChart hk i x))
      rw [hι x hx] at this
      rw [this]
      beta_reduce
      rw [← hp, sliceEmb_apply_p]

end TKVFModel

end PseudoExp.Section2
