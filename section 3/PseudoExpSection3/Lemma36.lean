module

public import PseudoExpSection3.Special

/-!
# Lemma 3.6: comparing two special bijections on an `RV`-disc

Let `T`, `R` be special bijections on an `RV`-disc `𝔭 ⊆ VF`. Let `R_i` be the components of `R`,
`R̂_i = R_i ∘ ⋯ ∘ R_1` with `R̂_0 = id`, `λ_i` the focus map of `R_i`, and `A_i ⊆ 𝔭` the image of
the graph of `λ_i` under `R̂_{i-1}⁻¹`. If `T(𝔭) ∖ T(A_i)` is an `RV`-pullback for every `i`, then
`R ∘ T⁻¹` is `rv`-contractible.

The statement is purely geometric: only the conditions `GeoValid` of Definition 3.2 are used.

* The disc is `disc w = {a | lg a = w}` with `w ∈ KΔ`. The paper's `RV`-disc is the case `w ≠ 0`;
  `lemma_3_6` does not assume it (for `w = 0` the disc is the point `0`, and the statement holds
  trivially). A special bijection on it works in
  the ambient arity `N + 1`, on `padSet k w = {(a, k) | a ∈ disc w}`: coordinate `0` is the
  `VF`-coordinate, the others are constant `KΔ`-coordinates `k` (slots, `k = 0`, in the paper's
  statement; further constant `KΔ`-coordinates are allowed, as the proof of Theorem 3.8 uses).
* `focusPts R j` is `A_{j+1}` of the paper (indices from `0`): the points `a` of the disc such that
  `R̂_j(a)` lies in the locus of the `(j+1)`-st component and on the graph of its focus.

The proof is the paper's (with the corrected indices). It is organized as an induction on `j`:
on each set `Z = T⁻¹(𝔮)`, `𝔮` an `RV`-polydisc of `T(𝔭)`, the map `lg ∘ R̂_j` is constant.

* With only one `VF`-coordinate, every other coordinate is a `KΔ`-coordinate, frozen in every
  polydisc (`OneVF`). On a fiber, a component is therefore a translation of coordinate `0` by a
  constant (`GeoComp.translate`), and so is a chain (`GeoValid.translate`).
* `Z` is a point or an open disc (`preimage_fiber_cases`).
* If `lg ∘ R̂_{j+1}` were not constant on `Z`, the focus point of the `(j+1)`-st component would
  lie in the disc `(R̂_j ∘ T⁻¹)(𝔮)`, since `rv` is constant on `𝔞 - c` for `c ∉ 𝔞`. The paper then
  argues with the dimension of `T(A_{j+1})`. Here `T(A_{j+1}) ∩ 𝔮` is a single point, because the
  focus is constant on the polydisc and `R̂_j` is a translation on `Z`. An `RV`-disc minus one point
  is neither the disc, nor a point, nor empty, which contradicts the hypothesis.
-/

public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] {D : SignedValuedData M}
  {N : ℕ}

/-! ### One `VF`-coordinate -/

variable (D) in
/-- All coordinates other than `0` are `KΔ`-coordinates: each is equal to its `lg`. -/
@[expose] def OneVF (A : Set (Fin (N + 1) → M)) : Prop :=
  ∀ x ∈ A, ∀ j : Fin (N + 1), j ≠ 0 → x j = D.lg (x j)

section OneVF

variable {A : Set (Fin (N + 1) → M)} {c : SComp M (N + 1)}

theorem OneVF.eq_of_lgv_eq (hA : D.OneVF A) {x y : Fin (N + 1) → M} (hx : x ∈ A) (hy : y ∈ A)
    (h : D.lgv x = D.lgv y) {j : Fin (N + 1)} (hj : j ≠ 0) : x j = y j := by
  rw [hA x hx j hj, hA y hy j hj]
  exact congrFun h j

theorem GeoComp.coord_eq_zero (hc : D.GeoComp A c) (hA : D.OneVF A) {z : Fin (N + 1) → M}
    (hz : z ∈ c.locus) (hzA : z ∈ A) : c.coord = 0 := by
  by_contra h
  apply hc.not_frozen z hz (D.subset_rvHull A hzA)
  intro y hy hyz
  rw [hA y hy c.coord h]
  exact congrFun hyz c.coord

theorem GeoComp.not_mem_locus (hc : D.GeoComp A c) (hA : D.OneVF A) (h : c.coord ≠ 0)
    {z : Fin (N + 1) → M} (hzA : z ∈ A) : z ∉ c.locus := fun hz => h (hc.coord_eq_zero hA hz hzA)

theorem GeoComp.oneVF_image (hc : D.GeoComp A c) (hA : D.OneVF A) :
    D.OneVF (D.compFun c '' A) := by
  rintro _ ⟨z, hz, rfl⟩ j hj
  by_cases hjs : j = c.slot
  · subst hjs
    rw [compFun_slot, lg_lg]
  by_cases hjc : j = c.coord
  · subst hjc
    rw [compFun_coord_of_not_mem c hc.slot_ne (hc.not_mem_locus hA hj hz)]
    exact hA z hz _ hj
  · rw [compFun_of_ne c z hjc hjs]
    exact hA z hz j hj

/-- On a fiber, a component translates coordinate `0` by a constant and fixes the others. -/
theorem GeoComp.translate (hc : D.GeoComp A c) (hA : D.OneVF A) {x y : Fin (N + 1) → M}
    (hx : x ∈ A) (hy : y ∈ A) (h : D.lgv x = D.lgv y) :
    D.compFun c x 0 - D.compFun c y 0 = x 0 - y 0 ∧
      ∀ j, j ≠ 0 → D.compFun c x j = D.compFun c y j := by
  have e : ∀ j, j ≠ 0 → x j = y j := fun j hj => hA.eq_of_lgv_eq hx hy h hj
  have hlc : D.lg (x c.coord) = D.lg (y c.coord) := congrFun h c.coord
  have hloc : x ∈ c.locus ↔ y ∈ c.locus :=
    ⟨fun h' => hc.mem_locus_of_lgv_eq h' (D.subset_rvHull A hx) (D.subset_rvHull A hy) h.symm,
      fun h' => hc.mem_locus_of_lgv_eq h' (D.subset_rvHull A hy) (D.subset_rvHull A hx) h⟩
  by_cases hs0 : c.slot = 0
  · have hc0 : c.coord ≠ 0 := fun h' => hc.slot_ne (hs0.trans h'.symm)
    have hx0 : x 0 = 0 := hs0 ▸ hc.slot_zero x hx
    have hy0 : y 0 = 0 := hs0 ▸ hc.slot_zero y hy
    refine ⟨?_, fun j hj => ?_⟩
    · rw [← hs0, compFun_slot, compFun_slot, hlc, hs0, hx0, hy0, sub_self, sub_self]
    · by_cases hjc : j = c.coord
      · subst hjc
        rw [compFun_coord_of_not_mem c hc.slot_ne (hc.not_mem_locus hA hc0 hx),
          compFun_coord_of_not_mem c hc.slot_ne (hc.not_mem_locus hA hc0 hy), e _ hj]
      · have hjs : j ≠ c.slot := fun h' => hj (h'.trans hs0)
        rw [compFun_of_ne c x hjc hjs, compFun_of_ne c y hjc hjs, e j hj]
  by_cases hc0 : c.coord = 0
  · have hfoc : c.focus x = c.focus y :=
      hc.focus_dep x y (fun j hj _ => e j (hc0 ▸ hj)) hlc
    refine ⟨?_, fun j hj => ?_⟩
    · rw [← hc0, compFun_coord c hc.slot_ne, compFun_coord c hc.slot_ne]
      by_cases hxl : x ∈ c.locus
      · simp only [hxl, hloc.mp hxl, ↓reduceIte, hfoc]; ring
      · have hyl : y ∉ c.locus := fun h' => hxl (hloc.mpr h')
        simp only [hxl, hyl, ↓reduceIte]
    · by_cases hjs : j = c.slot
      · subst hjs; rw [compFun_slot, compFun_slot, hlc]
      · have hjc : j ≠ c.coord := fun h' => hj (h'.trans hc0)
        rw [compFun_of_ne c x hjc hjs, compFun_of_ne c y hjc hjs, e j hj]
  · refine ⟨?_, fun j hj => ?_⟩
    · rw [compFun_of_ne c x (Ne.symm hc0) (Ne.symm hs0),
        compFun_of_ne c y (Ne.symm hc0) (Ne.symm hs0)]
    · by_cases hjs : j = c.slot
      · subst hjs; rw [compFun_slot, compFun_slot, hlc]
      by_cases hjc : j = c.coord
      · subst hjc
        rw [compFun_coord_of_not_mem c hc.slot_ne (hc.not_mem_locus hA hc0 hx),
          compFun_coord_of_not_mem c hc.slot_ne (hc.not_mem_locus hA hc0 hy), e _ hj]
      · rw [compFun_of_ne c x hjc hjs, compFun_of_ne c y hjc hjs, e j hj]

end OneVF

section Chains

theorem GeoValid.oneVF_image {A : Set (Fin (N + 1) → M)} {cs : List (SComp M (N + 1))}
    (h : D.GeoValid A cs) (hA : D.OneVF A) : D.OneVF (D.chainFun cs '' A) := by
  induction cs generalizing A with
  | nil => rwa [image_chainFun_nil]
  | cons c cs ih =>
    rw [image_chainFun_cons]
    exact ih h.2 (h.1.oneVF_image hA)

/-- On the preimage of a fiber, a chain translates coordinate `0` by a constant and fixes the
others. -/
theorem GeoValid.translate {A : Set (Fin (N + 1) → M)} {cs : List (SComp M (N + 1))}
    (h : D.GeoValid A cs) (hA : D.OneVF A) {x y : Fin (N + 1) → M} (hx : x ∈ A) (hy : y ∈ A)
    (he : D.lgv (D.chainFun cs x) = D.lgv (D.chainFun cs y)) :
    D.chainFun cs x 0 - D.chainFun cs y 0 = x 0 - y 0 ∧
      ∀ j, j ≠ 0 → D.chainFun cs x j = D.chainFun cs y j := by
  induction cs generalizing A x y with
  | nil => exact ⟨rfl, fun j _ => (hA.eq_of_lgv_eq hx hy he (by assumption))⟩
  | cons c cs ih =>
    obtain ⟨hc, hcs⟩ := h
    have hx' := Set.mem_image_of_mem (D.compFun c) hx
    have hy' := Set.mem_image_of_mem (D.compFun c) hy
    have hl1 : D.lgv (D.compFun c x) = D.lgv (D.compFun c y) :=
      hcs.lgv_eq_of_lgv_eq hx' hy' he
    have hl0 : D.lgv x = D.lgv y := hc.lgv_eq_of_lgv_compFun_eq hx hy hl1
    obtain ⟨h0, hj⟩ := hc.translate hA hx hy hl0
    obtain ⟨h0', hj'⟩ := ih hcs (hc.oneVF_image hA) hx' hy' he
    exact ⟨h0'.trans h0, hj'⟩

end Chains

/-! ### The disc and its padding -/

variable (D) in
/-- The `RV`-disc `{a | lg a = w}`. -/
@[expose] def disc (w : M) : Set M := {a | D.lg a = w}

/-- A point of `VF`, followed by the constant coordinates `k` (zero slots, or further
`KΔ`-coordinates). -/
@[expose] def pad (k : Fin N → M) (a : M) : Fin (N + 1) → M := Fin.cons a k

variable (D) in
/-- The disc, followed by the constant coordinates `k`. -/
@[expose] def padSet (k : Fin N → M) (w : M) : Set (Fin (N + 1) → M) := pad k '' D.disc w

@[simp] theorem pad_zero (k : Fin N → M) (a : M) : pad k a 0 = a := rfl

theorem pad_of_ne (k : Fin N → M) (a : M) {j : Fin (N + 1)} (hj : j ≠ 0) :
    pad k a j = k (j.pred hj) := by
  obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
  simp [pad]

theorem pad_injective (k : Fin N → M) : Function.Injective (pad k : M → Fin (N + 1) → M) :=
  fun a b h => by simpa using congrFun h 0

theorem oneVF_padSet {k : Fin N → M} (hk : ∀ j, D.lg (k j) = k j) (w : M) :
    D.OneVF (D.padSet k w) := by
  rintro _ ⟨a, -, rfl⟩ j hj
  rw [pad_of_ne k a hj, hk]

theorem isRVPullback_padSet {k : Fin N → M} (hk : ∀ j, D.lg (k j) = k j) {w : M}
    (_hw : w ∈ D.KΔ) : D.IsRVPullback (D.padSet k w) := by
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨{j | j ≠ 0}, ?_⟩
  ext z
  constructor
  · rintro ⟨⟨a', ha', rfl⟩, hz⟩
    refine ⟨hz, fun j hj => ?_⟩
    rw [pad_of_ne k a' hj]
    show k (j.pred hj) = D.lg (pad k a j)
    rw [pad_of_ne k a hj, hk]
  · rintro ⟨hz, hfr⟩
    have hz0 : ∀ j (hj : j ≠ 0), z j = k (j.pred hj) := fun j hj => by
      rw [hfr j hj]; show D.lg (pad k a j) = _; rw [pad_of_ne k a hj, hk]
    have hzpad : z = pad k (z 0) := by
      funext j
      by_cases hj : j = 0
      · subst hj; rfl
      · rw [hz0 j hj, pad_of_ne _ _ hj]
    refine ⟨⟨z 0, ?_, hzpad.symm⟩, hz⟩
    show D.lg (z 0) = w
    have := congrFun hz 0
    simp only [lgv, pad_zero] at this
    rw [this]
    exact ha

/-! ### Prefixes of a chain -/

theorem chainFun_take_succ (cs : List (SComp M N)) {j : ℕ} (h : j < cs.length)
    (x : Fin N → M) : D.chainFun (cs.take (j + 1)) x = D.compFun cs[j] (D.chainFun (cs.take j) x) := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, chainFun_append]
  rfl

theorem GeoValid.take {A : Set (Fin N → M)} {cs : List (SComp M N)} (h : D.GeoValid A cs)
    (j : ℕ) : D.GeoValid A (cs.take j) := by
  rw [← List.take_append_drop j cs, geoValid_append] at h
  exact h.1

theorem GeoValid.getElem {A : Set (Fin N → M)} {cs : List (SComp M N)} (h : D.GeoValid A cs)
    {j : ℕ} (hj : j < cs.length) : D.GeoComp (D.chainFun (cs.take j) '' A) cs[j] := by
  have h1 := h.take (j + 1)
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, geoValid_append] at h1
  exact h1.2.1

/-! ### The preimage of a fiber -/

variable (D) in
/-- `A_{j+1}` of the paper: the points of the disc that `R̂_j` sends onto the graph of the focus of
the `(j+1)`-st component, inside its locus. -/
@[expose] def focusPts (k : Fin N → M) (w : M) (Rc : List (SComp M (N + 1))) (j : ℕ) :
    Set M :=
  {a | a ∈ D.disc w ∧ ∃ h : j < Rc.length,
    D.chainFun (Rc.take j) (pad k a) ∈ Rc[j].locus ∧
    D.chainFun (Rc.take j) (pad k a) Rc[j].coord = Rc[j].focus (D.chainFun (Rc.take j) (pad k a))}

/-- The points of the disc that `T` sends into one `RV`-polydisc of `T(𝔭)` form a point or an open
disc. -/
theorem preimage_fiber_cases {k : Fin N → M} (hk : ∀ j, D.lg (k j) = k j) {w : M}
    (hw : w ∈ D.KΔ) {Tc : List (SComp M (N + 1))}
    (hT : D.GeoValid (D.padSet k w) Tc) {a₀ : M} (ha₀ : a₀ ∈ D.disc w) :
    (∀ a ∈ D.disc w, D.lgv (D.chainFun Tc (pad k a)) = D.lgv (D.chainFun Tc (pad k a₀)) →
      a = a₀) ∨
    ∃ c v : M, v ≠ 0 ∧ ∀ a, (a ∈ D.disc w ∧
      D.lgv (D.chainFun Tc (pad k a)) = D.lgv (D.chainFun Tc (pad k a₀))) ↔
        |D.vv (a - c)| < |D.vv v| := by
  classical
  set B := D.padSet k w
  set I := D.chainFun Tc '' B
  have hBpb := isRVPullback_padSet (D := D) hk hw
  have hIpb : D.IsRVPullback I := hT.isRVPullback_image hBpb
  have hIone : D.OneVF I := hT.oneVF_image (oneVF_padSet hk w)
  have hpadB : ∀ a ∈ D.disc w, pad k a ∈ B := fun a ha => ⟨a, ha, rfl⟩
  set y₀ := D.chainFun Tc (pad k a₀)
  have hy₀ : y₀ ∈ I := ⟨_, hpadB a₀ ha₀, rfl⟩
  have hfib := hIpb.lgFiber_eq hy₀
  by_cases h0 : (0 : Fin (N + 1)) ∈ D.frozen I (D.lgv y₀)
  · left
    intro a ha he
    have hya : D.chainFun Tc (pad k a) ∈ I := ⟨_, hpadB a ha, rfl⟩
    have h1 : D.chainFun Tc (pad k a) 0 = D.lgv y₀ 0 := h0 _ hya he
    have h2 : D.chainFun Tc (pad k a₀) 0 = D.lgv y₀ 0 := h0 _ hy₀ rfl
    obtain ⟨ht, -⟩ := hT.translate (oneVF_padSet hk w) (hpadB a ha) (hpadB a₀ ha₀) he
    simp only [pad_zero] at ht
    rw [h1, h2, sub_self] at ht
    linarith
  · right
    set v := D.lgv y₀ 0 with hv
    have hvK : v ∈ D.KΔ := D.lg_mem_KΔ _
    have hv0 : v ≠ 0 := by
      intro hv0
      apply h0
      intro z _ hz
      have : D.lg (z 0) = 0 := (congrFun hz 0).trans hv0
      rw [D.lg_eq_zero_iff.mp this, ← hv, hv0]
    set κ := a₀ - y₀ 0
    refine ⟨v + κ, v, hv0, fun a => ?_⟩
    have key : ∀ u : M, D.lg u = v ↔ |D.vv (u - v)| < |D.vv v| := fun u => by
      rw [← D.lg_eq_lg_iff hv0, D.lg_of_mem_KΔ hvK]
    constructor
    · rintro ⟨ha, he⟩
      obtain ⟨ht, -⟩ := hT.translate (oneVF_padSet hk w) (hpadB a ha) (hpadB a₀ ha₀) he
      simp only [pad_zero] at ht
      have hl : D.lg (D.chainFun Tc (pad k a) 0) = v := congrFun he 0
      have := (key _).mp hl
      have e : D.chainFun Tc (pad k a) 0 - v = a - (v + κ) := by
        simp only [κ]; linarith
      rwa [e] at this
    · intro ha
      set u := a - κ
      have hu : D.lg u = v := (key u).mpr (by
        have e : u - v = a - (v + κ) := by simp only [u]; ring
        rwa [e])
      set z := Function.update y₀ 0 u
      have hz : z ∈ D.lgFiber I (D.lgv y₀) := by
        rw [hfib]
        refine ⟨?_, fun j hj => ?_⟩
        · funext j
          by_cases hj : j = 0
          · subst hj; simp only [lgv, z, Function.update_self]; exact hu
          · simp only [lgv, z, Function.update_of_ne hj]
        · have hj0 : j ≠ 0 := fun e => h0 (e ▸ hj)
          simp only [z, Function.update_of_ne hj0]
          exact hj y₀ hy₀ rfl
      obtain ⟨⟨_, ⟨a', ha', rfl⟩, hza'⟩, hzl⟩ := hz
      have he' : D.lgv (D.chainFun Tc (pad k a')) = D.lgv y₀ := by rw [hza']; exact hzl
      obtain ⟨ht, -⟩ := hT.translate (oneVF_padSet hk w) (hpadB a' ha') (hpadB a₀ ha₀) he'
      simp only [pad_zero, hza', z, Function.update_self] at ht
      have : a' = a := by simp only [u, κ] at ht; linarith
      exact ⟨this ▸ ha', this ▸ he'⟩

/-- An open disc of positive radius has three distinct points. -/
theorem exists_three_of_disc {c v : M} (hv0 : v ≠ 0) :
    ∃ p₁ p₂ p₃ : M, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
      |D.vv (p₁ - c)| < |D.vv v| ∧ |D.vv (p₂ - c)| < |D.vv v| ∧ |D.vv (p₃ - c)| < |D.vv v| := by
  obtain ⟨m, hm0, hm1⟩ := D.exists_abs_vv_ne_one
  obtain ⟨e, he0, he⟩ : ∃ e : M, e ≠ 0 ∧ |D.vv e| < 1 := by
    rcases lt_or_gt_of_ne hm1 with h | h
    · exact ⟨m, hm0, h⟩
    · refine ⟨m⁻¹, inv_ne_zero hm0, ?_⟩
      rw [D.vv_inv hm0, abs_inv]
      exact inv_lt_one_of_one_lt₀ h
  have hvv : 0 < |D.vv v| := abs_pos.mpr (D.vv_ne_zero v hv0)
  have hk : ∀ k : ℕ, k ≠ 0 → |D.vv (v * e * k)| < |D.vv v| := by
    intro k hk
    have hkK : (k : M) ∈ D.K := natCast_mem D.K k
    have hk0 : (k : M) ≠ 0 := Nat.cast_ne_zero.mpr hk
    rw [D.abs_vv_mul, D.abs_vv_mul, D.abs_vv_of_mem hkK hk0, mul_one]
    calc |D.vv v| * |D.vv e| < |D.vv v| * 1 := by
          exact mul_lt_mul_of_pos_left he hvv
      _ = |D.vv v| := mul_one _
  have hve : v * e ≠ 0 := mul_ne_zero hv0 he0
  refine ⟨c + v * e * 1, c + v * e * 2, c + v * e * 3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; apply hve; linarith
  · intro h; apply hve; linarith
  · intro h; apply hve; linarith
  · simpa using hk 1 one_ne_zero
  · simpa using hk 2 two_ne_zero
  · simpa using hk 3 three_ne_zero

/-! ### Lemma 3.6 -/

/-- **Lemma 3.6.** Let `T`, `R` be special bijections on the `RV`-disc `𝔭 = disc w`, given by
chains `Tc`, `Rc` (in ambient arities `N₁ + 1`, `N₂ + 1`). If `T(𝔭) ∖ T(A_i)` is an `RV`-pullback
for every component of `R`, then `R ∘ T⁻¹` is `rv`-contractible: points of `𝔭` whose images under
`T` have the same `lg`-data have images under `R` with the same `lg`-data. -/
theorem lemma_3_6 {w : M} (hw : w ∈ D.KΔ) {N₁ N₂ : ℕ} {k₁ : Fin N₁ → M} {k₂ : Fin N₂ → M}
    (hk₁ : ∀ j, D.lg (k₁ j) = k₁ j) (hk₂ : ∀ j, D.lg (k₂ j) = k₂ j) {Tc : List (SComp M (N₁ + 1))}
    {Rc : List (SComp M (N₂ + 1))} (hT : D.GeoValid (D.padSet k₁ w) Tc)
    (hR : D.GeoValid (D.padSet k₂ w) Rc)
    (hyp : ∀ j < Rc.length, D.IsRVPullback (D.chainFun Tc '' D.padSet k₁ w \
      D.chainFun Tc '' (pad k₁ '' D.focusPts k₂ w Rc j))) :
    ∀ a ∈ D.disc w, ∀ a' ∈ D.disc w,
      D.lgv (D.chainFun Tc (pad k₁ a)) = D.lgv (D.chainFun Tc (pad k₁ a')) →
      D.lgv (D.chainFun Rc (pad k₂ a)) = D.lgv (D.chainFun Rc (pad k₂ a')) := by
  classical
  intro a₀ ha₀ a₁ ha₁ h01
  -- `Z`: the points sent by `T` into the polydisc of `T(a₀)`
  let Z : Set M := {a | a ∈ D.disc w ∧
    D.lgv (D.chainFun Tc (pad k₁ a)) = D.lgv (D.chainFun Tc (pad k₁ a₀))}
  have hpadT : ∀ a ∈ D.disc w, pad k₁ a ∈ D.padSet k₁ w := fun a ha => ⟨a, ha, rfl⟩
  have hpadR : ∀ a ∈ D.disc w, pad k₂ a ∈ D.padSet k₂ w := fun a ha => ⟨a, ha, rfl⟩
  have hZ₀ : a₀ ∈ Z := ⟨ha₀, rfl⟩
  suffices key : ∀ j, j ≤ Rc.length → ∀ a ∈ Z,
      D.lgv (D.chainFun (Rc.take j) (pad k₂ a)) = D.lgv (D.chainFun (Rc.take j) (pad k₂ a₀)) by
    have := key Rc.length le_rfl a₁ ⟨ha₁, h01.symm⟩
    rw [List.take_length] at this
    exact this.symm
  intro j
  induction j with
  | zero =>
    intro _ a ha
    simp only [List.take_zero, chainFun_nil]
    have h1 := hT.lgv_eq_of_lgv_eq (hpadT a ha.1) (hpadT a₀ ha₀) ha.2
    funext i
    by_cases hi : i = 0
    · subst hi; exact congrFun h1 0
    · simp only [lgv, pad_of_ne _ _ hi]
  | succ j ih =>
    intro hj a ha
    have hjlt : j < Rc.length := hj
    have ihj := ih hjlt.le
    set c := Rc[j]
    set Bj := D.chainFun (Rc.take j) '' D.padSet k₂ w
    have hc : D.GeoComp Bj c := hR.getElem hjlt
    have hBjone : D.OneVF Bj := (hR.take j).oneVF_image (oneVF_padSet hk₂ w)
    let y : M → Fin (N₂ + 1) → M := fun a => D.chainFun (Rc.take j) (pad k₂ a)
    have hyB : ∀ a ∈ D.disc w, y a ∈ Bj := fun a ha => ⟨_, hpadR a ha, rfl⟩
    -- on `Z`, `R̂_j` is a translation
    have htr : ∀ a ∈ Z, y a 0 - y a₀ 0 = a - a₀ ∧ ∀ i, i ≠ 0 → y a i = y a₀ i := by
      intro a ha
      have := (hR.take j).translate (oneVF_padSet hk₂ w) (hpadR a ha.1) (hpadR a₀ ha₀) (ihj a ha)
      simpa only [pad_zero] using this
    have hloc : ∀ a ∈ Z, (y a ∈ c.locus ↔ y a₀ ∈ c.locus) := fun a ha =>
      ⟨fun h' => hc.mem_locus_of_lgv_eq h' (D.subset_rvHull _ (hyB a ha.1))
          (D.subset_rvHull _ (hyB a₀ ha₀)) (ihj a ha).symm,
        fun h' => hc.mem_locus_of_lgv_eq h' (D.subset_rvHull _ (hyB a₀ ha₀))
          (D.subset_rvHull _ (hyB a ha.1)) (ihj a ha)⟩
    rw [chainFun_take_succ Rc hjlt, chainFun_take_succ Rc hjlt]
    show D.lgv (D.compFun c (y a)) = D.lgv (D.compFun c (y a₀))
    by_cases hin : y a₀ ∈ c.locus
    · have hc0 : c.coord = 0 := hc.coord_eq_zero hBjone hin (hyB a₀ ha₀)
      have hina : y a ∈ c.locus := (hloc a ha).mpr hin
      set ℓ := c.focus (y a₀)
      have hfoc : ∀ a ∈ Z, c.focus (y a) = ℓ := fun a ha =>
        hc.focus_dep (y a) (y a₀) (fun i hi _ => (htr a ha).2 i (hc0 ▸ hi))
          (congrFun (ihj a ha) c.coord)
      -- it suffices that `lg (y a 0 - ℓ)` is constant on `Z`
      suffices hconst : ∀ a ∈ Z, D.lg (y a 0 - ℓ) = D.lg (y a₀ 0 - ℓ) by
        rw [lgv_compFun_of_mem hc hina, lgv_compFun_of_mem hc hin, hfoc a ha, hc0, hconst a ha]
        rw [show D.lg (y a 0) = D.lg (y a₀ 0) from congrFun (ihj a ha) 0, ihj a ha]
      by_contra hne
      push Not at hne
      obtain ⟨a₂, ha₂, hne₂⟩ := hne
      rcases preimage_fiber_cases hk₁ hw hT ha₀ with hsing | ⟨c₀, v, hv0, hZdisc⟩
      · have : a₂ = a₀ := hsing a₂ ha₂.1 ha₂.2
        exact hne₂ (by rw [this])
      set κ := a₀ - y a₀ 0
      have hyκ : ∀ a ∈ Z, y a 0 = a - κ := fun a ha => by
        have := (htr a ha).1; simp only [κ]; linarith
      set xs := ℓ + κ
      -- the focus point lies in `Z`
      have hxsZ : xs ∈ Z := by
        by_contra hxs
        have hfar : ¬ |D.vv (xs - c₀)| < |D.vv v| := fun h' => hxs ((hZdisc xs).mpr h')
        push Not at hfar
        have hvpos : 0 < |D.vv v| := abs_pos.mpr (D.vv_ne_zero v hv0)
        have hc₀x : c₀ - xs ≠ 0 := by
          intro h'
          rw [show xs - c₀ = -(c₀ - xs) by ring, h', neg_zero, D.vv_zero, abs_zero] at hfar
          linarith
        have hall : ∀ a ∈ Z, D.lg (y a 0 - ℓ) = D.lg (c₀ - xs) := by
          intro a ha
          rw [hyκ a ha]
          have hlt : |D.vv (a - c₀)| < |D.vv (c₀ - xs)| := by
            refine lt_of_lt_of_le ((hZdisc a).mp ha) ?_
            rwa [show c₀ - xs = -(xs - c₀) by ring, D.vv_neg, abs_neg]
          have e : a - κ - ℓ = (a - c₀) + (c₀ - xs) := by simp only [xs]; ring
          rw [e]
          exact (D.lg_add_eq_iff hc₀x).mpr hlt
        exact hne₂ ((hall a₂ ha₂).trans (hall a₀ hZ₀).symm)
      have hxsF : xs ∈ D.focusPts k₂ w Rc j := by
        refine ⟨hxsZ.1, hjlt, (hloc xs hxsZ).mpr hin, ?_⟩
        show y xs c.coord = c.focus (y xs)
        rw [hc0, hyκ xs hxsZ, hfoc xs hxsZ]
        simp only [xs]; ring
      -- `Z` meets the focus points only in `xs`
      have huniq : ∀ a ∈ Z, a ∈ D.focusPts k₂ w Rc j → a = xs := by
        rintro a ha ⟨-, _, -, hfa⟩
        have : y a 0 = ℓ := by
          have h1 : y a c.coord = c.focus (y a) := hfa
          rwa [hc0, hfoc a ha] at h1
        rw [hyκ a ha] at this
        simp only [xs]; linarith
      -- two more points of `Z`
      obtain ⟨p₁, p₂, p₃, h12, h13, h23, hp₁, hp₂, hp₃⟩ := exists_three_of_disc (D := D) (c := c₀) hv0
      have hpZ : ∀ p, |D.vv (p - c₀)| < |D.vv v| → p ∈ Z := fun p hp => (hZdisc p).mpr hp
      obtain ⟨b₁, b₂, hb₁, hb₂, hb12, hb₁x, hb₂x⟩ : ∃ b₁ b₂ : M, b₁ ∈ Z ∧ b₂ ∈ Z ∧ b₁ ≠ b₂ ∧
          b₁ ≠ xs ∧ b₂ ≠ xs := by
        by_cases h1 : p₁ = xs
        · exact ⟨p₂, p₃, hpZ _ hp₂, hpZ _ hp₃, h23, fun h => h12 (h1.trans h.symm),
            fun h => h13 (h1.trans h.symm)⟩
        by_cases h2 : p₂ = xs
        · exact ⟨p₁, p₃, hpZ _ hp₁, hpZ _ hp₃, h13, h1, fun h => h23 (h2.trans h.symm)⟩
        · exact ⟨p₁, p₂, hpZ _ hp₁, hpZ _ hp₂, h12, h1, h2⟩
      set Dset := D.chainFun Tc '' D.padSet k₁ w \ D.chainFun Tc '' (pad k₁ '' D.focusPts k₂ w Rc j)
      have hmemD : ∀ b ∈ Z, b ≠ xs → D.chainFun Tc (pad k₁ b) ∈ Dset := by
        intro b hb hbx
        refine ⟨⟨_, hpadT b hb.1, rfl⟩, ?_⟩
        rintro ⟨_, ⟨a', ha', rfl⟩, he⟩
        have := hT.injOn (hpadT a' ha'.1) (hpadT b hb.1) he
        have hab : a' = b := pad_injective k₁ this
        exact hbx (huniq b hb (hab ▸ ha'))
      obtain ⟨F', hF'⟩ := hyp j hjlt _ (hmemD b₁ hb₁ hb₁x)
      have hlv : ∀ b ∈ Z, D.lgv (D.chainFun Tc (pad k₁ b)) =
          D.lgv (D.chainFun Tc (pad k₁ b₁)) := fun b hb => hb.2.trans hb₁.2.symm
      have hfib : ∀ b ∈ Z, b ≠ xs → D.chainFun Tc (pad k₁ b) ∈ D.rvPolydisc
          (D.lgv (D.chainFun Tc (pad k₁ b₁))) F' := fun b hb hbx => by
        rw [← hF']; exact ⟨hmemD b hb hbx, hlv b hb⟩
      have htrT : ∀ b ∈ Z, D.chainFun Tc (pad k₁ b) 0 - D.chainFun Tc (pad k₁ b₁) 0 = b - b₁ ∧
          ∀ i, i ≠ 0 → D.chainFun Tc (pad k₁ b) i = D.chainFun Tc (pad k₁ b₁) i := by
        intro b hb
        have := hT.translate (oneVF_padSet hk₁ w) (hpadT b hb.1) (hpadT b₁ hb₁.1) (hlv b hb)
        simpa only [pad_zero] using this
      by_cases h0F : (0 : Fin (N₁ + 1)) ∈ F'
      · have e1 := (hfib b₁ hb₁ hb₁x).2 0 h0F
        have e2 := (hfib b₂ hb₂ hb₂x).2 0 h0F
        have := (htrT b₂ hb₂).1
        rw [e1, e2, sub_self] at this
        exact hb12 (by linarith)
      · -- the focus point would lie in `Dset`
        have hxs : D.chainFun Tc (pad k₁ xs) ∈ D.lgFiber Dset
            (D.lgv (D.chainFun Tc (pad k₁ b₁))) := by
          rw [hF']
          refine ⟨hlv xs hxsZ, fun i hi => ?_⟩
          have hi0 : i ≠ 0 := fun e => h0F (e ▸ hi)
          rw [(htrT xs hxsZ).2 i hi0]
          exact (hfib b₁ hb₁ hb₁x).2 i hi
        exact hxs.1.2 ⟨pad k₁ xs, ⟨xs, hxsF, rfl⟩, rfl⟩
    · have hnina : y a ∉ c.locus := fun h' => hin ((hloc a ha).mp h')
      rw [lgv_compFun_of_not_mem hc hnina, lgv_compFun_of_not_mem hc hin, ihj a ha]
      rw [show D.lg (y a c.coord) = D.lg (y a₀ c.coord) from congrFun (ihj a ha) c.coord]

end SignedValuedData

end PseudoExp.Section2
