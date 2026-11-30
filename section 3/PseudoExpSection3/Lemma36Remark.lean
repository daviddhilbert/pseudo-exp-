module

public import PseudoExpSection3.Lemma36

/-!
# The paragraph after Lemma 3.6

The paragraph explains the hypothesis of Lemma 3.6. As `T(𝔭)` is an `RV`-pullback, the hypothesis
amounts to each point of `T(A_i)` being, by itself, the trace of `T(𝔭)` on its `rv`-fiber. Then
`T(A_i)` is an `RV`-pullback too, and a set in `KΔ`. Asking only that `T(A_i)` be a set in `KΔ` is
not enough, because it could be a proper part of an `RV`-pullback contained in `T(𝔭)`.

For an `RV`-pullback `B` and `C ⊆ B`:

* `isRVPullback_diff_of_singleton`: if every point of `C` is by itself the trace of `B` on its
  `rv`-fiber, then `B ∖ C` is an `RV`-pullback. This is the direction the proofs use (Theorem 3.8,
  base case).
* `isRVPullback_of_lgFiber_singleton`: under the same hypothesis, `C` is an `RV`-pullback and a set
  in `KΔ`. The paper derives the second part from `dim T(A_i) = 0`; here it comes from the fact that
  a point which is an `RV`-polydisc by itself has all its coordinates in `KΔ`.
* `lgFiber_eq_singleton_of_isRVPullback_diff`: conversely, if `B ∖ C` is an `RV`-pullback and `C`
  has finite traces on the `rv`-fibers, every point of `C` is by itself the trace of `B` on its
  `rv`-fiber. The paper has `T(A_i)` of dimension `0`; the formal statement takes finite traces,
  which is what the argument uses: a free coordinate of the polydisc of a point of `C` would give
  infinitely many points of that polydisc, all outside `B ∖ C`.
* `isRVPullback_diff_iff`: the two directions together.
* `not_isRVPullback_diff_point`: the example of the last point. For `lg`-data `w` in `KΔ` with a
  nonzero coordinate, the point `C = {w}` is a set in `KΔ` and an `RV`-pullback, contained in the
  `RV`-pullback `B = rv⁻¹(w)`, and `B ∖ C` is not an `RV`-pullback.

The last sentence of the paragraph contrasts this with the two-sorted setting of Yin I, where an
`RV`-polydisc is `rv⁻¹(t) × {s}` and different `RV`-polydiscs are disjoint. Here an `RV`-polydisc
with more frozen coordinates can lie inside another (`rvPolydisc_ne_of_mem_diff`); disjointness
holds for polydiscs with the same frozen coordinates (`rvPolydisc_eq_or_disjoint`) and for the
polydiscs of one set (`hullPolydisc_eq_or_disjoint`), since two such polydiscs that meet have the
same `lg`-data.
-/
public section

namespace PseudoExp.Section2

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] {D : SignedValuedData M}
  {n : ℕ}

open Classical

theorem abs_vv_pow (x : M) : ∀ k : ℕ, |D.vv (x ^ k)| = |D.vv x| ^ k
  | 0 => by rw [pow_zero, pow_zero, D.vv_one, abs_one]
  | k + 1 => by rw [pow_succ, pow_succ, D.vv_mul, abs_mul, abs_vv_pow x k]

/-- **The paragraph after Lemma 3.6, the direction used.** If every point of `C` is by itself the
trace of the `RV`-pullback `B` on its `rv`-fiber, then `B ∖ C` is an `RV`-pullback. -/
theorem isRVPullback_diff_of_singleton {B C : Set (Fin n → M)} (hB : D.IsRVPullback B)
    (hC : ∀ x ∈ C, D.lgFiber B (D.lgv x) ⊆ {x}) : D.IsRVPullback (B \ C) := by
  intro y hy
  obtain ⟨F, hF⟩ := hB y hy.1
  refine ⟨F, ?_⟩
  rw [← hF]
  ext z
  simp only [lgFiber, Set.mem_sdiff, Set.mem_ofPred_eq]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hzC => hy.2 ?_⟩, h.2⟩⟩
  have hyz : y ∈ D.lgFiber B (D.lgv z) := ⟨hy.1, h.2.symm⟩
  rw [Set.mem_singleton_iff.mp (hC z hzC hyz)]
  exact hzC

theorem lgv_update_of_lg {x : Fin n → M} {j : Fin n} {t : M} (ht : D.lg t = D.lg (x j)) :
    D.lgv (Function.update x j t) = D.lgv x := by
  funext i
  by_cases hij : i = j
  · rw [hij]; simp only [lgv, Function.update_self]; exact ht
  · simp only [lgv, Function.update_of_ne hij]

/-- In the `rv`-fiber of a nonzero `a ∈ KΔ` there are points other than `a` outside any finite set. -/
theorem exists_lg_eq_ne_of_finite {a : M} (ha : a ∈ D.KΔ) (ha0 : a ≠ 0) {X : Set M}
    (hX : X.Finite) : ∃ t, D.lg t = a ∧ t ≠ a ∧ t ∉ X := by
  obtain ⟨e, he0, he⟩ := exists_ne_zero_abs_vv_lt_one (D := D)
  have hpos : 0 < |D.vv e| := abs_pos.mpr (D.vv_ne_zero e he0)
  let f : ℕ → M := fun k => a * (1 + e ^ (k + 1))
  have hsmall : ∀ k : ℕ, |D.vv (e ^ (k + 1))| < 1 := fun k => by
    rw [abs_vv_pow]
    exact pow_lt_one₀ hpos.le he (Nat.succ_ne_zero k)
  have hinj : Function.Injective f := by
    intro k m hkm
    have hkm' : a * (1 + e ^ (k + 1)) = a * (1 + e ^ (m + 1)) := hkm
    have h1 : e ^ (k + 1) = e ^ (m + 1) := by
      have := mul_left_cancel₀ ha0 hkm'
      linear_combination this
    have h2 : |D.vv e| ^ (k + 1) = |D.vv e| ^ (m + 1) := by
      rw [← abs_vv_pow, ← abs_vv_pow, h1]
    have := pow_right_injective₀ hpos (ne_of_lt he) h2
    omega
  obtain ⟨y, hy⟩ := (Set.infinite_range_of_injective hinj).exists_notMem_finset hX.toFinset
  obtain ⟨k, rfl⟩ := hy.1
  refine ⟨f k, ?_, ?_, fun h => hy.2 (hX.mem_toFinset.mpr h)⟩
  · show D.lg (a * (1 + e ^ (k + 1))) = a
    rw [D.lg_mul, lg_one_add (hsmall k), mul_one, D.lg_of_mem_KΔ ha]
  · intro h
    have h' : a * (1 + e ^ (k + 1)) = a := h
    have : a * e ^ (k + 1) = 0 := by linear_combination h'
    rcases mul_eq_zero.mp this with h'' | h''
    · exact ha0 h''
    · exact he0 ((pow_eq_zero_iff (Nat.succ_ne_zero k)).mp h'')

/-- **The paragraph after Lemma 3.6: `C` is an `RV`-pullback in `KΔ`.** If every point of `C ⊆ B` is
by itself the trace of the `RV`-pullback `B` on its `rv`-fiber, then `C` is an `RV`-pullback and a set
in `KΔ`: a point that is an `RV`-polydisc by itself has all its coordinates in `KΔ`. -/
theorem isRVPullback_of_lgFiber_singleton {B C : Set (Fin n → M)} (hB : D.IsRVPullback B)
    (hCB : C ⊆ B) (hC : ∀ x ∈ C, D.lgFiber B (D.lgv x) ⊆ {x}) :
    D.IsRVPullback C ∧ ∀ x ∈ C, ∀ j, x j ∈ D.KΔ := by
  have hK : ∀ x ∈ C, ∀ j, x j ∈ D.KΔ := by
    intro x hxC j
    obtain ⟨F, hF⟩ := hB x (hCB hxC)
    have hxP : x ∈ D.rvPolydisc (D.lgv x) F := hF ▸ ⟨hCB hxC, rfl⟩
    by_cases hjF : j ∈ F
    · rw [hxP.2 j hjF]
      exact D.lg_mem_KΔ (x j)
    · by_cases h0 : D.lg (x j) = 0
      · have hx : x j = D.lg (x j) := by rw [h0]; exact D.lg_eq_zero_iff.mp h0
        rw [hx]
        exact D.lg_mem_KΔ (x j)
      · obtain ⟨t, ht, -, htX⟩ :=
          exists_lg_eq_ne_of_finite (D.lg_mem_KΔ (x j)) h0 (Set.finite_singleton (x j))
        have hzP : Function.update x j t ∈ D.rvPolydisc (D.lgv x) F := by
          refine ⟨lgv_update_of_lg ht, fun i hi => ?_⟩
          have hij : i ≠ j := fun h => hjF (h ▸ hi)
          rw [Function.update_of_ne hij]
          exact hxP.2 i hi
        rw [← hF] at hzP
        have h1 := congrFun (Set.mem_singleton_iff.mp (hC x hxC hzP)) j
        rw [Function.update_self] at h1
        exact absurd (Set.mem_singleton_iff.mpr h1) htX
  refine ⟨fun x hxC => ⟨Set.univ, ?_⟩, hK⟩
  have hlx : D.lgv x = x := funext fun j => D.lg_of_mem_KΔ (hK x hxC j)
  ext y
  constructor
  · rintro ⟨hyC, hyl⟩
    have hy : y = x := Set.mem_singleton_iff.mp (hC x hxC ⟨hCB hyC, hyl⟩)
    rw [hy]
    exact ⟨rfl, fun j _ => (congrFun hlx j).symm⟩
  · rintro ⟨-, hy⟩
    have hyx : y = x := funext fun j => by rw [hy j (Set.mem_univ j), hlx]
    rw [hyx]
    exact ⟨hxC, rfl⟩

/-- **The paragraph after Lemma 3.6, converse.** If `B` and `B ∖ C` are `RV`-pullbacks, `C ⊆ B`, and
`C` has finite traces on the `rv`-fibers, then every point of `C` is by itself the trace of `B` on
its `rv`-fiber. -/
theorem lgFiber_eq_singleton_of_isRVPullback_diff {B C : Set (Fin n → M)} (hB : D.IsRVPullback B)
    (hCB : C ⊆ B) (hfin : ∀ x ∈ C, (D.lgFiber C (D.lgv x)).Finite)
    (hBC : D.IsRVPullback (B \ C)) : ∀ x ∈ C, D.lgFiber B (D.lgv x) = {x} := by
  intro x hxC
  obtain ⟨F, hF⟩ := hB x (hCB hxC)
  have hxP : x ∈ D.rvPolydisc (D.lgv x) F := hF ▸ ⟨hCB hxC, rfl⟩
  -- every coordinate that is free in the polydisc of `x` is `0`
  have hfree : ∀ j, j ∉ F → D.lgv x j = 0 := by
    intro j hjF
    by_contra hwj
    have hwK : D.lgv x j ∈ D.KΔ := D.lg_mem_KΔ _
    have hXfin : {t : M | D.lg t = D.lgv x j ∧ Function.update x j t ∈ C}.Finite := by
      refine ((hfin x hxC).preimage (f := fun t => Function.update x j t)
        (fun t _ t' _ h => by simpa using congrFun h j)).subset ?_
      rintro t ⟨ht, htC⟩
      exact ⟨htC, lgv_update_of_lg ht⟩
    obtain ⟨t, ht, htw, htX⟩ := exists_lg_eq_ne_of_finite hwK hwj hXfin
    have hzl : D.lgv (Function.update x j t) = D.lgv x := lgv_update_of_lg ht
    have hzC : Function.update x j t ∉ C := fun h => htX ⟨ht, h⟩
    have hzB : Function.update x j t ∈ B := by
      have : Function.update x j t ∈ D.rvPolydisc (D.lgv x) F := by
        refine ⟨hzl, fun i hi => ?_⟩
        have hij : i ≠ j := fun h => hjF (h ▸ hi)
        rw [Function.update_of_ne hij]
        exact hxP.2 i hi
      rw [← hF] at this
      exact this.1
    obtain ⟨F', hF'⟩ := hBC _ ⟨hzB, hzC⟩
    rw [hzl] at hF'
    have hzP' : Function.update x j t ∈ D.rvPolydisc (D.lgv x) F' :=
      hF' ▸ ⟨⟨hzB, hzC⟩, hzl⟩
    -- `x` is not in the trace of `B ∖ C`, but it would be
    have hxnot : x ∉ D.rvPolydisc (D.lgv x) F' := by
      intro h
      rw [← hF'] at h
      exact h.1.2 hxC
    apply hxnot
    refine ⟨rfl, fun i hi => ?_⟩
    by_cases hij : i = j
    · exfalso
      have h1 := hzP'.2 j (hij ▸ hi)
      rw [Function.update_self] at h1
      exact htw h1
    · have h1 := hzP'.2 i hi
      rw [Function.update_of_ne hij] at h1
      exact h1
  -- the polydisc of `x` is the point `x`
  ext y
  constructor
  · intro hy
    rw [hF] at hy
    rw [Set.mem_singleton_iff]
    funext j
    by_cases hj : j ∈ F
    · rw [hy.2 j hj, hxP.2 j hj]
    · have h0 := hfree j hj
      have hy0 : D.lg (y j) = 0 := by rw [← h0]; exact congrFun hy.1 j
      have hx0 : D.lg (x j) = 0 := h0
      rw [D.lg_eq_zero_iff.mp hy0, D.lg_eq_zero_iff.mp hx0]
  · rintro rfl
    exact ⟨hCB hxC, rfl⟩

/-- **The paragraph after Lemma 3.6.** For an `RV`-pullback `B` and `C ⊆ B` with finite traces on the
`rv`-fibers, `B ∖ C` is an `RV`-pullback if and only if every point of `C` is by itself the trace of
`B` on its `rv`-fiber. -/
theorem isRVPullback_diff_iff {B C : Set (Fin n → M)} (hB : D.IsRVPullback B) (hCB : C ⊆ B)
    (hfin : ∀ x ∈ C, (D.lgFiber C (D.lgv x)).Finite) :
    D.IsRVPullback (B \ C) ↔ ∀ x ∈ C, D.lgFiber B (D.lgv x) = {x} :=
  ⟨lgFiber_eq_singleton_of_isRVPullback_diff hB hCB hfin,
    fun h => isRVPullback_diff_of_singleton hB fun x hx => (h x hx).le⟩

/-- **The counterexample after Lemma 3.6**: being a set in `KΔ` is not enough. For `lg`-data `w` in
`KΔ` with a nonzero coordinate, the point `{w}` is a set in `KΔ` and an `RV`-pullback, it lies in the
`RV`-pullback `rv⁻¹(w)`, and `rv⁻¹(w) ∖ {w}` is not an `RV`-pullback. -/
theorem not_isRVPullback_diff_point {w : Fin n → M} (hw : ∀ j, w j ∈ D.KΔ) {i : Fin n}
    (hw0 : w i ≠ 0) :
    (∀ j, w j ∈ D.KΔ) ∧ D.IsRVPullback ({w} : Set (Fin n → M)) ∧
      D.IsRVPullback (D.rvPolydisc w ∅) ∧ ({w} : Set (Fin n → M)) ⊆ D.rvPolydisc w ∅ ∧
      ¬ D.IsRVPullback (D.rvPolydisc w ∅ \ {w}) := by
  have hlw : D.lgv w = w := funext fun j => D.lg_of_mem_KΔ (hw j)
  have hwB : w ∈ D.rvPolydisc w ∅ := ⟨hlw, fun _ h => h.elim⟩
  refine ⟨hw, ?_, ?_, Set.singleton_subset_iff.mpr hwB, ?_⟩
  · rintro x rfl
    refine ⟨Set.univ, ?_⟩
    ext y
    simp only [lgFiber, rvPolydisc, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_univ,
      true_implies, hlw]
    constructor
    · rintro ⟨rfl, -⟩; exact ⟨hlw, fun _ => rfl⟩
    · rintro ⟨-, h⟩; exact ⟨funext h, by rw [funext h, hlw]⟩
  · intro x hx
    refine ⟨∅, ?_⟩
    rw [hx.1]
    ext y
    simp only [lgFiber, Set.mem_ofPred_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩
  · intro hpb
    obtain ⟨e, he0, he⟩ := exists_ne_zero_abs_vv_lt_one (D := D)
    set y : Fin n → M := Function.update w i (w i * (1 + e)) with hydef
    have hyl : D.lgv y = w := by
      rw [hydef, lgv_update_of_lg, hlw]
      rw [D.lg_mul, lg_one_add he, mul_one]
    have hyw : y ≠ w := by
      intro h
      have h1 := congrFun h i
      rw [hydef, Function.update_self] at h1
      have : w i * e = 0 := by linear_combination h1
      rcases mul_eq_zero.mp this with h' | h'
      · exact hw0 h'
      · exact he0 h'
    have hyB : y ∈ D.rvPolydisc w ∅ \ {w} := ⟨⟨hyl, fun _ h => h.elim⟩, hyw⟩
    obtain ⟨F, hF⟩ := hpb y hyB
    rw [hyl] at hF
    by_cases hiF : i ∈ F
    · have hyP : y ∈ D.rvPolydisc w F := hF ▸ ⟨hyB, hyl⟩
      have h1 := hyP.2 i hiF
      rw [hydef, Function.update_self] at h1
      have : w i * e = 0 := by linear_combination h1
      rcases mul_eq_zero.mp this with h' | h'
      · exact hw0 h'
      · exact he0 h'
    · have hwP : w ∈ D.rvPolydisc w F := ⟨hlw, fun _ _ => rfl⟩
      rw [← hF] at hwP
      exact hwP.1.2 rfl

/-- **The paragraph after Lemma 3.6, last sentence.** Two `RV`-polydiscs with the same frozen
coordinates are equal or disjoint: two that meet have the same `lg`-data. -/
theorem rvPolydisc_eq_or_disjoint (w w' : Fin n → M) (F : Set (Fin n)) :
    D.rvPolydisc w F = D.rvPolydisc w' F ∨ Disjoint (D.rvPolydisc w F) (D.rvPolydisc w' F) := by
  by_cases h : w = w'
  · subst h
    exact Or.inl rfl
  · exact Or.inr (Set.disjoint_left.mpr fun x hx hx' => h (hx.1.symm.trans hx'.1))

/-- **The paragraph after Lemma 3.6, last sentence.** Two polydiscs of the `RV`-hull of a set are
equal or disjoint. -/
theorem hullPolydisc_eq_or_disjoint (A : Set (Fin n → M)) (x y : Fin n → M) :
    D.hullPolydisc A x = D.hullPolydisc A y ∨
      Disjoint (D.hullPolydisc A x) (D.hullPolydisc A y) := by
  by_cases h : D.lgv x = D.lgv y
  · exact Or.inl (by simp only [hullPolydisc, h])
  · exact Or.inr (Set.disjoint_left.mpr fun z hz hz' => h (hz.1.symm.trans hz'.1))

end SignedValuedData

end PseudoExp.Section2
