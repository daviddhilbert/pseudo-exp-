module

public import PseudoExpSection3.Remark33

/-!
# Remark 3.3 (4): the inverse of a special bijection on a polydisc of its image

The last sentence of Remark 3.3: for any `RV`-polydisc `𝔭 ⊆ RVH(A♯)` and any
`KΔ(𝔭)`-`L_TRV`-definable set `B ⊆ 𝔭`,

1. `R⁻¹(B)` is contained in an `RV`-polydisc,
2. `R⁻¹(B)` is `KΔ(𝔭)`-`L_TRV`-definable,
3. `R ↾ R⁻¹(B)` is a `KΔ(𝔭)`-`L_TRV`-definable special bijection.

Here `A` is an `RV`-pullback, so `RVH(A) = A` and `R = T`, and definability is over `S ∪ KΔ(𝔭)`.
This is the case the proofs of Section 3 use. For a general definable `A`, (1) and (2) for the
special bijection `R` on `RVH(A)` of the corrected item (2) are `remark_3_3_four` (`Remark33Hull`):
they follow from the case here applied to `R`.

* (1): `GeoValid.preimage_subset_hullPolydisc`.
* (2): `Valid.cDefOn_preimage`, from the definability of the graph of `T` between the polydisc of
  `A` and `𝔭` (`Valid.cDefOn_stepGraph`).
* (3) is **not formalized**, and no proof of Sections 3 or 4 uses it; the proofs use only (1), (2)
  and the definability of the graph of `T` on the polydisc. A `KΔ(𝔭)`-`L_TRV`-definable special
  bijection is, by the paper's convention just before Definition 3.2, a special bijection in the
  sense of [Yin I, Definition 5.2], and (3) is a claim about that notion. The author decided on
  30 November 2026 that (3) is read this way and stays unformalized, since nothing downstream uses
  it. It is not the notion of
  Definition 3.2 formalized here (`GeoValid`, `Valid`): `Cited` translates Yin I's notion by
  `GeoValid` only on images of full polydiscs.

The difference between the two notions shows on points. In the sense of Definition 3.2, frozen
coordinates count among the `KΔ`-coordinates and are never moved, so on a point all of whose
coordinates are in `KΔ` every special bijection keeps the nonzero coordinates
(`GeoValid.chainFun_point`). In Yin I the `RV`-hull of `{1}` is `rv⁻¹(1)`, and a special bijection on
`{1}` may translate it. `exists_restriction_to_point_not_geoValid` records the consequence for
Definition 3.2: the restriction of `T` to the preimage of a polydisc need not be a special bijection
in that sense. It is a fact about Definition 3.2, not a counterexample to (3). The same feature of
Definition 3.2 is why the proof of Corollary 3.5 needs a repair (`Cor35Mod`).
-/

public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 Calc

universe u

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] {D : SignedValuedData M}
  {N : ℕ}

open Classical

/-- **Remark 3.3 (4), first claim.** For a chain on an `RV`-pullback `A`, the points of `A` that it
sends into the polydisc of `T(A)` through `T(x₀)` lie in the polydisc of `A` through `x₀`. -/
theorem GeoValid.preimage_subset_hullPolydisc {A : Set (Fin N → M)} {cs : List (SComp M N)}
    (h : D.GeoValid A cs) (hA : D.IsRVPullback A) {x₀ : Fin N → M} (hx₀ : x₀ ∈ A) :
    {x ∈ A | D.chainFun cs x ∈ D.hullPolydisc (D.chainFun cs '' A) (D.chainFun cs x₀)} ⊆
      D.hullPolydisc A x₀ := by
  rintro x ⟨hx, hxP⟩
  have hl : D.lgv x = D.lgv x₀ := h.lgv_eq_of_lgv_eq hx hx₀ hxP.1
  rw [← hA.lgFiber_eq hx₀]
  exact ⟨hx, hl⟩

/-- On a point all of whose coordinates are in `KΔ`, every coordinate is frozen, so a special
bijection only writes into slots: it keeps every nonzero coordinate. -/
theorem GeoValid.chainFun_point : ∀ {cs : List (SComp M N)} {z : Fin N → M},
    (∀ i, z i ∈ D.KΔ) → D.GeoValid {z} cs → ∀ i, z i ≠ 0 → D.chainFun cs z i = z i
  | [], _, _, _, _, _ => rfl
  | c :: cs, z, hz, ⟨hc, hcs⟩, i, hi => by
    have hzl : D.lgv z = z := funext fun j => D.lg_of_mem_KΔ (hz j)
    have hnot : z ∉ c.locus := by
      intro hzL
      apply hc.not_frozen z hzL (D.subset_rvHull _ rfl)
      intro y hy _
      rw [Set.mem_singleton_iff.mp hy, hzl]
    have hslot : i ≠ c.slot := by
      intro h
      apply hi
      rw [h]
      exact hc.slot_zero z rfl
    have hval : ∀ j, j ≠ c.slot → D.compFun c z j = z j := by
      intro j hj
      by_cases hjc : j = c.coord
      · rw [hjc, compFun_coord_of_not_mem c hc.slot_ne hnot]
      · exact compFun_of_ne c z hjc hj
    have hzK : ∀ j, D.compFun c z j ∈ D.KΔ := by
      intro j
      by_cases hj : j = c.slot
      · rw [hj, compFun_slot]
        exact D.lg_mem_KΔ _
      · rw [hval j hj]
        exact hz j
    rw [Set.image_singleton] at hcs
    rw [chainFun_cons, GeoValid.chainFun_point hzK hcs i (by rw [hval i hslot]; exact hi),
      hval i hslot]

end SignedValuedData

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M} {N : ℕ} {S : Set M}

open Classical

/-- **Remark 3.3 (4), second claim.** For a chain valid on an `RV`-pullback `A`, a point `x₀ ∈ A`,
and a set `B` inside the polydisc `𝔭` of `T(A)` through `T(x₀)`, `L_TRV`-definable over
`S ∪ KΔ(𝔭)`, the set `T⁻¹(B) ∩ A` is `L_TRV`-definable over `S ∪ KΔ(𝔭)`. -/
theorem Valid.cDefOn_preimage {A : Set (Fin N → M)} {cs : List (SComp M N)} (h : D.Valid S A cs)
    (hA : D.IsRVPullback A) {x₀ : Fin N → M} (hx₀ : x₀ ∈ A) {B : Set (Fin N → M)}
    (hB : B ⊆ D.hullPolydisc (D.chainFun cs '' A) (D.chainFun cs x₀))
    (hBdef : D.CDefOn (S ∪ D.KΔof S (D.lgv (D.chainFun cs x₀))) B) :
    D.CDefOn (S ∪ D.KΔof S (D.lgv (D.chainFun cs x₀))) {x ∈ A | D.chainFun cs x ∈ B} := by
  have hGB := (h.cDefOn_stepGraph hA hx₀).inter (CDefOn.preimage_comp Sum.inl hBdef)
  refine (CDefOn.image_comp Sum.inr hGB).congr ?_
  ext x
  constructor
  · rintro ⟨v, ⟨⟨h1, -, h3⟩, h4⟩, rfl⟩
    refine ⟨hA.hullPolydisc_subset hx₀ h1, ?_⟩
    rw [h3]
    exact h4
  · rintro ⟨hx, hxB⟩
    refine ⟨Sum.elim (D.chainFun cs x) x, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · simp only [Sum.elim_comp_inr]
      exact h.geoValid.preimage_subset_hullPolydisc hA hx₀ ⟨hx, hB hxB⟩
    · simp only [Sum.elim_comp_inl]
      exact hB hxB
    · simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    · show Sum.elim (D.chainFun cs x) x ∘ Sum.inl ∈ B
      simp only [Sum.elim_comp_inl]
      exact hxB
    · simp only [Sum.elim_comp_inr]

theorem lg_one' : D.lg (1 : M) = 1 := by
  have h := lg_one_add (D := D.toSignedValuedData) (e := 0) (by rw [D.vv_zero, abs_zero]; exact one_pos)
  rwa [add_zero] at h

/-- **Restricting a special bijection to the preimage of a polydisc, in the sense of
Definition 3.2.** In `VF²`, let `A = {(a, 0) : lg a = 1}` and let `T` be the component that moves
the first coordinate by the constant focus `1` and writes `lg` of it into the second. `A` is an
`RV`-pullback and `T` is valid on `A` over the base `S = VF` (`Set.univ`). The point `x₀ = (1, 0)`
goes to `(0, 1)`, whose polydisc `𝔭` in `T(A)` is a point, and `T⁻¹(𝔭) ∩ A = {x₀}`. Every special
bijection on `{x₀}` in the sense of Definition 3.2 (`GeoValid`) keeps its first coordinate `1`, so
none agrees with `T` there.

This is not a counterexample to the last claim of Remark 3.3 (4), which is about special
bijections in the sense of [Yin I, Definition 5.2]: there the `RV`-hull of `{1}` is `rv⁻¹(1)`, and the
translation by the focus `1` is a special bijection on `{1}`. See the module docstring. -/
theorem exists_restriction_to_point_not_geoValid :
    ∃ (A : Set (Fin 2 → M)) (cs : List (SComp M 2)) (x₀ : Fin 2 → M),
      D.IsRVPullback A ∧ D.Valid Set.univ A cs ∧ x₀ ∈ A ∧
      {x ∈ A | D.chainFun cs x ∈ D.hullPolydisc (D.chainFun cs '' A) (D.chainFun cs x₀)} = {x₀} ∧
      ∀ cs' : List (SComp M 2), D.GeoValid {x₀} cs' → D.chainFun cs' x₀ ≠ D.chainFun cs x₀ := by
  set A : Set (Fin 2 → M) := {x | D.lg (x 0) = 1 ∧ x 1 = 0} with hAdef
  let c : SComp M 2 := ⟨0, 1, Set.univ, fun _ => 1⟩
  have hsc : c.slot ≠ c.coord := (by decide : (1 : Fin 2) ≠ 0)
  set x₀ : Fin 2 → M := ![1, 0] with hx₀def
  have hx₀A : x₀ ∈ A := ⟨by simp [x₀, lg_one'], by simp [x₀]⟩
  -- the value of `T`
  have hT0 : ∀ x, D.compFun c x 0 = x 0 - 1 := fun x =>
    compFun_coord_of_mem c hsc (Set.mem_univ x)
  have hT1 : ∀ x, D.compFun c x 1 = D.lg (x 0) := fun x => compFun_slot c x
  have hTx₀ : D.compFun c x₀ = ![0, 1] := by
    funext i
    fin_cases i
    · simp [hT0, x₀]
    · simp [hT1, x₀, lg_one']
  -- `A` is an `RV`-pullback
  have hlgA : ∀ x ∈ A, D.lgv x = ![1, 0] := by
    rintro x ⟨h0, h1⟩
    funext i
    fin_cases i
    · simpa [lgv] using h0
    · simp [lgv, h1, D.lg_zero]
  have hApb : D.IsRVPullback A := by
    intro x hx
    refine ⟨{1}, ?_⟩
    ext y
    simp only [SignedValuedData.lgFiber, SignedValuedData.rvPolydisc, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, forall_eq]
    rw [hlgA x hx]
    constructor
    · rintro ⟨⟨-, hy1⟩, hl⟩
      exact ⟨hl, by simp [hy1]⟩
    · rintro ⟨hl, hy1⟩
      have h0 : D.lg (y 0) = 1 := by simpa [lgv] using congrFun hl 0
      exact ⟨⟨h0, by simpa using hy1⟩, hl⟩
  -- points of the hull of `A` have the `lg`-data of `A`
  have hhull : ∀ z ∈ D.rvHull A, D.lgv z = ![1, 0] := by
    rintro z ⟨x, hx, hl, -⟩
    rw [hl, hlgA x hx]
  -- `T` is a component valid on `A`
  have hc : D.IsComp Set.univ A c := by
    refine ⟨⟨hsc, fun z hz => hz.2, fun _ _ _ => Set.subset_univ _, ?_, fun _ _ _ _ => rfl, ?_⟩,
      tkDef_univ, ?_, ?_⟩
    · intro z _ hz hfr
      obtain ⟨e, he0, he⟩ := exists_ne_zero_abs_vv_lt_one (D := D.toSignedValuedData)
      have hy : (![1 + e, 0] : Fin 2 → M) ∈ A :=
        ⟨by simp [lg_one_add he], by simp⟩
      have := hfr _ hy (by rw [hlgA _ hy, hhull z hz])
      rw [hhull z hz] at this
      have h' : (1 : M) + e = 1 := by simpa [c] using this
      exact he0 (by linear_combination h')
    · intro z _ hz
      show D.lg 1 = D.lg (z 0)
      have := congrFun (hhull z hz) 0
      simp only [lgv, Matrix.cons_val_zero] at this
      rw [this, lg_one']
    · exact tkDef_eq (tkFun1_var (Fin.last 2)) (tkFun1_const (Set.mem_univ (1 : M)))
    · intro z _ hz
      refine ⟨fun _ => 1, fun _ _ => rfl, fun y hy => ?_, fun _ _ _ _ _ => rfl, ?_⟩
      · show D.lg 1 = D.lg (y 0)
        have := congrFun (hy.1.trans (hhull z hz)) 0
        simp only [lgv, Matrix.cons_val_zero] at this
        rw [this, lg_one']
      · have hP : ∀ i, D.lgv z i ∈ Set.univ ∪ D.KΔof Set.univ (D.lgv z) :=
          fun i => Or.inl (Set.mem_univ _)
        have hK : D.CDefOn (Set.univ ∪ D.KΔof Set.univ (D.lgv z))
            {v : Fin (2 + 1) → M | v (Fin.last 2) = 1} := by
          let _ := convexStructure D.valuationSubring L
          exact definable_eq_const (L' := convexLanguage L)
            (P := Set.univ ∪ D.KΔof Set.univ (D.lgv z)) (Fin.last 2) (Or.inl (Set.mem_univ (1 : M)))
        exact ((cDefOn_hullPolydisc (A := A) hP Fin.castSucc).inter hK).congr rfl
  refine ⟨A, [c], x₀, hApb, ⟨hc, trivial⟩, hx₀A, ?_, ?_⟩
  · ext x
    simp only [chainFun_cons, chainFun_nil, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hxP⟩
      have hl := congrFun hxP.1 0
      simp only [lgv, hT0] at hl
      have h0 : x₀ 0 - 1 = 0 := by rw [hx₀def]; simp
      rw [h0, D.lg_zero] at hl
      have h1 : x 0 = 1 := by
        have := D.lg_eq_zero_iff.mp hl
        linear_combination this
      funext i
      fin_cases i
      · simpa [x₀] using h1
      · simpa [x₀] using hx.2
    · rintro rfl
      refine ⟨hx₀A, ?_⟩
      exact mem_hullPolydisc_self ⟨x₀, hx₀A, rfl⟩
  · intro cs' hcs' heq
    have hK : ∀ i, x₀ i ∈ D.KΔ := by
      intro i
      fin_cases i
      · simpa [x₀, lg_one'] using D.lg_mem_KΔ (1 : M)
      · simpa [x₀, D.lg_zero] using D.lg_mem_KΔ (0 : M)
    have h1 := GeoValid.chainFun_point hK hcs' 0 (by simp [x₀])
    rw [heq, chainFun_cons, chainFun_nil, hTx₀] at h1
    simp [x₀] at h1

end TKVFModel

end PseudoExp.Section2
