module

public import PseudoExpSection3.Thm38Base

/-!
# The paragraph after Corollary 3.5

The dimension-`0` case of Corollary 3.5: if `A` has dimension `0`, then its image `A♯` under the
special bijection lies in `KΔ`. Here `dim` is Section 2's `dimDef` (Remark 2.21 (a)), and the
statement holds for every special bijection `T` on `A` with `T(A)` an `RV`-pullback, in particular
for the one of Corollary 3.5.

The proof: by the cited rank characterization of `dim_VF` (`VFDimRankBound`), each point of a
fiber of dimension `0` of a `K`-partition of `A` has its coordinates in `dcl_T(K ∪ Δ ∪ c)`, for the
finitely many parameters `c` of the partition. If a point of `T(A)` had a coordinate outside `KΔ`,
that coordinate would not be frozen, so `T(A)` would contain the whole `rv`-disc around it; its
points are values of `T` at points of `A`, so they would lie in `dcl_T(K ∪ Δ ∪ s₁)` for a finite
`s₁`, and so would the maximal ideal, against statement (*) of Section 2 (cited `TermContinuity`).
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

/-- A maximum of dimensions equal to `0`: every set has dimension `0`. -/
theorem projectionDimension_eq_zero_of_maxDim {n : ℕ} {A : Set (Fin n → M)}
    {Sx : (Fin n → M) → Set (Fin n → M)} (h : maxDim A Sx = 0) {x : Fin n → M} (hx : x ∈ A) :
    projectionDimension (Sx x) = 0 := by
  unfold maxDim at h
  have hmem : projectionDimension (Sx x) ∈ (Finset.range (n + 1)).filter
      (fun k => ∃ x ∈ A, projectionDimension (Sx x) = k) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (projectionDimension_le_arity _)), x, hx, rfl⟩
  have := Finset.le_max hmem
  rw [h] at this
  exact Nat.le_zero.mp (WithBot.coe_le_coe.mp this)

/-- **Points of a set of dimension `0`.** If `dim(A) = 0`, there are finitely many parameters `c`
such that every coordinate of every point of `A` lies in `dcl_T(K ∪ Δ ∪ c)`. Assumes the cited
`VFDimRankBound`. -/
theorem exists_params_of_dimDef_eq_zero (hrank : D.VFDimRankBound) {n : ℕ}
    {A : Set (Fin n → M)} (hdim : D.dimDef A = 0) :
    ∃ s : Finset M, ∀ x ∈ A, ∀ i, x i ∈ (D.dclKΔ s : Set M) := by
  unfold dimDef at hdim
  by_cases hne : Nonempty (D.KPartition A)
  swap
  · rw [dif_neg hne] at hdim; exact absurd hdim (by decide)
  rw [dif_pos hne] at hdim
  set P := hne.some with hP
  refine ⟨(Finset.univ.image P.c), fun x hx i => ?_⟩
  -- the fiber of `x`, with the parameters `p(x), c`
  let c' : Fin (P.m + P.q) → M := Fin.append (P.p x) P.c
  let θ : FForm L (n + (P.m + P.q)) 0 := P.φ.rename (Fin.cast (Nat.add_assoc n P.m P.q)) id
  have hreal : ∀ x', (letI := D.toLTKStructure; θ.Realize (Fin.append x' c') Fin.elim0) ↔
      P.p x' = P.p x := by
    intro x'
    letI := D.toLTKStructure
    rw [FForm.realize_rename, Function.comp_id, ← Fin.append_assoc]
    exact P.fib x x'
  have hset : {x' | letI := D.toLTKStructure; θ.Realize (Fin.append x' c') Fin.elim0} =
      P.fiber x := by
    rw [P.fiber_eq hx]
    exact Set.ext hreal
  have hdim0 : projectionDimension (P.fiber x) = 0 :=
    projectionDimension_eq_zero_of_maxDim hdim hx
  let e : Fin 1 ↪ Fin n := ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩
  have hcl : x i ∈ Substructure.closure L (Set.range c' ∪ (fun j => x (e j)) '' Set.Iio 0) := by
    by_contra hni
    have hd := hrank θ (P.isTΓ.rename _ _) c' x e ((hreal x).mpr rfl) (fun j => by
      rw [Fin.fin_one_eq_zero j]; exact hni)
    rw [hset, hdim0] at hd
    exact absurd hd (by decide)
  refine (Substructure.closure_le.mpr ?_) hcl
  rintro z (⟨k, rfl⟩ | ⟨j, hj, -⟩)
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [c', Fin.append_left]
      exact D.KΔ_subset_dclKΔ _ (P.mem x k)
    · simp only [c', Fin.append_right]
      exact D.subset_dclKΔ _ (by simp)
  · exact absurd hj (by simp [Fin.fin_one_eq_zero j])

/-- **The paragraph after Corollary 3.5.** If `dim(A) = 0` and `T` is a special bijection on `A`
with `A♯ = T(A)` an `RV`-pullback, then `A♯` is a set in `KΔ`: every coordinate of every point of
`A♯` lies in `KΔ`.

Assumes the cited hypotheses of Remark 2.21 (a) in Section 2 (`TermContinuity`, through statement
(*), and `VFDimRankBound`), besides the standing hypotheses of Corollary 3.5 other than Yin I,
Corollary 5.6, which is not used. -/
theorem cor_3_5_dim_zero {Tconvex : (convexLanguage L).Theory}
    (hTc : TConvexQE hT Tconvex) (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    (hS : TKClosed D S) (hSΓ : ∃ s ∈ S, s ≠ 0 ∧ |D.vv s| ≠ 1) {κ : Cardinal.{u}}
    (hsat : letI := D.toLTKStructure; SaturatedExtension.IsSat (L := LTK L) M κ)
    (hSκ : Cardinal.mk S < κ) (hcont : TermContinuity hT) (hrank : D.VFDimRankBound) {n : ℕ}
    {A : Set (Fin n → M)} (hA : D.TKDef S A) (hdim : D.dimDef A = 0) {ℓ : ℕ}
    {Tch : List (SComp M (n + ℓ))} (hT' : D.Valid S (padTo ℓ A) Tch)
    (hpb : D.IsRVPullback (D.chainFun Tch '' padTo ℓ A)) :
    ∀ z ∈ D.chainFun Tch '' padTo ℓ A, ∀ j, z j ∈ D.KΔ := by
  have hmax : D.MaxIdealNotInDcl := maxIdealNotInDcl_of_base hTc hres hval hS hSΓ hsat hSκ hcont
  obtain ⟨sc, hsc⟩ := exists_params_of_dimDef_eq_zero hrank hdim
  obtain ⟨s₀, -, -, hcs⟩ := exists_finset_params hT' hA
  set s₁ : Finset M := s₀ ∪ sc
  have hch : D.TKFunV (s₀ : Set M) (D.chainFun Tch) := tkFunV_chainFun_of hcs
  intro z hz j
  by_contra hzj
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, rfl⟩ := hz
  set z := D.chainFun Tch (padPt ℓ x₀) with hzdef
  have hzA : z ∈ D.chainFun Tch '' padTo ℓ A := ⟨_, ⟨x₀, hx₀, rfl⟩, rfl⟩
  have hz0 : z j ≠ 0 := fun h0 => hzj (by rw [h0]; exact D.zero_mem_KΔ)
  -- the coordinate `j` is not frozen, so the whole `rv`-disc is in `T(A)`
  obtain ⟨F, hF⟩ := hpb z hzA
  have hjF : j ∉ F := by
    intro hj
    have : z ∈ D.rvPolydisc (D.lgv z) F := hF ▸ ⟨hzA, rfl⟩
    apply hzj
    rw [this.2 j hj]
    exact D.lg_mem_KΔ _
  have hdisc : ∀ t, D.lg t = D.lg (z j) → t ∈ (D.dclKΔ (s₁ : Set M) : Set M) := by
    intro t ht
    have hmem : Function.update z j t ∈ D.rvPolydisc (D.lgv z) F := by
      refine ⟨funext fun i => ?_, fun i hi => ?_⟩
      · by_cases hij : i = j
        · subst hij; simp [lgv, ht]
        · simp [lgv, Function.update_of_ne hij]
      · have hij : i ≠ j := fun e => hjF (e ▸ hi)
        rw [Function.update_of_ne hij]
        have : z ∈ D.rvPolydisc (D.lgv z) F := hF ▸ ⟨hzA, rfl⟩
        exact this.2 i hi
    rw [← hF] at hmem
    obtain ⟨_, ⟨xt, hxt, rfl⟩, hxe⟩ := hmem.1
    have htv : t = D.chainFun Tch (padPt ℓ xt) j := by rw [hxe]; simp
    -- `t` is definable over `s₀` and the coordinates of `xt`
    set P : Set M := (s₀ : Set M) ∪ Set.range xt
    have hdef : D.TKDef P {v : Fin 1 → M | v 0 = t} := by
      have hG : D.TKFun1 P fun x : Fin n → M => D.chainFun Tch (padPt ℓ x) j :=
        TKDef.mono (((tkFunV_padPt ℓ).comp hch).coord j) Set.subset_union_left
      have hc : D.TKFunV P fun _ : Fin 1 → M => xt :=
        tkFunV_of_coords fun i => tkFun1_const (Or.inr ⟨i, rfl⟩)
      refine (tkDef_eq (tkFun1_var 0) (hG.comp_vecV hc)).congr ?_
      ext v
      simp only [Set.mem_ofPred_eq]
      rw [← htv]
    have ht' := mem_tkClosure_of_tkDef hTc hres hval hdef
    have hPsub : P ⊆ (D.dclKΔ (s₁ : Set M) : Set M) := by
      refine Set.union_subset ?_ ?_
      · exact fun y hy => D.subset_dclKΔ _ (Finset.mem_coe.mpr (Finset.mem_union_left _ hy))
      · rintro _ ⟨i, rfl⟩
        exact D.dclKΔ_mono (Finset.coe_subset.mpr Finset.subset_union_right) (hsc xt hxt i)
    exact tkClosure_le hPsub (tkClosed_dclKΔ _) ht'
  -- the maximal ideal would be in `dcl_T(K ∪ Δ ∪ s₁)`
  obtain ⟨ε, hε, hεn⟩ := hmax s₁ s₁.finite_toSet
  set w := D.lg (z j)
  have hw0 : w ≠ 0 := D.lg_ne_zero hz0
  have hwpos : 0 < |D.vv w| := abs_pos.mpr (D.vv_ne_zero w hw0)
  have he : ε * w + w ∈ (D.dclKΔ (s₁ : Set M) : Set M) := by
    refine hdisc _ ?_
    rw [(D.lg_add_eq_iff hw0).mpr, D.lg_lg]
    rw [D.abs_vv_mul]
    calc |D.vv ε| * |D.vv w| < 1 * |D.vv w| := mul_lt_mul_of_pos_right hε hwpos
      _ = |D.vv w| := one_mul _
  have hC : LClosed L (D.dclKΔ (s₁ : Set M) : Set M) := lClosed_closure _
  have hwm : w ∈ (D.dclKΔ (s₁ : Set M) : Set M) := D.KΔ_subset_dclKΔ _ (D.lg_mem_KΔ _)
  have hε' : ε = (ε * w + w - w) / w := by field_simp; ring
  exact hεn (hε' ▸ LClosed.div_mem D.interprets_terms hC
    (LClosed.sub_mem D.interprets_terms hC he hwm) hwm)

end TKVFModel

end PseudoExp.Section2
