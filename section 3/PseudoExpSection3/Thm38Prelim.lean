module

public import PseudoExpSection3.Lemma37
public import PseudoExpSection2.GenericPoint
public import PseudoExpSection2.NewPointExtension
public import PseudoExpSection2.KEmbedding

/-!
# Preliminaries for Theorem 3.8

* `isSat_mono`, `TKClosed.infinite`, `Hyp34.maxIdealNotInDcl`: the base `S` is infinite, so the
  model is `ω`-saturated, and statement (*) of Section 2 holds: the maximal ideal is not contained
  in `dcl_T(K ∪ Δ ∪ s)` for finite `s` (Section 2, `maxIdealNotInDcl_of_isSat`, with the extension
  `hasNewPointExtension`; it assumes the cited `TermContinuity`). The base case of Theorem 3.8 uses
  it where the paper says that `T(ran λ)` has dimension `0`.
* `tkClosed_dclKΔ`: `dcl_T(K ∪ Δ ∪ s)` is closed under `L_TK`, since `vv`, `ac`, `π`, `exp`, `log`
  take values in `K ∪ Δ ∪ {0}`.
* `Valid.restrict`: a special bijection valid on `A` is valid on any part of `A` that is a union of
  polydiscs of `A`.
* `prodK X m`: the product `X × KΔ^m`; an `RV`-pullback if `X` is, with the `KΔ`-coordinates frozen.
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

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] {D : SignedValuedData M}

theorem vv_pow (x : M) (n : ℕ) : D.vv (x ^ n) = D.vv x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, D.vv_one]
  | succ n ih => rw [pow_succ, D.vv_mul, ih, pow_succ]

/-! ### Restriction to a union of polydiscs -/

variable {N : ℕ}

/-- `A'` is a union of polydiscs of `A`: a point of `A` with the `lg`-data of a point of `A'` is
in `A'`. -/
@[expose] def Saturated (A' A : Set (Fin N → M)) : Prop :=
  A' ⊆ A ∧ ∀ y ∈ A', ∀ y' ∈ A, D.lgv y' = D.lgv y → y' ∈ A'

theorem Saturated.frozen_eq {A' A : Set (Fin N → M)} (h : D.Saturated A' A) {x : Fin N → M}
    (hx : x ∈ A') : D.frozen A' (D.lgv x) = D.frozen A (D.lgv x) := by
  ext i
  exact ⟨fun hi y hy hl => hi y (h.2 x hx y hy hl) hl, fun hi y hy hl => hi y (h.1 hy) hl⟩

theorem Saturated.mem_rvHull {A' A : Set (Fin N → M)} (h : D.Saturated A' A) {z : Fin N → M}
    (hz : z ∈ D.rvHull A') : z ∈ D.rvHull A ∧ D.hullPolydisc A' z = D.hullPolydisc A z := by
  obtain ⟨x, hx, hl, hfr⟩ := hz
  have hfeq := h.frozen_eq hx
  refine ⟨⟨x, h.1 hx, hl, by rwa [← hfeq]⟩, ?_⟩
  simp only [hullPolydisc, hl, hfeq]

theorem GeoComp.restrict {A' A : Set (Fin N → M)} {c : SComp M N} (hc : D.GeoComp A c)
    (h : D.Saturated A' A) : D.GeoComp A' c where
  slot_ne := hc.slot_ne
  slot_zero z hz := hc.slot_zero z (h.1 hz)
  locus_sat z hz hzH := by
    rw [(h.mem_rvHull hzH).2]
    exact hc.locus_sat z hz (h.mem_rvHull hzH).1
  not_frozen z hz hzH := by
    obtain ⟨x, hx, hl, hfr⟩ := hzH
    have hzA : z ∈ D.rvHull A := (h.mem_rvHull ⟨x, hx, hl, hfr⟩).1
    rw [hl, h.frozen_eq hx, ← hl]
    exact hc.not_frozen z hz hzA
  focus_dep := hc.focus_dep
  focus_mem z hz hzH := hc.focus_mem z hz (h.mem_rvHull hzH).1

theorem Saturated.image {A' A : Set (Fin N → M)} {c : SComp M N} (hc : D.GeoComp A c)
    (h : D.Saturated A' A) : D.Saturated (D.compFun c '' A') (D.compFun c '' A) := by
  refine ⟨Set.image_mono h.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ hl
  exact ⟨x', h.2 x hx x' hx' (hc.lgv_eq_of_lgv_compFun_eq hx' (h.1 hx) hl), rfl⟩

end SignedValuedData

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M}

open Classical

variable {S : Set M}

/-! ### The base is infinite; statement (*) -/

theorem TKClosed.infinite (hS : TKClosed D S) (hSΓ : ∃ s ∈ S, s ≠ 0 ∧ |D.vv s| ≠ 1) :
    S.Infinite := by
  obtain ⟨s, hs, hs0, hs1⟩ := hSΓ
  have hpow : ∀ n : ℕ, s ^ n ∈ S := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact LClosed.one_mem D.interprets_terms hS.closed
    | succ n ih => rw [pow_succ]; exact LClosed.mul_mem D.interprets_terms hS.closed ih hs
  have hpos : 0 < |D.vv s| := abs_pos.mpr (D.vv_ne_zero s hs0)
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => s ^ n) (fun n n' h => ?_) hpow
  have h' : |D.vv s| ^ n = |D.vv s| ^ n' := by
    have := congrArg (fun x => |D.vv x|) h
    simpa only [D.vv_pow, abs_pow] using this
  exact pow_right_injective₀ hpos hs1 h'

theorem Hyp34.aleph0_lt (H : D.Hyp34 S) {κ : Cardinal.{u}} (hSκ : Cardinal.mk S < κ) :
    Cardinal.aleph0 < κ :=
  lt_of_le_of_lt (Cardinal.infinite_iff.mp (TKClosed.infinite H.closed H.gamma).to_subtype) hSκ

/-- **Statement (*)** of Section 2, in our saturated model: for finite `s`, the maximal ideal is not
contained in `dcl_T(K ∪ Δ ∪ s)`. Assumes the cited hypotheses of Theorem 2.13 and the cited
`TermContinuity` (through Section 2's `hasNewPointExtension`); Yin I, Corollary 5.6 is not used. -/
theorem maxIdealNotInDcl_of_base {Tconvex : (convexLanguage L).Theory}
    (hTc : TConvexQE hT Tconvex) (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    (hS : TKClosed D S) (hSΓ : ∃ s ∈ S, s ≠ 0 ∧ |D.vv s| ≠ 1) {κ : Cardinal.{u}}
    (hsat : letI := D.toLTKStructure; SaturatedExtension.IsSat (L := LTK L) M κ)
    (hSκ : Cardinal.mk S < κ) (hcont : TermContinuity hT) : D.MaxIdealNotInDcl := by
  let _ := D.toLTKStructure
  have hκ : Cardinal.aleph0 < κ :=
    lt_of_le_of_lt (Cardinal.infinite_iff.mp (TKClosed.infinite hS hSΓ).to_subtype) hSκ
  exact D.maxIdealNotInDcl_of_isSat (isSat_mono hsat hκ.le)
    (D.hasNewPointExtension hTc hres hval hcont)

/-- **Statement (*)** under the standing hypotheses `Hyp34` (see `maxIdealNotInDcl_of_base`). -/
theorem Hyp34.maxIdealNotInDcl (H : D.Hyp34 S) (hcont : TermContinuity hT) :
    D.MaxIdealNotInDcl := by
  obtain ⟨Tc, hTc⟩ := H.tconvex
  obtain ⟨κ, hsat, hSκ⟩ := H.sat
  exact maxIdealNotInDcl_of_base hTc H.res H.val H.closed H.gamma hsat hSκ hcont

/-- `dcl_T(K ∪ Δ ∪ s)` is closed under the symbols of `L_TK`. -/
theorem tkClosed_dclKΔ (s : Set M) : TKClosed D (D.dclKΔ s : Set M) := by
  have hC : LClosed L (D.dclKΔ s : Set M) := lClosed_closure _
  have h0 : (0 : M) ∈ (D.dclKΔ s : Set M) := LClosed.zero_mem D.interprets_terms hC
  have hK : ∀ x ∈ D.K, x ∈ (D.dclKΔ s : Set M) := fun x hx => D.K_subset_dclKΔ s hx
  refine ⟨⟨hC, fun x _ => ?_, fun x _ => ?_⟩, fun x _ => ?_, fun x _ => ?_, fun x _ => ?_⟩
  · by_cases hx : x ∈ D.K
    · exact hK _ (D.exp_mem x hx)
    · rw [D.exp_of_not_mem x hx]; exact h0
  · by_cases hx : x ∈ D.K
    · exact hK _ (D.log_mem x hx)
    · rw [D.log_of_not_mem x hx]; exact h0
  · by_cases hx : x = 0
    · rw [hx, D.vv_zero]; exact h0
    · exact hK _ (D.vv_mem x hx)
  · by_cases hx : x = 0
    · rw [hx, D.ac_zero]; exact h0
    · exact hK _ (D.ac_mem x hx)
  · by_cases hx : x ∈ D.K
    · exact D.π_mem_dclKΔ s hx
    · rw [D.π_of_not_mem x hx]; exact h0

/-! ### Restriction of a special bijection -/

theorem IsComp.restrict {A' A : Set (Fin N → M)} {c : SComp M N} (hc : D.IsComp S A c)
    (h : D.Saturated A' A) : D.IsComp S A' c where
  toGeoComp := hc.toGeoComp.restrict h
  def_locus := hc.def_locus
  def_focus := hc.def_focus
  local_def z hz hzH := by
    obtain ⟨hzA, hpeq⟩ := h.mem_rvHull hzH
    obtain ⟨μ, h1, h2, h3, h4⟩ := hc.local_def z hz hzA
    refine ⟨μ, fun y hy => h1 y ⟨hpeq ▸ hy.1, h.1 hy.2⟩, ?_, ?_, ?_⟩
    · rw [hpeq]; exact h2
    · rw [hpeq]; exact h3
    · rw [hpeq]; exact h4

/-- A special bijection valid on `A` is valid on a union of polydiscs of `A`. -/
theorem Valid.restrict {A' A : Set (Fin N → M)} {cs : List (SComp M N)} (hcs : D.Valid S A cs)
    (h : D.Saturated A' A) : D.Valid S A' cs := by
  induction cs generalizing A A' with
  | nil => trivial
  | cons c cs ih => exact ⟨hcs.1.restrict h, ih hcs.2 (h.image hcs.1.toGeoComp)⟩

/-! ### Products with `KΔ^m` -/

variable (D) in
/-- `X × KΔ^m`. -/
@[expose] def prodK {K : ℕ} (X : Set (Fin K → M)) (m : ℕ) : Set (Fin (K + m) → M) :=
  {v | (fun i => v (Fin.castAdd m i)) ∈ X ∧ ∀ j, D.lg (v (Fin.natAdd K j)) = v (Fin.natAdd K j)}

theorem tkDef_prodK {K : ℕ} {X : Set (Fin K → M)} (hX : D.TKDef S X) (m : ℕ) :
    D.TKDef S (D.prodK X m) := by
  have h1 : D.TKDef S {v : Fin (K + m) → M | (fun i => v (Fin.castAdd m i)) ∈ X} :=
    hX.preimage_comp (Fin.castAdd m)
  have h2 : D.TKDef S {v : Fin (K + m) → M | ∀ j, D.lg (v (Fin.natAdd K j)) = v (Fin.natAdd K j)} :=
    (tkDef_iInter fun j => tkDef_eq (tkFun1_var (Fin.natAdd K j)).lg
      (tkFun1_var (Fin.natAdd K j))).congr (by ext v; simp)
  exact (h1.inter h2).congr rfl

theorem isRVPullback_prodK {K : ℕ} {X : Set (Fin K → M)} (hX : D.IsRVPullback X) (m : ℕ) :
    D.IsRVPullback (D.prodK X m) := by
  rintro v ⟨hvX, hvK⟩
  obtain ⟨F, hF⟩ := hX _ hvX
  refine ⟨Fin.castAdd m '' F ∪ Set.range (Fin.natAdd K), ?_⟩
  ext z
  constructor
  · rintro ⟨⟨hzX, hzK⟩, hl⟩
    have hl' : D.lgv (fun i => z (Fin.castAdd m i)) = D.lgv (fun i => v (Fin.castAdd m i)) :=
      funext fun i => congrFun hl (Fin.castAdd m i)
    have hzF : (fun i => z (Fin.castAdd m i)) ∈ D.rvPolydisc
        (D.lgv (fun i => v (Fin.castAdd m i))) F := hF ▸ ⟨hzX, hl'⟩
    refine ⟨hl, ?_⟩
    rintro q (⟨i, hi, rfl⟩ | ⟨j, rfl⟩)
    · exact hzF.2 i hi
    · show z (Fin.natAdd K j) = D.lg (v (Fin.natAdd K j))
      rw [← hzK j]
      exact congrFun hl (Fin.natAdd K j)
  · rintro ⟨hl, hfr⟩
    have hl' : D.lgv (fun i => z (Fin.castAdd m i)) = D.lgv (fun i => v (Fin.castAdd m i)) :=
      funext fun i => congrFun hl (Fin.castAdd m i)
    have hzX : (fun i => z (Fin.castAdd m i)) ∈ X := by
      have : (fun i => z (Fin.castAdd m i)) ∈ D.rvPolydisc
          (D.lgv (fun i => v (Fin.castAdd m i))) F :=
        ⟨hl', fun i hi => hfr _ (Or.inl ⟨i, hi, rfl⟩)⟩
      rw [← hF] at this
      exact this.1
    refine ⟨⟨hzX, fun j => ?_⟩, hl⟩
    rw [hfr _ (Or.inr ⟨j, rfl⟩)]
    exact D.lg_lg _

end TKVFModel

end PseudoExp.Section2
