module

public import PseudoExpSection4.ContrPullback

/-!
# Standard contractions: change of base and fibers over leading coordinates

* `IsStep.mono`, `ContrVal.mono`: a standard contraction over `S` is one over any `S' ⊇ S`.
* `fibK Z d`: the fiber of `Z ⊆ VF^{l+k} × KΔ^q` over `d ∈ VF^l`.
* `Hyp4X.contrVal_fibK`: the first `k` steps of a standard contraction of `Z` (on the last `k`
  `VF`-coordinates) restrict to a standard contraction of each fiber `fibK Z d`, over `𝕊⟨d⟩`; the
  rest is a standard contraction of the `k` times contracted set. This is the general form of
  `Hyp4X.contrVal_fib2`.
* `Hyp4X.fiber_compare`: if the fibers over every `d` have standard contractions with the same
  class, so have the sets (Lemma 4.21 after the first `k` steps).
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

/-! ### Change of base -/

theorem IsStep.mono {S' : Set M} {n₀ m r : ℕ} {A : Set (Fin (n₀ + 1 + m) → M)}
    {g : (Fin n₀ → M) → (Fin (m + 1) → M) → M}
    {h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin r → M)} (hs : D.IsStep S A g h)
    (hSS : S ⊆ S') : D.IsStep S' A g h :=
  ⟨hs.tkFun.mono' hSS, hs.inj, hs.hK, hs.pb⟩

theorem ContrVal.mono {S' : Set M} {Vd : VdDEuler D} (hSS : S ⊆ S') {n m : ℕ}
    {Fl : Finset (Fin m)} {A : Set (Fin (n + m) → M)} {c : DimEuler2}
    (hc : ContrVal S Vd n m Fl A c) : ContrVal S' Vd n m Fl A c := by
  induction hc with
  | nil Fl A => exact ContrVal.nil Fl A
  | cons hstep _ ih => exact ContrVal.cons (hstep.mono hSS) ih

/-! ### Fibers over the leading `VF`-coordinates -/

section FibK

variable {l k q : ℕ}

/-- The point of `VF^{l+k} × KΔ^q` over `d ∈ VF^l`. -/
def insK (d : Fin l → M) (w : Fin (k + q) → M) : Fin (l + k + q) → M :=
  Fin.append (Fin.append d fun i => w (Fin.castAdd q i)) fun j => w (Fin.natAdd k j)

/-- The fiber of `Z ⊆ VF^{l+k} × KΔ^q` over `d ∈ VF^l`. -/
def fibK (Z : Set (Fin (l + k + q) → M)) (d : Fin l → M) : Set (Fin (k + q) → M) :=
  {w | insK d w ∈ Z}

theorem tkFunV_insK (d : Fin l → M) :
    D.TKFunV (tkClosure D (S ∪ Set.range d)) (insK (k := k) (q := q) d) := by
  refine tkFunV_of_coords fun z => ?_
  refine Fin.addCases (fun p => ?_) (fun j => ?_) z
  · simp only [insK, Fin.append_left]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) p
    · simp only [Fin.append_left]
      exact tkFun1_const (subset_tkClosure _ (Or.inr ⟨i, rfl⟩))
    · simp only [Fin.append_right]; exact tkFun1_var _
  · simp only [insK, Fin.append_right]; exact tkFun1_var _

theorem tkDef_fibK {Z : Set (Fin (l + k + q) → M)} (hZ : D.TKDef S Z) (d : Fin l → M) :
    D.TKDef (tkClosure D (S ∪ Set.range d)) (fibK Z d) :=
  (tkFunV_insK d).preimage (hZ.mono (fun _ h => subset_tkClosure _ (Or.inl h)))

theorem insK_append (d : Fin l → M) (b : Fin k → M) (c : Fin q → M) :
    insK d (Fin.append b c) = Fin.append (Fin.append d b) c := by
  funext z
  refine Fin.addCases (fun p => ?_) (fun j => ?_) z
  · simp only [insK, Fin.append_left]
  · simp only [insK, Fin.append_right]

theorem vfib_fibK (Z : Set (Fin (l + k + q) → M)) (d : Fin l → M) (b : Fin k → M) :
    vfib (fibK Z d) b = vfib Z (Fin.append d b) := by
  ext c
  simp only [vfib, fibK, Set.mem_setOf_eq, insK_append]

theorem kTail_fibK {Z : Set (Fin (l + k + q) → M)} (hK : D.KTail Z) (d : Fin l → M) :
    D.KTail (fibK Z d) := fun b c hc => hK _ c (by rwa [vfib_fibK] at hc)

theorem fib0_fibK (Z : Set (Fin (l + 0 + q) → M)) (d : Fin l → M) :
    fib0 (fibK Z d) = vfib (n := l) (m := q) Z d := by
  rw [fib0, vfib_fibK]
  congr 1
  funext i
  refine Fin.addCases (fun p => ?_) (fun p => p.elim0) i
  simp

end FibK

section FibKStep

variable {l k q r : ℕ}

theorem insK_snoc (d : Fin l → M) (b : Fin k → M) (y : Fin (q + 1) → M) :
    insK (k := k + 1) (q := q) d (Fin.append (Fin.snoc b (y 0)) (Fin.tail y)) =
      Fin.append (Fin.snoc (Fin.append d b) (y 0)) (Fin.tail y) := by
  rw [insK_append]
  congr 1
  funext p
  refine Fin.lastCases ?_ (fun p => ?_) p
  · show Fin.append d (Fin.snoc b (y 0)) (Fin.natAdd l (Fin.last k)) =
      Fin.snoc (α := fun _ => M) (Fin.append d b) (y 0) (Fin.last (l + k))
    rw [Fin.append_right, Fin.snoc_last, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) p
    · have e1 : (Fin.castSucc (Fin.castAdd k i) : Fin (l + k + 1)) = Fin.castAdd (k + 1) i :=
        Fin.ext rfl
      rw [e1, Fin.append_left, Fin.append_left]
    · have e1 : (Fin.castSucc (Fin.natAdd l i) : Fin (l + k + 1)) = Fin.natAdd l i.castSucc :=
        Fin.ext rfl
      rw [e1, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

theorem fib1_fibK (Z : Set (Fin (l + k + 1 + q) → M)) (d : Fin l → M) (b : Fin k → M) :
    fib1 (fibK (k := k + 1) Z d) b = fib1 (n₀ := l + k) Z (Fin.append d b) := by
  ext y
  simp only [fib1, fibK, Set.mem_setOf_eq, insK_snoc]

/-- A step read on the fiber over `d`. -/
def gK (g : (Fin (l + k) → M) → (Fin (q + 1) → M) → M) (d : Fin l → M) :
    (Fin k → M) → (Fin (q + 1) → M) → M := fun b y => g (Fin.append d b) y

/-- A step read on the fiber over `d`. -/
def hK' (h : (Fin (l + k) → M) → (Fin (q + 1) → M) → (Fin r → M)) (d : Fin l → M) :
    (Fin k → M) → (Fin (q + 1) → M) → (Fin r → M) := fun b y => h (Fin.append d b) y

theorem cfib_fibK (Z : Set (Fin (l + k + 1 + q) → M))
    (g : (Fin (l + k) → M) → (Fin (q + 1) → M) → M)
    (h : (Fin (l + k) → M) → (Fin (q + 1) → M) → (Fin r → M)) (d : Fin l → M) (b : Fin k → M) :
    D.cfib (fibK (k := k + 1) Z d) (gK g d) (hK' h d) b = D.cfib Z g h (Fin.append d b) := by
  simp only [cfib, fib1_fibK]
  rfl

theorem contr_fibK (Z : Set (Fin (l + k + 1 + q) → M))
    (g : (Fin (l + k) → M) → (Fin (q + 1) → M) → M)
    (h : (Fin (l + k) → M) → (Fin (q + 1) → M) → (Fin r → M)) (d : Fin l → M) :
    D.contr (fibK (k := k + 1) Z d) (gK g d) (hK' h d) = fibK (D.contr Z g h) d := by
  ext x
  show _ ∈ D.cfib (fibK (k := k + 1) Z d) (gK g d) (hK' h d) _ ↔ _
  rw [cfib_fibK]
  show _ ↔ (fun j => insK d x (Fin.natAdd (l + k) j)) ∈
    D.cfib Z g h (fun i => insK d x (Fin.castAdd (q + 1 + r + 1) i))
  simp only [insK, Fin.append_left, Fin.append_right]

theorem isStep_fibK {Z : Set (Fin (l + k + 1 + q) → M)}
    {g : (Fin (l + k) → M) → (Fin (q + 1) → M) → M}
    {h : (Fin (l + k) → M) → (Fin (q + 1) → M) → (Fin r → M)} (hstep : D.IsStep S Z g h)
    (d : Fin l → M) :
    D.IsStep (tkClosure D (S ∪ Set.range d)) (fibK (k := k + 1) Z d) (gK g d) (hK' h d) := by
  refine ⟨?_, fun b => ?_, fun b y hy => ?_, fun b => ?_⟩
  · have hφ : D.TKFunV (tkClosure D (S ∪ Set.range d)) fun x : Fin (k + (q + 1)) → M =>
        (Fin.append (Fin.append d fun i => x (Fin.castAdd (q + 1) i))
          (fun j => x (Fin.natAdd k j)) : Fin (l + k + (q + 1)) → M) :=
      tkFunV_insK d
    convert hφ.comp (TKFunV.mono' hstep.tkFun (fun _ h => subset_tkClosure _ (Or.inl h)))
      using 1
    funext x
    simp only [Function.comp_apply, stepMap, gK, hK', Fin.append_left, Fin.append_right]
  · rw [fib1_fibK]; exact hstep.inj _
  · rw [fib1_fibK] at hy; exact hstep.hK _ y hy
  · rw [fib1_fibK]; exact hstep.pb _

end FibKStep

/-- **The first `k` steps restrict to the fibers.** A standard contraction of
`Z ⊆ VF^{l+k} × KΔ^q` is, after its first `k` steps, a standard contraction of a set
`Zk ⊆ VF^l × KΔ^{q₁}`; and the first `k` steps restrict, over `𝕊⟨d⟩`, to a standard contraction
of `fibK Z d` whose class is that of the fiber of `Zk` over `d`. -/
theorem Hyp4X.contrVal_fibK (H : D.Hyp4X S) :
    ∀ (k : ℕ) {l q : ℕ} {Fl : Finset (Fin q)} {Z : Set (Fin (l + k + q) → M)} {c : DimEuler2},
      D.TKDef S Z → D.KTail Z → ContrVal S H.vdd (l + k) q Fl Z c →
      ∃ (q₁ : ℕ) (Fl₁ : Finset (Fin q₁)) (Zk : Set (Fin (l + q₁) → M)),
        D.TKDef S Zk ∧ D.KTail Zk ∧ ContrVal S H.vdd l q₁ Fl₁ Zk c ∧
        ∀ d : Fin l → M, ContrVal (tkClosure D (S ∪ Set.range d)) H.vdd k q Fl (fibK Z d)
          (τG H.vdd Fl₁ (vfib Zk d))
  | 0, l, q, Fl, Z, c, hZ, hK, hc => by
    refine ⟨q, Fl, Z, hZ, hK, hc, fun d => ?_⟩
    have := ContrVal.nil (S := tkClosure D (S ∪ Set.range d)) (Vd := H.vdd) Fl (fibK Z d)
    rwa [fib0_fibK] at this
  | k + 1, l, q, Fl, Z, c, hZ, hK, hc => by
    obtain ⟨r, g, h, hstep, hrest⟩ := hc.cons_inv
    obtain ⟨q₁, Fl₁, Zk, hZk, hKk, hck, hfk⟩ := H.contrVal_fibK k (tkDef_contr hZ hstep)
      (kTail_contr Z g h) hrest
    refine ⟨q₁, Fl₁, Zk, hZk, hKk, hck, fun d => ?_⟩
    have h2 := hfk d
    rw [← contr_fibK] at h2
    exact ContrVal.cons (isStep_fibK hstep d) h2

/-- **Comparison over the leading coordinates**: if, for every `d`, the fibers of `Z` and `Z'`
over `d` have standard contractions (over `𝕊⟨d⟩`) with the same class, then so have `Z` and
`Z'`. -/
theorem Hyp4X.fiber_compare (H : D.Hyp4X S) (hF : VdDFamily H.vdd) {l k q q' : ℕ}
    {Fl : Finset (Fin q)} {Fl' : Finset (Fin q')} {Z : Set (Fin (l + k + q) → M)}
    {Z' : Set (Fin (l + k + q') → M)} (hZ : D.TKDef S Z) (hZ' : D.TKDef S Z') (hK : D.KTail Z)
    (hK' : D.KTail Z')
    (hfib : ∀ (d : Fin l → M) (c c' : DimEuler2),
      ContrVal (tkClosure D (S ∪ Set.range d)) H.vdd k q Fl (fibK Z d) c →
      ContrVal (tkClosure D (S ∪ Set.range d)) H.vdd k q' Fl' (fibK Z' d) c' → c = c')
    {c c' : DimEuler2} (hc : ContrVal S H.vdd (l + k) q Fl Z c)
    (hc' : ContrVal S H.vdd (l + k) q' Fl' Z' c') : c = c' := by
  obtain ⟨q₁, Fl₁, Zk, hZk, hKk, hck, hfk⟩ := H.contrVal_fibK k hZ hK hc
  obtain ⟨q₁', Fl₁', Zk', hZk', hKk', hck', hfk'⟩ := H.contrVal_fibK k hZ' hK' hc'
  exact H.lemma_4_21 hF l hZk hZk' hKk hKk' (fun d => hfib d _ _ (hfk d) (hfk' d)) hck hck'

end TKVFModel

end PseudoExp.Section2
