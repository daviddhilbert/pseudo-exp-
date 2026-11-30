module

public import PseudoExpSection4.Lemma421

/-!
# Corollary 4.22

`Hyp4X.cor_4_22`: let `f : A → B` be an `S`-definable bijection between `A ⊆ VF^{n₀+1} × KΔ^m`
and `B ⊆ VF^{n₀+1} × KΔ^{m'}` that is relatively unary in the last `VF`-coordinate (it keeps the
other `VF`-coordinates) and keeps the degree. Then any standard contractions of `A` and `B` that
contract that coordinate first have the same class in `𝒪 ⌞ 𝒪` (by Remark 4.12, they are related
by `isp`). In the paper the coordinate is `i` and the order `σ` has `σ(1) = i`; here the
coordinate contracted first is the last one, other orders being obtained by permuting the
coordinates.

The proof is the paper's: on each fiber over the other coordinates, Lemma 4.19 (with degrees,
`Hyp4X.τG_eq_of_bijOn`, over `𝕊⟨a⟩`) compares the contracted fibers, and Lemma 4.21 concludes.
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

/-- The class of a contracted fiber. -/
theorem Hyp4X.τG_cfib (H : D.Hyp4X S) {n₀ m r : ℕ} {Fl : Finset (Fin m)}
    {A : Set (Fin (n₀ + 1 + m) → M)} (hA : D.TKDef S A) (hK : D.KTail A)
    {g : (Fin n₀ → M) → (Fin (m + 1) → M) → M}
    {h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin r → M)} (hstep : D.IsStep S A g h)
    (a : Fin n₀ → M) :
    τG H.vdd (newFl Fl r) (D.cfib A g h a) =
      τG H.vdd ((Fl.map (Fin.succEmb m)).map (Fin.castAddEmb r)) (stepMap g h a '' fib1 A a) := by
  let H' := (H.change (S := S) (A := Set.range a) (Set.finite_range a)).toHyp4K
  have hX : D.TKDef (tkClosure D (S ∪ Set.range a)) (stepMap g h a '' fib1 A a) :=
    tkDef_image (tkDef_fib1 hA a) (tkFunV_stepMap_fiber hstep a)
  have hFlX : ∀ l ∈ (Fl.map (Fin.succEmb m)).map (Fin.castAddEmb r), l ≠ Fin.castAdd r 0 := by
    intro l hl
    simp only [Finset.mem_map, Fin.castAddEmb_apply, Fin.coe_succEmb] at hl
    obtain ⟨_, ⟨l', -, rfl⟩, rfl⟩ := hl
    intro e
    exact Fin.succ_ne_zero l' (Fin.castAdd_injective _ _ e)
  have := H'.τG_cmap0 hX (oneVFAt_stepF (g := g a) (fib1_KΔ hK a) (hstep.hK a)) hFlX
  rw [cfib, newFl_eq]
  exact this

/-- The split of a point of `VF^{n₀+1} × KΔ^m` into `(a, t, c)`. -/
theorem split_eq {n₀ m : ℕ} (x : Fin (n₀ + 1 + m) → M) :
    x = Fin.append (Fin.snoc (fun i => x (Fin.castAdd m i.castSucc)) (x (Fin.castAdd m (Fin.last n₀))))
      (fun l => x (Fin.natAdd (n₀ + 1) l)) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun l => ?_) j
  · simp only [Fin.append_left]
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp
  · simp

section FiberMap

variable {n₀ m m' : ℕ} {A : Set (Fin (n₀ + 1 + m) → M)} {B : Set (Fin (n₀ + 1 + m') → M)}
  {f : (Fin (n₀ + 1 + m) → M) → (Fin (n₀ + 1 + m') → M)}

/-- The map induced by `f` on the fibers over `a`. -/
def fibMap (f : (Fin (n₀ + 1 + m) → M) → (Fin (n₀ + 1 + m') → M)) (a : Fin n₀ → M)
    (y : Fin (m + 1) → M) : Fin (m' + 1) → M :=
  Fin.cons (f (Fin.append (Fin.snoc a (y 0)) (Fin.tail y)) (Fin.castAdd m' (Fin.last n₀)))
    fun l => f (Fin.append (Fin.snoc a (y 0)) (Fin.tail y)) (Fin.natAdd (n₀ + 1) l)

theorem fibMap_spec (hrel : ∀ x ∈ A, ∀ i : Fin n₀,
      f x (Fin.castAdd m' i.castSucc) = x (Fin.castAdd m i.castSucc))
    (a : Fin n₀ → M) {y : Fin (m + 1) → M} (hy : y ∈ fib1 A a) :
    f (Fin.append (Fin.snoc a (y 0)) (Fin.tail y)) =
      Fin.append (Fin.snoc a (fibMap f a y 0)) (Fin.tail (fibMap f a y)) := by
  rw [split_eq (f _)]
  congr 2
  funext i
  rw [hrel _ hy i]
  simp

theorem bijOn_fibMap (hbij : Set.BijOn f A B)
    (hrel : ∀ x ∈ A, ∀ i : Fin n₀,
      f x (Fin.castAdd m' i.castSucc) = x (Fin.castAdd m i.castSucc)) (a : Fin n₀ → M) :
    Set.BijOn (fibMap f a) (fib1 A a) (fib1 B a) := by
  refine ⟨fun y hy => ?_, fun y hy y' hy' e => ?_, fun z hz => ?_⟩
  · show Fin.append (Fin.snoc a (fibMap f a y 0)) (Fin.tail (fibMap f a y)) ∈ B
    rw [← fibMap_spec hrel a hy]
    exact hbij.mapsTo hy
  · have e1 := fibMap_spec hrel a hy
    have e2 := fibMap_spec hrel a hy'
    rw [e] at e1
    have := hbij.injOn hy hy' (e1.trans e2.symm)
    have hy0 : y 0 = y' 0 := by
      have := congrFun this (Fin.castAdd m (Fin.last n₀)); simpa using this
    have ht : Fin.tail y = Fin.tail y' := by
      funext l; have := congrFun this (Fin.natAdd (n₀ + 1) l); simpa using this
    rw [← Fin.cons_self_tail y, ← Fin.cons_self_tail y', hy0, ht]
  · obtain ⟨x, hx, hfx⟩ := hbij.surjOn hz
    have hxa : (fun i => x (Fin.castAdd m i.castSucc)) = a := by
      funext i
      rw [← hrel x hx i, hfx]
      simp
    refine ⟨(Fin.cons (x (Fin.castAdd m (Fin.last n₀))) (fun l => x (Fin.natAdd (n₀ + 1) l)) :
      Fin (m + 1) → M), ?_, ?_⟩
    · simp only [fib1, Set.mem_ofPred_eq, Fin.cons_zero, Fin.tail_cons]
      rw [← hxa, ← split_eq]; exact hx
    · have hx' : Fin.append (Fin.snoc a (x (Fin.castAdd m (Fin.last n₀))))
          (fun l => x (Fin.natAdd (n₀ + 1) l)) = x := by
        rw [← hxa, ← split_eq]
      simp only [fibMap, Fin.cons_zero, Fin.tail_cons, hx', hfx]
      simp only [Fin.append_left, Fin.snoc_last, Fin.append_right]
      exact Fin.cons_self_tail z

theorem tkFunV_fibMap (hf : D.TKFunV S f) (a : Fin n₀ → M) :
    D.TKFunV (tkClosure D (S ∪ Set.range a)) (fibMap f a) := by
  have hm : D.TKFunV (S ∪ Set.range a) fun y : Fin (m + 1) → M =>
      (Fin.append (Fin.snoc a (y 0)) (Fin.tail y) : Fin (n₀ + 1 + m) → M) := by
    refine tkFunV_of_coords fun j => ?_
    refine Fin.addCases (fun i => ?_) (fun l => ?_) j
    · simp only [Fin.append_left]
      induction i using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact tkFun1_var 0
      | cast i => simp only [Fin.snoc_castSucc]; exact tkFun1_const (Or.inr ⟨i, rfl⟩)
    · simp only [Fin.append_right, Fin.tail]; exact tkFun1_var _
  have h2 := hm.comp (TKFunV.mono' hf Set.subset_union_left)
  refine TKFunV.mono' ?_ (subset_tkClosure _)
  refine tkFunV_of_coords fun j => ?_
  refine Fin.cases ?_ (fun l => ?_) j
  · simp only [fibMap, Fin.cons_zero]; exact h2.coord _
  · simp only [fibMap, Fin.cons_succ]; exact h2.coord _

end FiberMap

/-- Inversion of a standard contraction with at least one `VF`-coordinate. -/
theorem ContrVal.cons_inv {Vd : VdDEuler D} {n₀ m : ℕ} {Fl : Finset (Fin m)}
    {A : Set (Fin (n₀ + 1 + m) → M)} {c : DimEuler2} (hc : ContrVal S Vd (n₀ + 1) m Fl A c) :
    ∃ (r : ℕ) (g : (Fin n₀ → M) → (Fin (m + 1) → M) → M)
      (h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin r → M)),
      D.IsStep S A g h ∧ ContrVal S Vd n₀ (m + 1 + r + 1) (newFl Fl r) (D.contr A g h) c := by
  cases hc with
  | cons hstep hrest => exact ⟨_, _, _, hstep, hrest⟩

set_option maxHeartbeats 1000000 in
/-- The fiber comparison in the proof of Corollary 4.22. -/
theorem Hyp4X.τG_fiber_eq_of_relUnary (H : D.Hyp4X S) {n₀ m m' r r' : ℕ}
    {Fl : Finset (Fin m)} {Fl' : Finset (Fin m')} {A : Set (Fin (n₀ + 1 + m) → M)}
    {B : Set (Fin (n₀ + 1 + m') → M)} (hA : D.TKDef S A) (hB : D.TKDef S B) (hKA : D.KTail A)
    (hKB : D.KTail B) {f : (Fin (n₀ + 1 + m) → M) → (Fin (n₀ + 1 + m') → M)}
    (hf : D.TKFunV S f) (hbij : Set.BijOn f A B)
    (hrel : ∀ x ∈ A, ∀ i : Fin n₀,
      f x (Fin.castAdd m' i.castSucc) = x (Fin.castAdd m i.castSucc))
    (hdeg : ∀ x ∈ A, deg Fl' (fun l => f x (Fin.natAdd (n₀ + 1) l)) =
      deg Fl (fun l => x (Fin.natAdd (n₀ + 1) l)))
    {g : (Fin n₀ → M) → (Fin (m + 1) → M) → M} {h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin r → M)}
    {g' : (Fin n₀ → M) → (Fin (m' + 1) → M) → M}
    {h' : (Fin n₀ → M) → (Fin (m' + 1) → M) → (Fin r' → M)}
    (hstep : D.IsStep S A g h) (hstep' : D.IsStep S B g' h') (a : Fin n₀ → M) :
    τG H.vdd (newFl Fl r) (D.cfib A g h a) = τG H.vdd (newFl Fl' r') (D.cfib B g' h' a) := by
  rw [H.τG_cfib hA hKA hstep a, H.τG_cfib hB hKB hstep' a]
  let H' := H.change (S := S) (A := Set.range a) (Set.finite_range a)
  have hfa := bijOn_fibMap hbij hrel a
  have hX : D.TKDef (tkClosure D (S ∪ Set.range a)) (stepMap g h a '' fib1 A a) :=
    tkDef_image (tkDef_fib1 hA a) (tkFunV_stepMap_fiber hstep a)
  have hY : D.TKDef (tkClosure D (S ∪ Set.range a)) (stepMap g' h' a '' fib1 B a) :=
    tkDef_image (tkDef_fib1 hB a) (tkFunV_stepMap_fiber hstep' a)
  obtain ⟨ginv, hginv, hginvb, hginvl⟩ := tkFunV_invOn (tkDef_fib1 hA a) hX H'.zero_mem
    (tkFunV_stepMap_fiber hstep a) ((hstep.inj a).bijOn_image)
  have hflags : ∀ {mm rr : ℕ} {G : Finset (Fin mm)},
      ∀ l ∈ (G.map (Fin.succEmb mm)).map (Fin.castAddEmb rr), l ≠ Fin.castAdd rr 0 := by
    intro mm rr G l hl
    simp only [Finset.mem_map, Fin.castAddEmb_apply, Fin.coe_succEmb] at hl
    obtain ⟨_, ⟨l', -, rfl⟩, rfl⟩ := hl
    intro e
    exact Fin.succ_ne_zero l' (Fin.castAdd_injective _ _ e)
  have hmap : D.TKFunV (tkClosure D (S ∪ Set.range a)) fun x => stepMap g' h' a (fibMap f a (ginv x)) :=
    (hginv.comp (tkFunV_fibMap hf a)).comp (tkFunV_stepMap_fiber hstep' a)
  have hb : Set.BijOn (fun x => stepMap g' h' a (fibMap f a (ginv x)))
      (stepMap g h a '' fib1 A a) (stepMap g' h' a '' fib1 B a) :=
    ((hstep'.inj a).bijOn_image.comp hfa).comp hginvb
  have hd : ∀ x ∈ stepMap g h a '' fib1 A a,
      deg ((Fl'.map (Fin.succEmb m')).map (Fin.castAddEmb r'))
        (stepMap g' h' a (fibMap f a (ginv x))) =
      deg ((Fl.map (Fin.succEmb m)).map (Fin.castAddEmb r)) x := by
    rintro _ ⟨y, hy, rfl⟩
    rw [show ginv (stepMap g h a y) = y from hginvl y hy]
    simp only [stepMap, deg_stepF]
    have e := hdeg _ hy
    rw [fibMap_spec hrel a hy] at e
    simp only [Fin.append_right] at e
    exact e
  have ho1 := oneVFAt_stepF (r := r) (g := g a) (h := h a) (fib1_KΔ hKA a) (hstep.hK a)
  have ho2 := oneVFAt_stepF (r := r') (g := g' a) (h := h' a) (fib1_KΔ hKB a) (hstep'.hK a)
  have hv0 : (Fin.castAdd r (0 : Fin (m + 1))).val = 0 := rfl
  have hv0' : (Fin.castAdd r' (0 : Fin (m' + 1))).val = 0 := rfl
  have key := H'.τG_eq_of_bijOn hX hY (hstep.pb a) (hstep'.pb a) hv0 ho1 hv0' ho2
    (hflags (G := Fl)) (hflags (G := Fl')) hmap hb hd
  exact key


/-- **Corollary 4.22** (in `𝒪 ⌞ 𝒪`). -/
theorem Hyp4X.cor_4_22 (H : D.Hyp4X S) (hF : VdDFamily H.vdd) {n₀ m m' : ℕ}
    {Fl : Finset (Fin m)} {Fl' : Finset (Fin m')} {A : Set (Fin (n₀ + 1 + m) → M)}
    {B : Set (Fin (n₀ + 1 + m') → M)} (hA : D.TKDef S A) (hB : D.TKDef S B) (hKA : D.KTail A)
    (hKB : D.KTail B) {f : (Fin (n₀ + 1 + m) → M) → (Fin (n₀ + 1 + m') → M)}
    (hf : D.TKFunV S f) (hbij : Set.BijOn f A B)
    (hrel : ∀ x ∈ A, ∀ i : Fin n₀,
      f x (Fin.castAdd m' i.castSucc) = x (Fin.castAdd m i.castSucc))
    (hdeg : ∀ x ∈ A, deg Fl' (fun l => f x (Fin.natAdd (n₀ + 1) l)) =
      deg Fl (fun l => x (Fin.natAdd (n₀ + 1) l)))
    {c c' : DimEuler2} (hc : ContrVal S H.vdd (n₀ + 1) m Fl A c)
    (hc' : ContrVal S H.vdd (n₀ + 1) m' Fl' B c') : c = c' := by
  obtain ⟨r, g, h, hstep, hrest⟩ := hc.cons_inv
  obtain ⟨r', g', h', hstep', hrest'⟩ := hc'.cons_inv
  refine H.lemma_4_21 hF n₀ (tkDef_contr hA hstep) (tkDef_contr hB hstep') (kTail_contr _ _ _)
    (kTail_contr _ _ _) (fun a => ?_) hrest hrest'
  rw [vfib_contr, vfib_contr]
  exact H.τG_fiber_eq_of_relUnary hA hB hKA hKB hf hbij hrel hdeg hstep hstep' a

end TKVFModel

end PseudoExp.Section2
