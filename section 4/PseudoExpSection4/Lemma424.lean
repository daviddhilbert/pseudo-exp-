module

public import PseudoExpSection4.ContrPullback

/-!
# Lemmas 4.23 and 4.24: exchanging the first two coordinates of a contraction

The contractions here contract the last `VF`-coordinate first; exchanging the first two
coordinates of the order `σ` is exchanging the last two `VF`-coordinates (`swapLast`).

* `fib2 A a`: the fiber of `A ⊆ VF^{n₀+2} × KΔ^m` over `a ∈ VF^{n₀}`, a subset of `VF^2 × KΔ^m`.
  `Hyp4X.contrVal_fib2`: two steps on `A` restrict to a standard contraction of `fib2 A a` over
  `𝕊⟨a⟩`, whose class is that of the fiber over `a` of the twice contracted set.
* `Lemma423Input`: **Lemma 4.23**, for sets with graded `KΔ`-coordinates: a definable injection
  that keeps both `VF`-coordinates and the degree (relatively unary in both coordinates) after
  which the two orders give standard contractions with the same class in `𝒪 ⌞ 𝒪`, that is,
  modulo `isp`, as the paper states it since its correction of 30 November 2026. It is derived
  from Yin I, Lemma 5.26 (the cited `YinLemma526`), by a `K`-partition, gluing the classes over
  its values (`Hyp4X.glue_slices`): `Hyp4X.lemma423Input_of_yin` (`Lemma423Derive`).
* `Hyp4X.swap_two`: the case of two `VF`-coordinates (Lemma 4.23 and Corollary 4.22).
* `Hyp4X.lemma_4_24`: **Lemma 4.24**: exchanging the first two coordinates of the order does not
  change the class of a standard contraction (Lemma 4.21 in the fibers over the other
  coordinates).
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

section Fib2

variable {n₀ m : ℕ}

/-- The point of `VF^{n₀+2} × KΔ^m` over `a`, from a point of `VF^2 × KΔ^m`. -/
def ins2 (a : Fin n₀ → M) (w : Fin (0 + 1 + 1 + m) → M) : Fin (n₀ + 1 + 1 + m) → M :=
  Fin.append (Fin.snoc (Fin.snoc a (w (Fin.castAdd m (Fin.castSucc 0))))
    (w (Fin.castAdd m (Fin.last (0 + 1))))) fun l => w (Fin.natAdd (0 + 1 + 1) l)

/-- The fiber over `a ∈ VF^{n₀}`, in `VF^2 × KΔ^m`. -/
def fib2 (A : Set (Fin (n₀ + 1 + 1 + m) → M)) (a : Fin n₀ → M) : Set (Fin (0 + 1 + 1 + m) → M) :=
  {w | ins2 a w ∈ A}

theorem fib1_fib2 (A : Set (Fin (n₀ + 1 + 1 + m) → M)) (a : Fin n₀ → M) (b : Fin (0 + 1) → M) :
    fib1 (fib2 A a) b = fib1 A (Fin.snoc a (b 0)) := by
  ext y
  simp only [fib1, fib2, ins2, Set.mem_ofPred_eq]
  congr! 1
  funext q
  refine Fin.addCases (fun i => ?_) (fun l => ?_) q
  · simp only [Fin.append_left]
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last, Fin.append_left]
    | cast i => simp only [Fin.snoc_castSucc]
  · simp only [Fin.append_right, Fin.tail]

theorem tkDef_fib2 {A : Set (Fin (n₀ + 1 + 1 + m) → M)} (hA : D.TKDef S A) (a : Fin n₀ → M) :
    D.TKDef (tkClosure D (S ∪ Set.range a)) (fib2 A a) := by
  have hm : D.TKFunV (S ∪ Set.range a) fun w : Fin (0 + 1 + 1 + m) → M => ins2 a w := by
    refine tkFunV_of_coords fun j => ?_
    refine Fin.addCases (fun i => ?_) (fun l => ?_) j
    · simp only [ins2, Fin.append_left]
      induction i using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact tkFun1_var _
      | cast i =>
        simp only [Fin.snoc_castSucc]
        induction i using Fin.lastCases with
        | last => simp only [Fin.snoc_last]; exact tkFun1_var _
        | cast i => simp only [Fin.snoc_castSucc]; exact tkFun1_const (Or.inr ⟨i, rfl⟩)
    · simp only [ins2, Fin.append_right]; exact tkFun1_var _
  exact (hm.preimage (hA.mono Set.subset_union_left)).mono (subset_tkClosure _)

theorem kTail_fib2 {A : Set (Fin (n₀ + 1 + 1 + m) → M)} (hK : D.KTail A) (a : Fin n₀ → M) :
    D.KTail (fib2 A a) := by
  intro b c hc l
  have e : ins2 a (Fin.append b c) =
      Fin.append (Fin.snoc (Fin.snoc a (b (Fin.castSucc 0))) (b (Fin.last (0 + 1)))) c := by
    simp only [ins2, Fin.append_left, Fin.append_right]
  have hc' : ins2 a (Fin.append b c) ∈ A := hc
  rw [e] at hc'
  exact hK _ c hc' l

end Fib2

section Restrict

variable {n₀ m : ℕ}

theorem fib1_contr_eq {k r : ℕ} (A : Set (Fin (k + 1 + 1 + m) → M))
    (g : (Fin (k + 1) → M) → (Fin (m + 1) → M) → M)
    (h : (Fin (k + 1) → M) → (Fin (m + 1) → M) → (Fin r → M)) (a : Fin k → M) :
    fib1 (D.contr A g h) a =
      {y : Fin (m + 1 + r + 1 + 1) → M | Fin.tail y ∈ D.cfib A g h (Fin.snoc a (y 0))} := by
  ext y
  simp only [fib1, contr, Set.mem_ofPred_eq]
  have e1 : (fun j => (Fin.append (Fin.snoc a (y 0)) (Fin.tail y) :
      Fin (k + 1 + (m + 1 + r + 1)) → M) (Fin.castAdd (m + 1 + r + 1) j)) = Fin.snoc a (y 0) := by
    funext j; simp
  have e2 : (fun l => (Fin.append (Fin.snoc a (y 0)) (Fin.tail y) :
      Fin (k + 1 + (m + 1 + r + 1)) → M) (Fin.natAdd (k + 1) l)) = Fin.tail y := by
    funext l; simp
  rw [e1, e2]

/-- The first step, read on the fiber over `a`. -/
def gA (g : (Fin (n₀ + 1) → M) → (Fin (m + 1) → M) → M) (a : Fin n₀ → M) :
    (Fin (0 + 1) → M) → (Fin (m + 1) → M) → M := fun b y => g (Fin.snoc a (b 0)) y
def hA {r : ℕ} (h : (Fin (n₀ + 1) → M) → (Fin (m + 1) → M) → (Fin r → M)) (a : Fin n₀ → M) :
    (Fin (0 + 1) → M) → (Fin (m + 1) → M) → (Fin r → M) := fun b y => h (Fin.snoc a (b 0)) y

theorem cfib_fib2 {r : ℕ} (A : Set (Fin (n₀ + 1 + 1 + m) → M))
    (g : (Fin (n₀ + 1) → M) → (Fin (m + 1) → M) → M)
    (h : (Fin (n₀ + 1) → M) → (Fin (m + 1) → M) → (Fin r → M)) (a : Fin n₀ → M)
    (b : Fin (0 + 1) → M) :
    D.cfib (fib2 A a) (gA g a) (hA h a) b = D.cfib A g h (Fin.snoc a (b 0)) := by
  simp only [cfib, fib1_fib2]
  rfl

/-- The second step, read on the fiber over `a`. -/
def g2A {k : ℕ} (g₂ : (Fin n₀ → M) → (Fin (k + 1) → M) → M) (a : Fin n₀ → M) :
    (Fin 0 → M) → (Fin (k + 1) → M) → M := fun _ y => g₂ a y
def h2A {k r : ℕ} (h₂ : (Fin n₀ → M) → (Fin (k + 1) → M) → (Fin r → M)) (a : Fin n₀ → M) :
    (Fin 0 → M) → (Fin (k + 1) → M) → (Fin r → M) := fun _ y => h₂ a y

theorem fib1_contr_fib2 {r : ℕ} (A : Set (Fin (n₀ + 1 + 1 + m) → M))
    (g : (Fin (n₀ + 1) → M) → (Fin (m + 1) → M) → M)
    (h : (Fin (n₀ + 1) → M) → (Fin (m + 1) → M) → (Fin r → M)) (a : Fin n₀ → M)
    (b' : Fin 0 → M) :
    fib1 (D.contr (fib2 A a) (gA g a) (hA h a)) b' = fib1 (D.contr A g h) a := by
  rw [fib1_contr_eq, fib1_contr_eq]
  ext y
  simp only [Set.mem_ofPred_eq, cfib_fib2]
  have : (Fin.snoc b' (y 0) : Fin (0 + 1) → M) 0 = y 0 := by
    show (Fin.snoc b' (y 0) : Fin (0 + 1) → M) (Fin.last 0) = y 0
    exact Fin.snoc_last _ _
  rw [this]

end Restrict

/-- **Two steps restrict to a standard contraction of the fiber over `a`**, over the base
`𝕊⟨a⟩`, whose class is that of the fiber over `a` of the twice contracted set. -/
theorem Hyp4X.contrVal_fib2 (H : D.Hyp4X S) {n₀ m r r₂ : ℕ} {Fl : Finset (Fin m)}
    {A : Set (Fin (n₀ + 1 + 1 + m) → M)} {g : (Fin (n₀ + 1) → M) → (Fin (m + 1) → M) → M}
    {h : (Fin (n₀ + 1) → M) → (Fin (m + 1) → M) → (Fin r → M)} (hstep : D.IsStep S A g h)
    {g₂ : (Fin n₀ → M) → (Fin (m + 1 + r + 1 + 1) → M) → M}
    {h₂ : (Fin n₀ → M) → (Fin (m + 1 + r + 1 + 1) → M) → (Fin r₂ → M)}
    (hstep₂ : D.IsStep S (D.contr A g h) g₂ h₂) (a : Fin n₀ → M) :
    ContrVal (tkClosure D (S ∪ Set.range a)) H.vdd (0 + 1 + 1) m Fl (fib2 A a)
      (τG H.vdd (newFl (newFl Fl r) r₂) (vfib (D.contr (D.contr A g h) g₂ h₂) a)) := by
  set Sa := tkClosure D (S ∪ Set.range a)
  -- the first step on the fiber
  have hst1 : D.IsStep Sa (fib2 A a) (gA g a) (hA h a) := by
    refine ⟨?_, fun b => ?_, fun b y hy => ?_, fun b => ?_⟩
    · have hφ : D.TKFunV (S ∪ Set.range a) fun x : Fin (0 + 1 + (m + 1)) → M =>
          (Fin.append (Fin.snoc a (x (Fin.castAdd (m + 1) 0))) (fun l => x (Fin.natAdd (0 + 1) l)) :
            Fin (n₀ + 1 + (m + 1)) → M) := by
        refine tkFunV_of_coords fun j => ?_
        refine Fin.addCases (fun i => ?_) (fun l => ?_) j
        · simp only [Fin.append_left]
          induction i using Fin.lastCases with
          | last => simp only [Fin.snoc_last]; exact tkFun1_var _
          | cast i => simp only [Fin.snoc_castSucc]; exact tkFun1_const (Or.inr ⟨i, rfl⟩)
        · simp only [Fin.append_right]; exact tkFun1_var _
      refine TKFunV.mono' ?_ (subset_tkClosure _)
      convert hφ.comp (TKFunV.mono' hstep.tkFun Set.subset_union_left) using 1
      funext x
      simp only [Function.comp_apply, stepMap, gA, hA, Fin.append_left, Fin.append_right]
    · rw [fib1_fib2]; exact hstep.inj (Fin.snoc a (b 0))
    · rw [fib1_fib2] at hy; exact hstep.hK (Fin.snoc a (b 0)) y hy
    · rw [fib1_fib2]; exact hstep.pb (Fin.snoc a (b 0))
  -- the second step on the fiber
  have hst2 : D.IsStep Sa (D.contr (fib2 A a) (gA g a) (hA h a)) (g2A g₂ a) (h2A h₂ a) := by
    refine ⟨?_, fun b' => ?_, fun b' y hy => ?_, fun b' => ?_⟩
    · have := tkFunV_stepMap_fiber hstep₂ a
      convert (tkFunV_comp_map (D := D) (P := Sa) (Fin.natAdd 0)).comp this using 1
      funext x
      simp [stepMap, g2A, h2A]
      rfl
    · rw [fib1_contr_fib2]; exact hstep₂.inj a
    · rw [fib1_contr_fib2] at hy; exact hstep₂.hK a y hy
    · rw [fib1_contr_fib2]; exact hstep₂.pb a
  have e : fib0 (D.contr (D.contr (fib2 A a) (gA g a) (hA h a)) (g2A g₂ a) (h2A h₂ a)) =
      vfib (D.contr (D.contr A g h) g₂ h₂) a := by
    rw [fib0, vfib_contr, vfib_contr]
    simp only [cfib, fib1_contr_fib2]
    rfl
  rw [← e]
  exact ContrVal.cons hst1 (ContrVal.cons hst2 (ContrVal.nil _ _))

/-! ### Exchanging the last two `VF`-coordinates -/

section Swap

/-- The transposition of the last two `VF`-coordinates of `VF^{n₀+2} × KΔ^m`. -/
def swp2 (n₀ m : ℕ) : Equiv.Perm (Fin (n₀ + 1 + 1 + m)) :=
  Equiv.swap (Fin.castAdd m (Fin.castSucc (Fin.last n₀))) (Fin.castAdd m (Fin.last (n₀ + 1)))

/-- `A` with its last two `VF`-coordinates exchanged. -/
def swapLast {n₀ m : ℕ} (A : Set (Fin (n₀ + 1 + 1 + m) → M)) : Set (Fin (n₀ + 1 + 1 + m) → M) :=
  (fun x => x ∘ swp2 n₀ m) ⁻¹' A

theorem swp2_natAdd {n₀ m : ℕ} (l : Fin m) : swp2 n₀ m (Fin.natAdd (n₀ + 1 + 1) l) =
    Fin.natAdd (n₀ + 1 + 1) l := by
  unfold swp2
  refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> simp [Fin.ext_iff] <;> omega

theorem swp2_castAdd_lt {n₀ m : ℕ} (i : Fin n₀) :
    swp2 n₀ m (Fin.castAdd m (Fin.castSucc (Fin.castSucc i))) =
      Fin.castAdd m (Fin.castSucc (Fin.castSucc i)) := by
  unfold swp2
  refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> simp [Fin.ext_iff] <;> omega

theorem swp2_one {n₀ m : ℕ} : swp2 n₀ m (Fin.castAdd m (Fin.castSucc (Fin.last n₀))) =
    Fin.castAdd m (Fin.last (n₀ + 1)) := Equiv.swap_apply_left _ _

theorem swp2_two {n₀ m : ℕ} : swp2 n₀ m (Fin.castAdd m (Fin.last (n₀ + 1))) =
    Fin.castAdd m (Fin.castSucc (Fin.last n₀)) := Equiv.swap_apply_right _ _

theorem comp_swp2_comp_swp2 {n₀ m : ℕ} (x : Fin (n₀ + 1 + 1 + m) → M) :
    x ∘ swp2 n₀ m ∘ swp2 n₀ m = x := by
  funext j; simp [swp2, Equiv.swap_apply_self]

theorem comp_swp2_comp_swp2' {n₀ m : ℕ} (x : Fin (n₀ + 1 + 1 + m) → M) :
    (x ∘ swp2 n₀ m) ∘ swp2 n₀ m = x :=
  comp_swp2_comp_swp2 x

theorem mem_swapLast_iff {n₀ m : ℕ} {A : Set (Fin (n₀ + 1 + 1 + m) → M)} {x} :
    x ∈ swapLast A ↔ x ∘ swp2 n₀ m ∈ A := Iff.rfl

theorem tkDef_swapLast {n₀ m : ℕ} {A : Set (Fin (n₀ + 1 + 1 + m) → M)} (hA : D.TKDef S A) :
    D.TKDef S (swapLast A) :=
  (tkFunV_comp_map (D := D) (P := S) (swp2 n₀ m)).preimage hA

theorem append_comp_swp2 {n₀ m : ℕ} (a : Fin (n₀ + 1 + 1) → M) (c : Fin m → M) :
    (Fin.append a c : Fin (n₀ + 1 + 1 + m) → M) ∘ swp2 n₀ m =
      Fin.append (fun i => (Fin.append a c : Fin (n₀ + 1 + 1 + m) → M)
        (swp2 n₀ m (Fin.castAdd m i))) c := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun l => ?_) j
  · simp only [Function.comp_apply, Fin.append_left]
  · simp only [Function.comp_apply, Fin.append_right, swp2_natAdd]

theorem kTail_swapLast {n₀ m : ℕ} {A : Set (Fin (n₀ + 1 + 1 + m) → M)} (hK : D.KTail A) :
    D.KTail (swapLast A) := by
  intro a c hc l
  have hc' : (Fin.append a c : Fin (n₀ + 1 + 1 + m) → M) ∘ swp2 n₀ m ∈ A := hc
  rw [append_comp_swp2] at hc'
  exact hK _ c hc' l

theorem ins2_comp_swp2 {n₀ m : ℕ} (a : Fin n₀ → M) (w : Fin (0 + 1 + 1 + m) → M) :
    ins2 a w ∘ swp2 n₀ m = ins2 a (w ∘ swp2 0 m) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun l => ?_) j
  · induction i using Fin.lastCases with
    | last =>
      simp only [Function.comp_apply, swp2_two, ins2, Fin.append_left, Fin.snoc_last,
        Fin.snoc_castSucc]
      rfl
    | cast i =>
      induction i using Fin.lastCases with
      | last =>
        simp only [Function.comp_apply, swp2_one, ins2, Fin.append_left, Fin.snoc_last,
          Fin.snoc_castSucc]
        exact congrArg w (swp2_one (n₀ := 0) (m := m)).symm
      | cast i =>
        simp only [Function.comp_apply, swp2_castAdd_lt, ins2, Fin.append_left, Fin.snoc_castSucc]
  · simp only [Function.comp_apply, swp2_natAdd, ins2, Fin.append_right]

theorem fib2_swapLast {n₀ m : ℕ} (A : Set (Fin (n₀ + 1 + 1 + m) → M)) (a : Fin n₀ → M) :
    fib2 (swapLast A) a = swapLast (fib2 A a) := by
  ext w
  simp only [fib2, swapLast, Set.mem_preimage, Set.mem_setOf_eq]
  show ins2 a w ∘ swp2 n₀ m ∈ A ↔ _
  rw [ins2_comp_swp2]

end Swap

/-! ### Lemma 4.23 and Lemma 4.24 -/

section Swap2

/-- **Lemma 4.23**, the form used in this file, for sets with graded `KΔ`-coordinates over any base
`𝕊⟨F⟩` with `F` finite: every definable `A ⊆ VF^2 × KΔ^m` has a definable injection `f`,
relatively unary in both coordinates (it keeps both `VF`-coordinates), into `VF^2 × KΔ^{m'}`,
keeping the degree, such that `f(A)` has standard contractions in the two orders with the same
class in `𝒪 ⌞ 𝒪` (modulo `isp`, as in the paper since its correction of 30 November 2026). It is
derived from Yin I, Lemma 5.26, by a `K`-partition, gluing the classes over its values, in
`Hyp4X.lemma423Input_of_yin`. -/
def Lemma423Input (D : TKVFModel hT hexp M) (S : Set M) (Vd : VdDEuler D) : Prop :=
  ∀ F : Set M, F.Finite → ∀ {m : ℕ} (Fl : Finset (Fin m)) (A : Set (Fin (0 + 1 + 1 + m) → M)),
    D.TKDef (tkClosure D (S ∪ F)) A → D.KTail A →
    ∃ (m' : ℕ) (Fl' : Finset (Fin m')) (f : (Fin (0 + 1 + 1 + m) → M) → (Fin (0 + 1 + 1 + m') → M)),
      D.TKFunV (tkClosure D (S ∪ F)) f ∧ Set.InjOn f A ∧
      (∀ x ∈ A, ∀ i : Fin (0 + 1 + 1), f x (Fin.castAdd m' i) = x (Fin.castAdd m i)) ∧
      (∀ x ∈ A, ∀ l, f x (Fin.natAdd (0 + 1 + 1) l) ∈ D.KΔ) ∧
      (∀ x ∈ A, deg Fl' (fun l => f x (Fin.natAdd (0 + 1 + 1) l)) =
        deg Fl (fun l => x (Fin.natAdd (0 + 1 + 1) l))) ∧
      ∃ c, ContrVal (tkClosure D (S ∪ F)) Vd (0 + 1 + 1) m' Fl' (f '' A) c ∧
        ContrVal (tkClosure D (S ∪ F)) Vd (0 + 1 + 1) m' Fl' (swapLast (f '' A)) c

theorem kTail_image {n m m' : ℕ} {A : Set (Fin (n + m) → M)}
    {f : (Fin (n + m) → M) → (Fin (n + m') → M)}
    (hfK : ∀ x ∈ A, ∀ l, f x (Fin.natAdd n l) ∈ D.KΔ) : D.KTail (f '' A) := by
  rintro a c ⟨x, hx, hxe⟩ l
  have := hfK x hx l
  rwa [hxe, Fin.append_right] at this

/-- The case of two `VF`-coordinates: Lemma 4.23 followed by Corollary 4.22 in each order. -/
theorem Hyp4X.swap_two {S' : Set M} (H : D.Hyp4X S') (hF : VdDFamily H.vdd) {m : ℕ}
    {Fl : Finset (Fin m)} {A : Set (Fin (0 + 1 + 1 + m) → M)} (hA : D.TKDef S' A) (hK : D.KTail A)
    {m' : ℕ} {Fl' : Finset (Fin m')} {f : (Fin (0 + 1 + 1 + m) → M) → (Fin (0 + 1 + 1 + m') → M)}
    (hf : D.TKFunV S' f) (hinj : Set.InjOn f A)
    (hvf : ∀ x ∈ A, ∀ i : Fin (0 + 1 + 1), f x (Fin.castAdd m' i) = x (Fin.castAdd m i))
    (hfK : ∀ x ∈ A, ∀ l, f x (Fin.natAdd (0 + 1 + 1) l) ∈ D.KΔ)
    (hdeg : ∀ x ∈ A, deg Fl' (fun l => f x (Fin.natAdd (0 + 1 + 1) l)) =
        deg Fl (fun l => x (Fin.natAdd (0 + 1 + 1) l)))
    {c₀ : DimEuler2} (hc₀ : ContrVal S' H.vdd (0 + 1 + 1) m' Fl' (f '' A) c₀)
    (hc₀' : ContrVal S' H.vdd (0 + 1 + 1) m' Fl' (swapLast (f '' A)) c₀)
    {c c' : DimEuler2} (hc : ContrVal S' H.vdd (0 + 1 + 1) m Fl A c)
    (hc' : ContrVal S' H.vdd (0 + 1 + 1) m Fl (swapLast A) c') : c = c' := by
  have hB : D.TKDef S' (f '' A) := tkDef_image hA hf
  have hKB : D.KTail (f '' A) := kTail_image hfK
  have e1 : c = c₀ := H.cor_4_22 hF hA hB hK hKB hf hinj.bijOn_image
    (fun x hx i => hvf x hx i.castSucc) hdeg hc hc₀
  -- the conjugate of `f` by the exchange
  set F : (Fin (0 + 1 + 1 + m) → M) → (Fin (0 + 1 + 1 + m') → M) :=
    fun x => f (x ∘ swp2 0 m) ∘ swp2 0 m' with hFdef
  have hFf : D.TKFunV S' F :=
    (tkFunV_comp_map (D := D) (P := S') (swp2 0 m)).comp hf |>.comp
      (tkFunV_comp_map (D := D) (P := S') (swp2 0 m'))
  have hFb : Set.BijOn F (swapLast A) (swapLast (f '' A)) := by
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
    · show F x ∘ swp2 0 m' ∈ f '' A
      exact ⟨_, hx, by simp only [hFdef]; rw [comp_swp2_comp_swp2']⟩
    · have h1 : f (x ∘ swp2 0 m) = f (y ∘ swp2 0 m) := by
        have := congrArg (· ∘ swp2 0 m') hxy
        simpa only [hFdef, comp_swp2_comp_swp2'] using this
      have h2 := hinj hx hy h1
      have := congrArg (· ∘ swp2 0 m) h2
      simpa only [comp_swp2_comp_swp2'] using this
    · obtain ⟨z, hz, hze⟩ := hy
      refine ⟨z ∘ swp2 0 m, ?_, ?_⟩
      · show z ∘ swp2 0 m ∘ swp2 0 m ∈ A
        rwa [comp_swp2_comp_swp2]
      · simp only [hFdef]
        rw [comp_swp2_comp_swp2', hze, comp_swp2_comp_swp2']
  have e2 : c' = c₀ := by
    refine H.cor_4_22 hF (tkDef_swapLast hA) (tkDef_swapLast hB) (kTail_swapLast hK)
      (kTail_swapLast hKB) hFf hFb (fun x hx i => ?_) (fun x hx => ?_) hc' hc₀'
    · have hi : i = 0 := Fin.fin_one_eq_zero i
      subst hi
      have h := hvf _ hx (Fin.last (0 + 1))
      simp only [hFdef, Function.comp_apply]
      have e3 : swp2 0 m' (Fin.castAdd m' (Fin.castSucc 0)) = Fin.castAdd m' (Fin.last (0 + 1)) :=
        swp2_one (n₀ := 0)
      rw [e3, h]
      simp only [Function.comp_apply, swp2_two]
      rfl
    · have := hdeg _ hx
      simp only [hFdef, Function.comp_apply, swp2_natAdd]
      simpa only [Function.comp_apply, swp2_natAdd] using this
  rw [e1, e2]

/-- **Lemma 4.24**: exchanging the first two coordinates of the order of contraction (here the
last two `VF`-coordinates) does not change the class of a standard contraction. -/
theorem Hyp4X.lemma_4_24 (H : D.Hyp4X S) (hF : VdDFamily H.vdd) (hin : Lemma423Input D S H.vdd)
    {n₀ m : ℕ} {Fl : Finset (Fin m)} {A : Set (Fin (n₀ + 1 + 1 + m) → M)} (hA : D.TKDef S A)
    (hK : D.KTail A) {c c' : DimEuler2} (hc : ContrVal S H.vdd (n₀ + 1 + 1) m Fl A c)
    (hc' : ContrVal S H.vdd (n₀ + 1 + 1) m Fl (swapLast A) c') : c = c' := by
  obtain ⟨r, g, h, hstep, hrest⟩ := hc.cons_inv
  obtain ⟨r₂, g₂, h₂, hstep₂, hrest₂⟩ := hrest.cons_inv
  obtain ⟨r', g', h', hstep', hrest'⟩ := hc'.cons_inv
  obtain ⟨r₂', g₂', h₂', hstep₂', hrest₂'⟩ := hrest'.cons_inv
  have hA2 := tkDef_contr hA hstep
  have hA2' := tkDef_contr (tkDef_swapLast hA) hstep'
  refine H.lemma_4_21 hF n₀ (tkDef_contr hA2 hstep₂) (tkDef_contr hA2' hstep₂')
    (kTail_contr _ _ _) (kTail_contr _ _ _) (fun a => ?_) hrest₂ hrest₂'
  let H' := H.change (S := S) (A := Set.range a) (Set.finite_range a)
  have v1 := H.contrVal_fib2 (Fl := Fl) hstep hstep₂ a
  have v2 := H.contrVal_fib2 (Fl := Fl) hstep' hstep₂' a
  rw [fib2_swapLast] at v2
  obtain ⟨m'', Fl'', f, hf, hinj, hvf, hfK, hdeg, c₀, hc₀, hc₀'⟩ :=
    hin (Set.range a) (Set.finite_range a) Fl (fib2 A a) (tkDef_fib2 hA a) (kTail_fib2 hK a)
  exact H'.swap_two hF (tkDef_fib2 hA a) (kTail_fib2 hK a) hf hinj hvf hfK hdeg hc₀ hc₀' v1 v2

end Swap2

end TKVFModel

end PseudoExp.Section2
