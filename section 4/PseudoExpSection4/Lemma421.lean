module

public import PseudoExpSection4.Lemma421Base

/-!
# Lemma 4.21

`Hyp4X.lemma_4_21`: let `A ⊆ VF^n × KΔ^m`, `A' ⊆ VF^n × KΔ^{m'}` be `S`-definable with graded
`KΔ`-coordinates. If over every `a ∈ VF^n` the fibers have the same class in `𝒪 ⌞ 𝒪`, then any
standard contractions of `A` and `A'` (contracting the `VF`-coordinates in the same order) have the
same class in `𝒪 ⌞ 𝒪`. By Remark 4.12 (`Hyp4K.isp_iff`) this is the relation `isp`.

The proof is the induction of the paper: the first step contracts one coordinate in every fiber
over the others, which by the case of one coordinate (`Hyp4X.lemma_4_21_base`, over the base
`𝕊⟨a⟩`) does not change the classes of the fibers over the remaining coordinates.

The index `k + l` of the paper (the degree bound of the contractions) is treated separately.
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

theorem TKFunV.mono' {P Q : Set M} {α β : Type*} {F : (α → M) → (β → M)} (h : D.TKFunV P F)
    (hPQ : P ⊆ Q) : D.TKFunV Q F := by
  let _ := D.toLTKStructure; exact Set.Definable.mono h hPQ

section Fibers

variable {n₀ m r : ℕ}

theorem fibAt_fib1 (A : Set (Fin (n₀ + 1 + m) → M)) (a : Fin n₀ → M) (t : M) :
    fibAt (fib1 A a) t = vfib A (Fin.snoc a t) := by
  ext c; simp [fibAt, fib1, vfib]

/-- The fiber map `y ↦ (a, y)` is definable over `S ∪ range a`. -/
theorem tkFunV_appendConst {k q : ℕ} (a : Fin k → M) :
    D.TKFunV (S ∪ Set.range a) fun y : Fin q → M => (Fin.append a y : Fin (k + q) → M) := by
  refine tkFunV_of_coords fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun l => ?_) j
  · simp only [Fin.append_left]; exact tkFun1_const (Or.inr ⟨i, rfl⟩)
  · simp only [Fin.append_right]; exact tkFun1_var l

theorem tkDef_fib1 {A : Set (Fin (n₀ + 1 + m) → M)} (hA : D.TKDef S A) (a : Fin n₀ → M) :
    D.TKDef (tkClosure D (S ∪ Set.range a)) (fib1 A a) := by
  have hm : D.TKFunV (S ∪ Set.range a) fun y : Fin (m + 1) → M =>
      (Fin.append (Fin.snoc a (y 0)) (Fin.tail y) : Fin (n₀ + 1 + m) → M) := by
    refine tkFunV_of_coords fun j => ?_
    refine Fin.addCases (fun i => ?_) (fun l => ?_) j
    · simp only [Fin.append_left]
      induction i using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact tkFun1_var 0
      | cast i => simp only [Fin.snoc_castSucc]; exact tkFun1_const (Or.inr ⟨i, rfl⟩)
    · simp only [Fin.append_right, Fin.tail]; exact tkFun1_var _
  exact (hm.preimage (hA.mono Set.subset_union_left)).mono (subset_tkClosure _)

theorem tkFunV_stepMap_fiber {A : Set (Fin (n₀ + 1 + m) → M)}
    {g : (Fin n₀ → M) → (Fin (m + 1) → M) → M}
    {h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin r → M)} (hstep : D.IsStep S A g h)
    (a : Fin n₀ → M) :
    D.TKFunV (tkClosure D (S ∪ Set.range a)) fun y => stepF (g a y) (h a y) y := by
  have h1 := hstep.tkFun
  have h2 := (tkFunV_appendConst (D := D) (S := S) (q := m + 1) a).comp
    (TKFunV.mono' h1 Set.subset_union_left)
  refine TKFunV.mono' ?_ (subset_tkClosure _)
  convert h2 using 1
  funext y
  simp [stepMap]

end Fibers

theorem fib1_KΔ {n₀ m : ℕ} {A : Set (Fin (n₀ + 1 + m) → M)} (hA : D.KTail A) (a : Fin n₀ → M) :
    ∀ y ∈ fib1 A a, ∀ j : Fin m, y j.succ ∈ D.KΔ := by
  intro y hy j
  have := hA (Fin.snoc a (y 0)) (Fin.tail y) hy j
  simpa [Fin.tail] using this

open Classical in
/-- **The contracted set is definable.** -/
theorem tkDef_contr {n₀ m r : ℕ} {A : Set (Fin (n₀ + 1 + m) → M)}
    {g : (Fin n₀ → M) → (Fin (m + 1) → M) → M}
    {h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin r → M)} (hA : D.TKDef S A)
    (hstep : D.IsStep S A g h) : D.TKDef S (D.contr A g h) := by
  -- the family of the stepped fibers
  let Fam : Set (Fin n₀ ⊕ Fin (m + 1 + r) → M) :=
    {u | u ∘ Sum.inr ∈ stepMap g h (u ∘ Sum.inl) '' fib1 A (u ∘ Sum.inl)}
  have hFam : D.TKDef S Fam := by
    refine tkDef_exists (β := Fin (m + 1)) (R := fun (u : Fin n₀ ⊕ Fin (m + 1 + r) → M) y =>
      y ∈ fib1 A (u ∘ Sum.inl) ∧ stepMap g h (u ∘ Sum.inl) y = u ∘ Sum.inr) ?_ |>.congr ?_
    · have hmA : D.TKFunV S fun w : (Fin n₀ ⊕ Fin (m + 1 + r)) ⊕ Fin (m + 1) → M =>
          (Fin.append (Fin.snoc (fun i => w (Sum.inl (Sum.inl i))) (w (Sum.inr 0)))
            (fun l => w (Sum.inr l.succ)) : Fin (n₀ + 1 + m) → M) := by
        refine tkFunV_of_coords fun j => ?_
        refine Fin.addCases (fun i => ?_) (fun l => ?_) j
        · simp only [Fin.append_left]
          induction i using Fin.lastCases with
          | last => simp only [Fin.snoc_last]; exact tkFun1_var _
          | cast i => simp only [Fin.snoc_castSucc]; exact tkFun1_var _
        · simp only [Fin.append_right]; exact tkFun1_var _
      have hmS : D.TKFunV S fun w : (Fin n₀ ⊕ Fin (m + 1 + r)) ⊕ Fin (m + 1) → M =>
          stepMap g h (fun i => w (Sum.inl (Sum.inl i))) (fun l => w (Sum.inr l)) := by
        have hsplit : D.TKFunV S fun w : (Fin n₀ ⊕ Fin (m + 1 + r)) ⊕ Fin (m + 1) → M =>
            (Fin.append (fun i => w (Sum.inl (Sum.inl i))) (fun l => w (Sum.inr l)) :
              Fin (n₀ + (m + 1)) → M) := by
          refine tkFunV_of_coords fun j => ?_
          refine Fin.addCases (fun i => ?_) (fun l => ?_) j
          · simp only [Fin.append_left]; exact tkFun1_var _
          · simp only [Fin.append_right]; exact tkFun1_var _
        convert hsplit.comp hstep.tkFun using 1
        funext w
        simp
      refine ((hmA.preimage hA).inter (tkDef_eqV hmS
        (tkFunV_comp_map (fun q => Sum.inl (Sum.inr q))))).congr ?_
      ext w
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, fib1, Fin.tail]
      rfl
    · ext u
      simp only [Fam, Set.mem_ofPred_eq, Set.mem_image]
  -- the frozen coordinate in the fibers of the family
  let o : Fin (m + 1 + r) := Fin.castAdd r 0
  have hfr : D.TKDef S {v : Fin n₀ ⊕ Fin (m + 1 + r) → M |
      o ∈ D.frozen (fib Fam (v ∘ Sum.inl)) (D.lgv (v ∘ Sum.inr))} :=
    tkDef_fib_frozen hFam o (tkFunV_comp_map Sum.inl) (tkFunV_comp_map Sum.inr).lgv
  -- the contracted set
  have hfibFam : ∀ a : Fin n₀ → M, fib Fam a = stepMap g h a '' fib1 A a := fun a => by
    ext z; simp only [fib, Fam, Set.mem_ofPred_eq]; rfl
  refine tkDef_exists (β := Fin (m + 1 + r)) (R := fun (x : Fin (n₀ + (m + 1 + r + 1)) → M) z =>
      Sum.elim (fun i => x (Fin.castAdd _ i)) z ∈ Fam ∧
        (fun l => x (Fin.natAdd n₀ l)) = D.cmap0 (fib Fam fun i => x (Fin.castAdd _ i)) o z)
    ?_ |>.congr ?_
  · have hu : D.TKFunV S fun w : Fin (n₀ + (m + 1 + r + 1)) ⊕ Fin (m + 1 + r) → M =>
        (Sum.elim (fun i => w (Sum.inl (Fin.castAdd _ i))) (w ∘ Sum.inr) :
          Fin n₀ ⊕ Fin (m + 1 + r) → M) := by
      refine tkFunV_of_coords fun q => ?_
      rcases q with q | q
      · exact tkFun1_var _
      · exact tkFun1_var _
    have h1 := hu.preimage hFam
    have h2 := hu.preimage hfr
    -- the equation, coordinate by coordinate
    have h3 : D.TKDef S {w : Fin (n₀ + (m + 1 + r + 1)) ⊕ Fin (m + 1 + r) → M |
        ∀ j : Fin (m + 1 + r), w (Sum.inl (Fin.natAdd n₀ j.castSucc)) = D.lg (w (Sum.inr j))} :=
      (tkDef_iInter fun j : Fin (m + 1 + r) =>
        tkDef_eq (tkFun1_var (Sum.inl (Fin.natAdd n₀ j.castSucc) :
          Fin (n₀ + (m + 1 + r + 1)) ⊕ Fin (m + 1 + r)))
          (tkFun1_var (Sum.inr j : Fin (n₀ + (m + 1 + r + 1)) ⊕ Fin (m + 1 + r))).lg).congr
        (by ext; simp)
    have h4 : D.TKDef S {w : Fin (n₀ + (m + 1 + r + 1)) ⊕ Fin (m + 1 + r) → M |
        w (Sum.inl (Fin.natAdd n₀ (Fin.last _))) = 0} :=
      tkDef_eq (tkFun1_var _) (tkFun1_zero' (D := D))
    have h5 : D.TKDef S {w : Fin (n₀ + (m + 1 + r + 1)) ⊕ Fin (m + 1 + r) → M |
        w (Sum.inl (Fin.natAdd n₀ (Fin.last _))) = 1} :=
      tkDef_eq (tkFun1_var _) (tkFun1_one' (D := D))
    refine (h1.inter (h3.inter ((h2.inter h4).union (h2.compl.inter h5)))).congr ?_
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_compl_iff]
    have e1 : (Sum.elim (fun i => w (Sum.inl (Fin.castAdd _ i))) (w ∘ Sum.inr) :
        Fin n₀ ⊕ Fin (m + 1 + r) → M) ∘ Sum.inl = fun i => (w ∘ Sum.inl) (Fin.castAdd _ i) := rfl
    have e2 : (Sum.elim (fun i => w (Sum.inl (Fin.castAdd _ i))) (w ∘ Sum.inr) :
        Fin n₀ ⊕ Fin (m + 1 + r) → M) ∘ Sum.inr = w ∘ Sum.inr := rfl
    rw [e1, e2]
    constructor
    · rintro ⟨hm, hl, hf⟩
      refine ⟨hm, ?_⟩
      funext j
      induction j using Fin.lastCases with
      | cast j => simp only [cmap0, Fin.snoc_castSucc, lgv]; exact hl j
      | last =>
        simp only [cmap0, Fin.snoc_last, flag0]
        rcases hf with ⟨hfr', h0⟩ | ⟨hfr', h1'⟩
        · rw [if_pos hfr']; exact h0
        · rw [if_neg hfr']; exact h1'
    · rintro ⟨hm, he⟩
      refine ⟨hm, fun j => ?_, ?_⟩
      · have := congrFun he j.castSucc
        simpa [cmap0, lgv] using this
      · have := congrFun he (Fin.last _)
        simp only [cmap0, Fin.snoc_last, flag0] at this
        by_cases hfr' : o ∈ D.frozen (fib Fam fun i => (w ∘ Sum.inl) (Fin.castAdd _ i))
            (D.lgv (w ∘ Sum.inr))
        · exact Or.inl ⟨hfr', by rw [if_pos hfr'] at this; exact this⟩
        · exact Or.inr ⟨hfr', by rw [if_neg hfr'] at this; exact this⟩
  · ext x
    simp only [Set.mem_ofPred_eq, contr, cfib, Set.mem_image]
    rw [← hfibFam]
    constructor
    · rintro ⟨z, hz, he⟩; exact ⟨z, hz, he.symm⟩
    · rintro ⟨z, hz, he⟩; exact ⟨z, hz, he.symm⟩

/-- **Lemma 4.21** (in `𝒪 ⌞ 𝒪`). Let `A ⊆ VF^n × KΔ^m` and `A' ⊆ VF^n × KΔ^{m'}` be `S`-definable
with graded `KΔ`-coordinates (flags `Fl`, `Fl'`). If the fibers of `A` and `A'` over every point of
`VF^n` have the same class in `𝒪 ⌞ 𝒪`, then any standard contractions of `A` and `A'` (in the same
order) have the same class. -/
theorem Hyp4X.lemma_4_21 (H : D.Hyp4X S) (hF : VdDFamily H.vdd) (n : ℕ) :
    ∀ {m m' : ℕ} {Fl : Finset (Fin m)} {Fl' : Finset (Fin m')} {A : Set (Fin (n + m) → M)}
      {A' : Set (Fin (n + m') → M)} {c c' : DimEuler2},
      D.TKDef S A → D.TKDef S A' → D.KTail A → D.KTail A' →
      (∀ a, τG H.vdd Fl (vfib A a) = τG H.vdd Fl' (vfib A' a)) →
      ContrVal S H.vdd n m Fl A c → ContrVal S H.vdd n m' Fl' A' c' → c = c' := by
  induction n with
  | zero =>
    intro m m' Fl Fl' A A' c c' _ _ _ _ hfib hc hc'
    cases hc
    cases hc'
    exact hfib Fin.elim0
  | succ n₀ ih =>
    intro m m' Fl Fl' A A' c c' hA hA' hK hK' hfib hc hc'
    cases hc with
    | cons hstep hrest =>
    cases hc' with
    | cons hstep' hrest' =>
    refine ih (tkDef_contr hA hstep) (tkDef_contr hA' hstep') (kTail_contr _ _ _)
      (kTail_contr _ _ _) (fun a => ?_) hrest hrest'
    rw [vfib_contr, vfib_contr]
    let H' := H.change (S := S) (A := Set.range a) (Set.finite_range a)
    exact H'.lemma_4_21_base hF (tkDef_fib1 hA a) (tkDef_fib1 hA' a) (fib1_KΔ hK a)
      (fib1_KΔ hK' a) (tkFunV_stepMap_fiber hstep a) (hstep.inj a) (hstep.hK a) (hstep.pb a)
      (tkFunV_stepMap_fiber hstep' a) (hstep'.inj a) (hstep'.hK a) (hstep'.pb a)
      fun t => by rw [fibAt_fib1, fibAt_fib1]; exact hfib _

end TKVFModel

end PseudoExp.Section2
