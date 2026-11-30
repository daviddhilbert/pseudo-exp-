module

public import PseudoExpSection4.OrderIndep

/-!
# Additivity of standard contractions along a `KΔ`-coordinate

For `A ⊆ VF^n × KΔ^m`, a `KΔ`-coordinate `j` and a definable `V ⊆ M`, the set `A` is the
disjoint union of the slices `tsl A j V` (where the coordinate `j` lies in `V`) and `tsl A j Vᶜ`.
A standard contraction of `A` restricts to standard contractions of the two slices, and its class
is the sum of theirs (`Hyp4X.contrVal_tsl`). The point is that the slices are saturated in `A`
for the `lg`-data: a `KΔ`-coordinate is its own `lg`, so points with the same `lg`-data lie in the
same slice, and frozen coordinates, `RV`-pullbacks and the codes of polydiscs are the same in a
slice as in `A` (`SatIn`).

This is the gluing used in the proof of Proposition 4.25: a bijection that is piecewise a
composition of relatively unary bijections is handled piece by piece, the pieces being separated
by a tag in `K`.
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

/-- The slice of `A ⊆ VF^n × KΔ^m` where the `KΔ`-coordinate `j` lies in `V`. -/
def tsl {n m : ℕ} (A : Set (Fin (n + m) → M)) (j : Fin m) (V : Set M) : Set (Fin (n + m) → M) :=
  {x | x ∈ A ∧ x (Fin.natAdd n j) ∈ V}

/-- The slice of a set in `M^N` where the coordinate `p` lies in `V`. -/
def csl {N : ℕ} (Y : Set (Fin N → M)) (p : Fin N) (V : Set M) : Set (Fin N → M) :=
  {w | w ∈ Y ∧ w p ∈ V}

section Basic

theorem tkDef_tsl {n m : ℕ} {A : Set (Fin (n + m) → M)} (hA : D.TKDef S A) (j : Fin m)
    {V : Set M} (hV : D.TKDef S {u : Fin 1 → M | u 0 ∈ V}) : D.TKDef S (tsl A j V) :=
  hA.inter ((tkFunV_comp_map (D := D) (P := S) (fun _ : Fin 1 => Fin.natAdd n j)).preimage hV)

theorem tkDef_csl {N : ℕ} {Y : Set (Fin N → M)} (hY : D.TKDef S Y) (p : Fin N) {V : Set M}
    (hV : D.TKDef S {u : Fin 1 → M | u 0 ∈ V}) : D.TKDef S (csl Y p V) :=
  hY.inter ((tkFunV_comp_map (D := D) (P := S) (fun _ : Fin 1 => p)).preimage hV)

theorem tkDef_compl_pred {V : Set M} (hV : D.TKDef S {u : Fin 1 → M | u 0 ∈ V}) :
    D.TKDef S {u : Fin 1 → M | u 0 ∈ Vᶜ} :=
  hV.compl

theorem kTail_tsl {n m : ℕ} {A : Set (Fin (n + m) → M)} (hK : D.KTail A) (j : Fin m) (V : Set M) :
    D.KTail (tsl A j V) := fun a c hc l => hK a c hc.1 l

/-- A slice along a coordinate with values in `KΔ` is saturated for the `lg`-data. -/
theorem satIn_csl {N : ℕ} {Y : Set (Fin N → M)} {p : Fin N} (hp : ∀ w ∈ Y, w p ∈ D.KΔ)
    (V : Set M) : D.SatIn (csl Y p V) Y := by
  refine ⟨fun w hw => hw.1, fun y hy y' hy' hl => ⟨hy', ?_⟩⟩
  have e := congrFun hl p
  simp only [lgv] at e
  rw [D.lg_of_mem_KΔ (hp y' hy'), D.lg_of_mem_KΔ (hp y hy.1)] at e
  rw [e]; exact hy.2

theorem isRVPullback_of_satIn {N : ℕ} {Y₀ Y : Set (Fin N → M)} (h : D.SatIn Y₀ Y)
    (hY : D.IsRVPullback Y) : D.IsRVPullback Y₀ := by
  intro x hx
  obtain ⟨F, hF⟩ := hY x (h.1 hx)
  refine ⟨F, ?_⟩
  rw [← hF]
  ext y
  exact ⟨fun hy => ⟨h.1 hy.1, hy.2⟩, fun hy => ⟨h.2 x hx y hy.1 hy.2, hy.2⟩⟩

theorem csl_union_compl {N : ℕ} (Y : Set (Fin N → M)) (p : Fin N) (V : Set M) :
    Y = csl Y p V ∪ csl Y p Vᶜ := by
  ext w
  simp only [csl, Set.mem_union, Set.mem_setOf_eq, Set.mem_compl_iff]
  tauto

theorem disjoint_csl {N : ℕ} (Y : Set (Fin N → M)) (p : Fin N) (V : Set M) :
    Disjoint (csl Y p V) (csl Y p Vᶜ) :=
  Set.disjoint_left.2 fun _ h h' => h'.2 h.2

theorem gpart_csl {N : ℕ} (Fl : Finset (Fin N)) (Y : Set (Fin N → M)) (p : Fin N) (V : Set M)
    (d : ℕ) : gpart Fl (csl Y p V) d = csl (gpart Fl Y d) p V := by
  ext w
  simp only [gpart, csl, Set.mem_setOf_eq]
  tauto

/-- The class `τ` of a set with graded `KΔ`-coordinates is additive along a slice. -/
theorem Hyp4K.τG_csl (H : D.Hyp4K S) {N : ℕ} (Fl : Finset (Fin N)) {Y : Set (Fin N → M)}
    (hY : D.TKDef S Y) {p : Fin N} (hp : ∀ w ∈ Y, w p ∈ D.KΔ) {V : Set M}
    (hV : D.TKDef S {u : Fin 1 → M | u 0 ∈ V}) :
    τG H.vdd Fl Y = τG H.vdd Fl (csl Y p V) + τG H.vdd Fl (csl Y p Vᶜ) := by
  unfold τG
  rw [← map_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← mul_add, gpart_csl, gpart_csl]
  congr 1
  have hpd : ∀ w ∈ gpart Fl Y d, w p ∈ D.KΔ := fun w hw => hp w hw.1
  exact H.gclsR_union_of_sat (tkDef_gpart hY d) (tkDef_csl (tkDef_gpart hY d) p hV)
    (tkDef_csl (tkDef_gpart hY d) p (tkDef_compl_pred hV)) (satIn_csl hpd V) (satIn_csl hpd Vᶜ)
    (csl_union_compl _ p V) (disjoint_csl _ p V)

end Basic

/-! ### Slices and contraction steps -/

section Step

variable {n₀ m r : ℕ}

theorem fib1_tsl (A : Set (Fin (n₀ + 1 + m) → M)) (j : Fin m) (V : Set M) (a : Fin n₀ → M) :
    fib1 (tsl A j V) a = {y | y ∈ fib1 A a ∧ y j.succ ∈ V} := by
  ext y
  simp only [fib1, tsl, Set.mem_setOf_eq, Fin.append_right, Fin.tail]

theorem stepMap_castAdd_succ (g : (Fin n₀ → M) → (Fin (m + 1) → M) → M)
    (h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin r → M)) (a : Fin n₀ → M)
    (y : Fin (m + 1) → M) (j : Fin m) : stepMap g h a y (Fin.castAdd r j.succ) = y j.succ := by
  simp only [stepMap, stepF, Fin.append_left, Fin.cons_succ, Fin.tail]

theorem image_tsl (A : Set (Fin (n₀ + 1 + m) → M)) (g : (Fin n₀ → M) → (Fin (m + 1) → M) → M)
    (h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin r → M)) (j : Fin m) (V : Set M)
    (a : Fin n₀ → M) :
    stepMap g h a '' fib1 (tsl A j V) a =
      csl (stepMap g h a '' fib1 A a) (Fin.castAdd r j.succ) V := by
  rw [fib1_tsl]
  ext w
  constructor
  · rintro ⟨y, ⟨hy, hyV⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, by rw [stepMap_castAdd_succ]; exact hyV⟩
  · rintro ⟨⟨y, hy, rfl⟩, hV⟩
    rw [stepMap_castAdd_succ] at hV
    exact ⟨y, ⟨hy, hV⟩, rfl⟩

theorem image_kΔ {A : Set (Fin (n₀ + 1 + m) → M)} (hK : D.KTail A)
    (g : (Fin n₀ → M) → (Fin (m + 1) → M) → M)
    (h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin r → M)) (j : Fin m) (a : Fin n₀ → M) :
    ∀ w ∈ stepMap g h a '' fib1 A a, w (Fin.castAdd r j.succ) ∈ D.KΔ := by
  rintro w ⟨y, hy, rfl⟩
  rw [stepMap_castAdd_succ]
  exact hK (Fin.snoc a (y 0)) (Fin.tail y) hy j

theorem isStep_tsl {A : Set (Fin (n₀ + 1 + m) → M)} {g : (Fin n₀ → M) → (Fin (m + 1) → M) → M}
    {h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin r → M)} (hstep : D.IsStep S A g h)
    (hK : D.KTail A) (j : Fin m) (V : Set M) : D.IsStep S (tsl A j V) g h := by
  refine ⟨hstep.tkFun, fun a => ?_, fun a y hy => ?_, fun a => ?_⟩
  · rw [fib1_tsl]; exact (hstep.inj a).mono fun y hy => hy.1
  · rw [fib1_tsl] at hy; exact hstep.hK a y hy.1
  · rw [image_tsl]
    exact isRVPullback_of_satIn (satIn_csl (image_kΔ hK g h j a) V) (hstep.pb a)

theorem cfib_tsl {A : Set (Fin (n₀ + 1 + m) → M)} (hK : D.KTail A)
    (g : (Fin n₀ → M) → (Fin (m + 1) → M) → M)
    (h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin r → M)) (j : Fin m) (V : Set M)
    (a : Fin n₀ → M) :
    D.cfib (tsl A j V) g h a = csl (D.cfib A g h a) (Fin.castSucc (Fin.castAdd r j.succ)) V := by
  set X := stepMap g h a '' fib1 A a with hX
  set p := Fin.castAdd r j.succ
  have hp := image_kΔ hK g h j a
  have hsat := satIn_csl hp V
  have hcm : ∀ w ∈ csl X p V, D.cmap0 (csl X p V) (Fin.castAdd r 0) w =
      D.cmap0 X (Fin.castAdd r 0) w := by
    intro w hw
    have hf := frozen_of_satIn hsat hw
    unfold cmap0 flag0
    rw [hf]
  have hval : ∀ w ∈ X, D.cmap0 X (Fin.castAdd r 0) w (Fin.castSucc p) = w p := by
    intro w hw
    simp only [cmap0, Fin.snoc_castSucc, lgv]
    exact D.lg_of_mem_KΔ (hp w hw)
  simp only [cfib]
  rw [image_tsl]
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [hcm w hw]
    exact ⟨⟨w, hw.1, rfl⟩, by rw [hval w hw.1]; exact hw.2⟩
  · rintro ⟨⟨w, hw, rfl⟩, hzV⟩
    rw [hval w hw] at hzV
    exact ⟨w, ⟨hw, hzV⟩, hcm w ⟨hw, hzV⟩⟩

theorem contr_tsl {A : Set (Fin (n₀ + 1 + m) → M)} (hK : D.KTail A)
    (g : (Fin n₀ → M) → (Fin (m + 1) → M) → M)
    (h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin r → M)) (j : Fin m) (V : Set M) :
    D.contr (tsl A j V) g h = tsl (D.contr A g h) (Fin.castSucc (Fin.castAdd r j.succ)) V := by
  ext x
  show _ ∈ D.cfib (tsl A j V) g h _ ↔ _
  rw [cfib_tsl hK]
  rfl

theorem fib0_tsl {m : ℕ} (Z : Set (Fin (0 + m) → M)) (j : Fin m) (V : Set M) :
    fib0 (tsl Z j V) = csl (fib0 Z) j V := by
  ext c
  simp only [fib0, vfib, tsl, csl, Set.mem_setOf_eq, Fin.append_right]

end Step

/-! ### Additivity -/

/-- **Additivity along a `KΔ`-coordinate**: a standard contraction of `Z` restricts to standard
contractions of the two slices along `j`, and its class is the sum of theirs. -/
theorem Hyp4X.contrVal_tsl (H : D.Hyp4X S) {V : Set M}
    (hV : D.TKDef S {u : Fin 1 → M | u 0 ∈ V}) {n m : ℕ} {Fl : Finset (Fin m)}
    {Z : Set (Fin (n + m) → M)} {c : DimEuler2} (hc : ContrVal S H.vdd n m Fl Z c) :
    D.TKDef S Z → D.KTail Z → ∀ j : Fin m, ∃ c₁ c₂ : DimEuler2,
      ContrVal S H.vdd n m Fl (tsl Z j V) c₁ ∧ ContrVal S H.vdd n m Fl (tsl Z j Vᶜ) c₂ ∧
        c = c₁ + c₂ := by
  induction hc with
  | @nil m Fl Z =>
    intro hZ hK j
    refine ⟨_, _, ContrVal.nil Fl _, ContrVal.nil Fl _, ?_⟩
    rw [fib0_tsl, fib0_tsl]
    have hm : D.TKFunV S fun c : Fin m → M =>
        (Fin.append (Fin.elim0 : Fin 0 → M) c : Fin (0 + m) → M) := by
      refine tkFunV_of_coords fun q => ?_
      refine Fin.addCases (fun i => i.elim0) (fun l => ?_) q
      simp only [Fin.append_right]
      exact tkFun1_var _
    have hZ0 : D.TKDef S (fib0 Z) := hm.preimage hZ
    exact H.toHyp4K.τG_csl Fl hZ0 (fun w hw => hK Fin.elim0 w hw j) hV
  | @cons n₀ m r Fl A g h c hstep hrest ih =>
    intro hA hK j
    obtain ⟨c₁, c₂, h₁, h₂, e⟩ := ih (tkDef_contr hA hstep) (kTail_contr A g h)
      (Fin.castSucc (Fin.castAdd r j.succ))
    rw [← contr_tsl hK] at h₁ h₂
    exact ⟨c₁, c₂, ContrVal.cons (isStep_tsl hstep hK j V) h₁,
      ContrVal.cons (isStep_tsl hstep hK j Vᶜ) h₂, e⟩

end TKVFModel

end PseudoExp.Section2
