module

public import PseudoExpSection3.Dcl2

/-!
# Open discs

Elementary facts about open discs `{x | |vv (x - c)| < |vv r|}`, used in the proof of Lemma 3.9
(the disc-to-disc property, [Yin I, Definition 3.23]).

* `abs_vv_add_eq_of_lt`: the strict ultrametric inequality.
* `lg_sub_eq_of_not_mem`: seen from a point outside an open disc, `rv` is constant on the disc.
* `oDisc_sub`, `oDisc_subset`, `oDisc_eq_of_mem`, `lg_eq_iff_mem_oDisc`: translation, smaller
  discs, recentring, and `rv`-discs as open discs.
-/

public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] {D : SignedValuedData M}

/-- The strict ultrametric inequality. -/
theorem abs_vv_add_eq_of_lt {a b : M} (h : |D.vv a| < |D.vv b|) : |D.vv (a + b)| = |D.vv b| := by
  refine le_antisymm ((D.abs_vv_add_le a b).trans (max_le h.le le_rfl)) ?_
  have h1 := D.abs_vv_add_le (a + b) (-a)
  rw [add_neg_cancel_comm, D.vv_neg, abs_neg] at h1
  rcases le_max_iff.mp h1 with h2 | h2
  · exact h2
  · exact absurd (h2.trans_lt h) (lt_irrefl _)

theorem abs_vv_sub_comm (a b : M) : |D.vv (a - b)| = |D.vv (b - a)| := by
  rw [show a - b = -(b - a) by ring, D.vv_neg, abs_neg]

variable (D) in
/-- The open disc of center `c` and radius `|vv r|`. -/
@[expose] def oDisc (c r : M) : Set M := {x | |D.vv (x - c)| < |D.vv r|}

theorem mem_oDisc {c r x : M} : x ∈ D.oDisc c r ↔ |D.vv (x - c)| < |D.vv r| := Iff.rfl

theorem center_mem_oDisc {c r : M} (hr : r ≠ 0) : c ∈ D.oDisc c r := by
  simp only [mem_oDisc, sub_self, D.vv_zero, abs_zero]
  exact abs_pos.mpr (D.vv_ne_zero r hr)

/-- Seen from a point outside an open disc, all points of the disc are at the same distance. -/
theorem abs_vv_sub_of_not_mem {c r x p : M} (hx : x ∈ D.oDisc c r) (hp : p ∉ D.oDisc c r) :
    |D.vv (x - p)| = |D.vv (p - c)| := by
  have hp' : |D.vv r| ≤ |D.vv (p - c)| := not_lt.mp hp
  have : x - p = (x - c) + -(p - c) := by ring
  rw [this, abs_vv_add_eq_of_lt (lt_of_lt_of_le hx (by rw [D.vv_neg, abs_neg]; exact hp')),
    D.vv_neg, abs_neg]

/-- **`rv` is constant on an open disc, seen from a point outside it.** -/
theorem lg_sub_eq_of_not_mem {c r x y p : M} (hx : x ∈ D.oDisc c r) (hy : y ∈ D.oDisc c r)
    (hp : p ∉ D.oDisc c r) : D.lg (y - p) = D.lg (x - p) := by
  have hxp : x - p ≠ 0 := by
    intro h
    have := abs_vv_sub_of_not_mem hx hp
    rw [h, D.vv_zero, abs_zero] at this
    have hp' : |D.vv r| ≤ |D.vv (p - c)| := not_lt.mp hp
    have hr : 0 ≤ |D.vv r| := abs_nonneg _
    have hx' : |D.vv (x - c)| < |D.vv r| := hx
    linarith [abs_nonneg (D.vv (x - c))]
  have hyx : |D.vv (y - x)| < |D.vv (x - p)| := by
    rw [abs_vv_sub_of_not_mem hx hp]
    have : y - x = (y - c) + -(x - c) := by ring
    rw [this]
    refine lt_of_le_of_lt (D.abs_vv_add_le _ _) (max_lt (lt_of_lt_of_le hy (not_lt.mp hp)) ?_)
    rw [D.vv_neg, abs_neg]
    exact lt_of_lt_of_le hx (not_lt.mp hp)
  have e : y - p = (y - x) + (x - p) := by ring
  rw [e]
  exact (D.lg_add_eq_iff hxp).mpr hyx

/-- An open disc translated. -/
theorem oDisc_sub (c r a : M) : (fun x => x - a) '' D.oDisc c r = D.oDisc (c - a) r := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    show |D.vv (x - a - (c - a))| < _
    rwa [show x - a - (c - a) = x - c by ring]
  · intro hy
    refine ⟨y + a, ?_, by ring⟩
    show |D.vv (y + a - c)| < _
    rwa [show y + a - c = y - (c - a) by ring]

/-- A smaller disc around a point of a disc is contained in it. -/
theorem oDisc_subset {c r x s : M} (hx : x ∈ D.oDisc c r) (hs : |D.vv s| ≤ |D.vv r|) :
    D.oDisc x s ⊆ D.oDisc c r := by
  intro y hy
  show |D.vv (y - c)| < _
  have : y - c = (y - x) + (x - c) := by ring
  rw [this]
  exact lt_of_le_of_lt (D.abs_vv_add_le _ _) (max_lt (lt_of_lt_of_le hy hs) hx)

/-- Any point of an open disc is a center of it. -/
theorem oDisc_eq_of_mem {c r x : M} (hx : x ∈ D.oDisc c r) : D.oDisc x r = D.oDisc c r := by
  refine Set.Subset.antisymm (oDisc_subset hx le_rfl) (oDisc_subset ?_ le_rfl)
  show |D.vv (c - x)| < _
  rw [abs_vv_sub_comm]
  exact hx

end SignedValuedData

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M}

/-- The `rv`-disc of a nonzero `w ∈ KΔ` is the open disc of center and radius `w`. -/
theorem lg_eq_iff_mem_oDisc {w : M} (hw : w ∈ D.KΔ) (hw0 : w ≠ 0) (y : M) :
    D.lg y = w ↔ y ∈ D.oDisc w w := by
  rw [mem_oDisc, ← D.toSignedValuedData.lg_eq_lg_iff hw0, D.toSignedValuedData.lg_of_mem_KΔ hw]

end TKVFModel

end PseudoExp.Section2
