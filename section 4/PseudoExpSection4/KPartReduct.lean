module

public import PseudoExpSection4.ContrTail

/-!
# The fibers of a `K`-partition are definable in the `T_convex`-reduct

The paper applies results of Yin I to the fibers of a `K`-partition, reading them as sets
definable in the `T_convex`-reduct `(VF, 𝒪)` over the value `d` of the partition (and its
parameters). A `K`-partition (Definition 2.19, Section 2) describes its fibers by an
`L_TΓ`-formula, where the `Γ`-variables range over `K` and the relation symbols of `L` may be
applied to `Γ`-terms. Since the language of `T` is functional (Section 2's `Hypogenous`: the
order is its only relation symbol), such a formula only compares the values `vv(t)` of terms by
`=` and `≤`, and quantifies over `Γ = vv(VF)`; all of this is definable in `(VF, 𝒪)`.

* `cDefOn_vv_eq`, `cDefOn_vv_le`: comparisons of values.
* `cDefOn_realize_isTΓ`: an `L_TΓ`-formula, with its `Γ`-variables read as `vv` of field
  variables, defines a set definable in `(VF, 𝒪)` without parameters.
* `KPartition.cDefOn_fiber`: the set defined by the fiber formula of a `K`-partition at any `d`
  is definable in `(VF, 𝒪)` over `d` and the parameters of the partition.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M} {P : Set M}

/-! ### Comparisons -/

section Compare

variable {α : Type*} [Finite α]

theorem cDefOn_le {f g : (α → M) → M} (hf : D.CFun1 P f) (hg : D.CFun1 P g) :
    D.CDefOn P {u | f u ≤ g u} := by
  have hFG : D.CFunV P fun u => ![f u, g u] := by
    refine cFunV_of_coords fun j => ?_
    fin_cases j
    · exact hf
    · exact hg
  refine (CFunV.preimage' hFG (cDefOn_relMapL (P := P) hT.terms.le)).congr ?_
  ext u
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [D.interprets_terms.le]
  simp

theorem cDefOn_ne_zero {f : (α → M) → M} (hf : D.CFun1 P f) : D.CDefOn P {u | f u ≠ 0} := by
  have h0 : D.CFun1 P fun _ : α → M => (0 : M) :=
    (cFun1_lterm (tZero hT)).congr fun u => realize_tZero D.interprets_terms _
  exact (cDefOn_eq hf h0).compl

theorem vv_eq_iff {a b : M} : D.vv a = D.vv b ↔ (a = 0 ∧ b = 0) ∨
    (a ≠ 0 ∧ b ≠ 0 ∧ |D.vv (a / b)| ≤ 1 ∧ |D.vv (b / a)| ≤ 1 ∧ 0 < a / b) := by
  constructor
  · intro h
    by_cases ha : a = 0
    · subst ha
      left; refine ⟨rfl, ?_⟩
      by_contra hb
      rw [D.vv_zero] at h
      exact D.vv_ne_zero b hb h.symm
    · have hb : b ≠ 0 := by
        rintro rfl; rw [D.vv_zero] at h; exact D.vv_ne_zero a ha h
      right
      have hab : D.vv (a / b) = 1 := by
        rw [D.vv_div, h, div_self (D.vv_ne_zero b hb)]; exact hb
      have hba : D.vv (b / a) = 1 := by
        rw [D.vv_div, h, div_self (D.vv_ne_zero b hb)]; exact ha
      refine ⟨ha, hb, by rw [hab]; simp, by rw [hba]; simp, ?_⟩
      by_contra hneg
      have := D.vv_nonpos_of_nonpos (not_lt.mp hneg)
      rw [hab] at this
      exact absurd this (by norm_num)
  · rintro (⟨rfl, rfl⟩ | ⟨ha, hb, h1, h2, hpos⟩)
    · rfl
    · have hab0 : D.vv (a / b) ≠ 0 := D.vv_ne_zero _ (div_ne_zero ha hb)
      have hinv : D.vv (b / a) = (D.vv (a / b))⁻¹ := by
        rw [← D.vv_inv (div_ne_zero ha hb), inv_div]
      rw [hinv, abs_inv] at h2
      have hpos' : 0 < |D.vv (a / b)| := abs_pos.mpr hab0
      have hone : |D.vv (a / b)| = 1 :=
        le_antisymm h1 (by rwa [inv_le_one₀ hpos'] at h2)
      have hvpos : 0 < D.vv (a / b) := D.vv_pos hpos
      rw [abs_of_pos hvpos] at hone
      rw [D.vv_div hb] at hone
      exact (div_eq_one_iff_eq (D.vv_ne_zero b hb)).mp hone

theorem cDefOn_vv_eq {f g : (α → M) → M} (hf : D.CFun1 P f) (hg : D.CFun1 P g) :
    D.CDefOn P {u | D.vv (f u) = D.vv (g u)} := by
  have h0 : D.CFun1 P fun _ : α → M => (0 : M) :=
    (cFun1_lterm (tZero hT)).congr fun u => realize_tZero D.interprets_terms _
  refine (((cDefOn_eq hf h0).inter (cDefOn_eq hg h0)).union
    ((cDefOn_ne_zero hf).inter ((cDefOn_ne_zero hg).inter ((cDefOn_mem_O (hf.div hg)).inter
      ((cDefOn_mem_O (hg.div hf)).inter
        ((cDefOn_le h0 (hf.div hg)).inter (cDefOn_ne_zero (hf.div hg)))))))).congr ?_
  ext u
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, vv_eq_iff]
  constructor
  · rintro (h | ⟨h1, h2, h3, h4, h5, h6⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2, h3, h4, lt_of_le_of_ne h5 (Ne.symm h6)⟩
  · rintro (h | ⟨h1, h2, h3, h4, h5⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2, h3, h4, h5.le, h5.ne'⟩

theorem vv_le_iff {a b : M} : D.vv a ≤ D.vv b ↔ a ≤ b ∨ D.vv a = D.vv b := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    exact hc.2 (le_antisymm h (D.vv_mono hc.1.le))
  · rintro (h | h)
    · exact D.vv_mono h
    · exact h.le

theorem cDefOn_vv_le {f g : (α → M) → M} (hf : D.CFun1 P f) (hg : D.CFun1 P g) :
    D.CDefOn P {u | D.vv (f u) ≤ D.vv (g u)} := by
  refine ((cDefOn_le hf hg).union (cDefOn_vv_eq hf hg)).congr ?_
  ext u
  simp only [Set.mem_union, Set.mem_ofPred_eq, vv_le_iff]

end Compare

/-! ### Quantifiers -/

theorem cDefOn_forall_ext {α β : Type*} [Finite α] [Finite β] (e : α → β)
    (ext : (α → M) → M → (β → M)) (hext1 : ∀ w x, ext w x ∘ e = w)
    (hext2 : ∀ v : β → M, ∃ x, v = ext (v ∘ e) x) {S' : Set (β → M)} (h : D.CDefOn P S') :
    D.CDefOn P {w | ∀ x, ext w x ∈ S'} := by
  refine (h.compl.image_comp e).compl.congr ?_
  ext w
  simp only [Set.mem_compl_iff, Set.mem_image, Set.mem_ofPred_eq, not_exists, not_and]
  constructor
  · intro hw x
    by_contra hx
    exact hw _ hx (hext1 w x)
  · intro hw v hv hve
    obtain ⟨x, hx⟩ := hext2 v
    rw [hx, hve] at hv
    exact hv (hw x)

/-! ### Terms and formulas of `L_TΓ` -/

section Formulas

variable (D) in
/-- Realization with the `Γ`-variables read as `vv` of field variables. -/
def realizeV {nv ng : ℕ} (φ : FForm L nv ng) (w : Fin nv ⊕ Fin ng → M) : Prop :=
  letI := D.toLTKStructure
  φ.Realize (fun i => w (Sum.inl i)) fun j => D.vv (w (Sum.inr j))

theorem cFun1_isTV {nv ng : ℕ} {t : FTerm L nv ng .vf} (ht : t.IsTV) :
    D.CFun1 ∅ fun w : Fin nv ⊕ Fin ng → M => (letI := D.toLTKStructure;
      t.realize (fun i => w (Sum.inl i)) fun j => D.vv (w (Sum.inr j))) := by
  induction ht with
  | varV i => exact cFun1_var (Sum.inl i)
  | funV f ts _ ih => exact CFun1.funMap f ih

theorem exists_cFun1_isTG {nv ng : ℕ} {t : FTerm L nv ng .g} (ht : t.IsTG) :
    ∃ f : (Fin nv ⊕ Fin ng → M) → M, D.CFun1 ∅ f ∧ ∀ w, (letI := D.toLTKStructure;
      t.realize (fun i => w (Sum.inl i)) fun j => D.vv (w (Sum.inr j))) = D.vv (f w) := by
  cases ht with
  | varG j => exact ⟨fun w => w (Sum.inr j), cFun1_var _, fun w => rfl⟩
  | vv s hs => exact ⟨_, cFun1_isTV hs, fun w => rfl⟩

/-- **The bridge**: an `L_TΓ`-formula, with its `Γ`-variables read as `vv` of field variables,
defines a set that is definable in the `T_convex`-reduct without parameters. -/
theorem cDefOn_realize_isTΓ : ∀ {nv ng : ℕ} {φ : FForm L nv ng}, φ.IsTΓ →
    D.CDefOn ∅ {w : Fin nv ⊕ Fin ng → M | D.realizeV φ w}
  | _, _, _, .falsum => cdefOn_empty.congr (by ext w; simp [realizeV, FForm.Realize])
  | _, _, _, .equalV ht ht' => (cDefOn_eq (cFun1_isTV ht) (cFun1_isTV ht')).congr rfl
  | _, _, _, .equalG ht ht' => by
    obtain ⟨f, hf, ef⟩ := exists_cFun1_isTG (D := D) ht
    obtain ⟨g, hg, eg⟩ := exists_cFun1_isTG (D := D) ht'
    refine (cDefOn_vv_eq hf hg).congr ?_
    ext w
    simp only [Set.mem_ofPred_eq, realizeV, FForm.Realize]
    rw [ef, eg]
  | _, _, _, @FForm.IsTΓ.relV _ nv ng n R ts hts => by
    obtain ⟨h2, hR⟩ := hT.functional n R
    subst h2
    obtain rfl : R = hT.terms.le := hR
    refine (cDefOn_le (cFun1_isTV (hts 0)) (cFun1_isTV (hts 1))).congr ?_
    ext w
    simp only [Set.mem_ofPred_eq, realizeV, FForm.Realize]
    exact (D.interprets_terms.le (fun i => (letI := D.toLTKStructure;
      (ts i).realize (fun i => w (Sum.inl i)) fun j => D.vv (w (Sum.inr j))))).symm
  | _, _, _, @FForm.IsTΓ.relG _ nv ng n R ts hts => by
    obtain ⟨h2, hR⟩ := hT.functional n R
    subst h2
    obtain rfl : R = hT.terms.le := hR
    obtain ⟨f, hf, ef⟩ := exists_cFun1_isTG (D := D) (hts 0)
    obtain ⟨g, hg, eg⟩ := exists_cFun1_isTG (D := D) (hts 1)
    refine (cDefOn_vv_le hf hg).congr ?_
    ext w
    simp only [Set.mem_ofPred_eq, realizeV, FForm.Realize]
    refine Iff.trans ?_ (D.interprets_terms.le (fun i => (letI := D.toLTKStructure;
      (ts i).realize (fun i => w (Sum.inl i)) fun j => D.vv (w (Sum.inr j))))).symm
    rw [ef w, eg w]
  | _, _, _, .imp h h' => by
    refine ((cDefOn_realize_isTΓ h).compl.union (cDefOn_realize_isTΓ h')).congr ?_
    ext w
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, realizeV, FForm.Realize]
    tauto
  | nv, ng, _, @FForm.IsTΓ.allV _ _ _ φ h => by
    refine (cDefOn_forall_ext (Sum.map Fin.castSucc id)
      (fun w x => Sum.elim (Fin.snoc (fun i => w (Sum.inl i)) x) fun j => w (Sum.inr j))
      (fun w x => ?_) (fun v => ⟨v (Sum.inl (Fin.last nv)), ?_⟩)
      (cDefOn_realize_isTΓ h)).congr ?_
    · funext z; cases z <;> simp
    · funext z
      rcases z with i | j
      · induction i using Fin.lastCases <;> simp
      · simp
    · ext w
      simp only [Set.mem_ofPred_eq, realizeV, FForm.Realize, Sum.elim_inl, Sum.elim_inr]
  | nv, ng, _, @FForm.IsTΓ.allG _ _ _ φ h => by
    refine (cDefOn_forall_ext (Sum.map id Fin.castSucc)
      (fun w x => Sum.elim (fun i => w (Sum.inl i)) (Fin.snoc (fun j => w (Sum.inr j)) x))
      (fun w x => ?_) (fun v => ⟨v (Sum.inr (Fin.last ng)), ?_⟩)
      (cDefOn_realize_isTΓ h)).congr ?_
    · funext z; cases z <;> simp
    · funext z
      rcases z with i | j
      · simp
      · induction j using Fin.lastCases <;> simp
    · ext w
      simp only [Set.mem_ofPred_eq, realizeV, FForm.Realize, Sum.elim_inl, Sum.elim_inr]
      have hsnoc : ∀ x : M, (fun j : Fin (ng + 1) => D.vv
          ((Fin.snoc (fun j => w (Sum.inr j)) x : Fin (ng + 1) → M) j)) =
          Fin.snoc (fun j => D.vv (w (Sum.inr j))) (D.vv x) := by
        intro x; funext j
        induction j using Fin.lastCases <;> simp
      simp only [hsnoc]
      constructor
      · intro h k hk
        have hk' : k ∈ D.K := hk
        by_cases hk0 : k = 0
        · have := h 0
          rwa [D.vv_zero, ← hk0] at this
        · have := h (D.π k)
          rwa [D.vv_π k hk' hk0] at this
      · intro h x
        refine h _ ?_
        show D.vv x ∈ D.K
        by_cases hx : x = 0
        · rw [hx, D.vv_zero]; exact D.K.zero_mem
        · exact D.vv_mem x hx

end Formulas

/-! ### The fibers of a `K`-partition -/

/-- **The fibers of a `K`-partition are definable in the `T_convex`-reduct**, over the value of
the partition and its parameters. -/
theorem KPartition.cDefOn_fiber {n : ℕ} {A : Set (Fin n → M)} (Pk : D.KPartition A)
    (d : Fin Pk.m → M) :
    D.CDefOn (Set.range d ∪ Set.range Pk.c) {x | (letI := D.toLTKStructure;
      Pk.φ.Realize (Fin.append (Fin.append x d) Pk.c) Fin.elim0)} := by
  have hF : D.CFunV (Set.range d ∪ Set.range Pk.c) fun x : Fin n → M =>
      (Sum.elim (Fin.append (Fin.append x d) Pk.c) Fin.elim0 : Fin (n + Pk.m + Pk.q) ⊕ Fin 0 → M) := by
    refine cFunV_of_coords fun z => ?_
    rcases z with z | z
    · simp only [Sum.elim_inl]
      refine Fin.addCases (fun z => ?_) (fun j => ?_) z
      · simp only [Fin.append_left]
        refine Fin.addCases (fun i => ?_) (fun j => ?_) z
        · simp only [Fin.append_left]; exact cFun1_var i
        · simp only [Fin.append_right]; exact cFun1_const (Or.inl ⟨j, rfl⟩)
      · simp only [Fin.append_right]; exact cFun1_const (Or.inr ⟨j, rfl⟩)
    · exact z.elim0
  refine (CFunV.preimage' hF ((cDefOn_realize_isTΓ Pk.isTΓ).mono
    (Set.empty_subset _))).congr ?_
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, realizeV, Sum.elim_inl, Sum.elim_inr]
  have e : (fun j : Fin 0 => D.vv ((Fin.elim0 : Fin 0 → M) j)) = Fin.elim0 :=
    funext fun j => j.elim0
  rw [e]

/-- The fiber of a `K`-partition through a point of `A` is definable in the `T_convex`-reduct,
and every set `{x ∈ A | p(x) = d}` is. -/
theorem KPartition.cDefOn_slice {n : ℕ} {A : Set (Fin n → M)} (Pk : D.KPartition A)
    (d : Fin Pk.m → M) :
    D.CDefOn (Set.range d ∪ Set.range Pk.c) {x | x ∈ A ∧ Pk.p x = d} := by
  by_cases hd : ∃ x₀ ∈ A, Pk.p x₀ = d
  · obtain ⟨x₀, hx₀, rfl⟩ := hd
    refine (Pk.cDefOn_fiber (Pk.p x₀)).congr ?_
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [Pk.fib x₀ x]
    exact ⟨fun h => ⟨(Pk.uniform x₀ x h).mpr hx₀, h⟩, fun h => h.2⟩
  · refine cdefOn_empty.congr ?_
    ext x
    simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff, not_and]
    exact fun hx h => hd ⟨x, hx, h⟩

end TKVFModel

end PseudoExp.Section2
