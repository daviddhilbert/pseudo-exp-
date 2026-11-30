module

public import PseudoExpSection4.TagAdd

/-!
# Proposition 4.25: the kernel of `𝕃`

* `RelUnaryV`: Definition 4.15 (relatively unary in the `(i, i)`-coordinate, with `A' = A`) for
  sets `A ⊆ VF^n × KΔ^m`, `B ⊆ VF^n × KΔ^{m'}` in the representation of the standard
  contractions; `relUnaryV_iff_relUnary`: it is `RelUnary` with `A' = A`, `B' = B`, `j = i`
  (and `B` definable). `RUChainV`: a composition of such bijections.
* `Lemma417Input`: **Lemma 4.17**, the form used in this file: a definable bijection
  `f : A → B` is, on the pieces of a definable finite partition of `A`, a composition of
  relatively unary bijections. It is derived from Yin I, Lemma 5.24 (the cited `YinLemma524`),
  by a `K`-partition and compactness, as in the paper: `Hyp4X.lemma417Input_of_yin`
  (`Lemma417Full`).
* `Hyp4X.contrVal_eq_of_relUnary`: a relatively unary bijection does not change the class of a
  standard contraction (Corollary 4.22 in an order that starts with the coordinate `i`, and the
  independence of the order).
* `Hyp4X.contrVal_union`, `Hyp4X.contrVal_iUnion`: the class is additive over a definable finite
  partition (a tag in `K` separates the pieces, then the additivity along a `KΔ`-coordinate).
  This replaces the remark after Lemma 4.17 (a bijection that is piecewise a composition of
  relatively unary bijections is such a composition), which is not needed in this form.
* `Hyp4X.contrVal_eq_of_bij`: **standard contractions of definably bijective sets have the same
  class** (the stronger claim behind Proposition 4.25).
* `Hyp4X.contrVal_padN_liftG`: the standard contraction of (a padding of) `𝕃U` has the class of
  `U`.
* `Hyp4X.prop_4_25`: **Proposition 4.25**: `[𝕃U] = [𝕃V]` if and only if `([U], [V]) ∈ isp`.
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

open SignedValuedData Equiv

variable {D : TKVFModel hT hexp M} {S : Set M}

/-! ### Relatively unary bijections and Lemma 4.17 -/

/-- **Definition 4.15** (relatively unary in the `(i, i)`-coordinate, `A' = A`), for
`A ⊆ VF^n × KΔ^m` and `B ⊆ VF^n × KΔ^{m'}`: an `S`-definable bijection `G : A → B` that keeps
the `VF`-coordinates other than `i`. -/
structure RelUnaryV (D : TKVFModel hT hexp M) (S : Set M) {n m m' : ℕ} (i : Fin n)
    (A : Set (Fin (n + m) → M)) (B : Set (Fin (n + m') → M))
    (G : (Fin (n + m) → M) → (Fin (n + m') → M)) : Prop where
  defA : D.TKDef S A
  defB : D.TKDef S B
  tailA : D.KTail A
  tailB : D.KTail B
  tkFunV : D.TKFunV S G
  bij : Set.BijOn G A B
  unary : ∀ x ∈ A, ∀ j, j ≠ i → G x (Fin.castAdd m' j) = x (Fin.castAdd m j)

/-- `RelUnaryV` is Definition 4.15 in the form `RelUnary` (module `RelUnary`) with `A' = A`,
`B' = B` and `j = i`, read in `M^(k+1+m)` and `M^(k+1+m')`; `RelUnaryV` also records that `B` is
definable. -/
theorem relUnaryV_iff_relUnary {k m m' : ℕ} (i : Fin (k + 1)) (A : Set (Fin (k + 1 + m) → M))
    (B : Set (Fin (k + 1 + m') → M)) (G : (Fin (k + 1 + m) → M) → (Fin (k + 1 + m') → M)) :
    D.RelUnaryV S i A B G ↔
      D.RelUnary S (Nat.le_add_right (k + 1) m) (Nat.le_add_right (k + 1) m') A A B B i i G ∧
        D.TKDef S B := by
  have htail : ∀ {q : ℕ} (X : Set (Fin (k + 1 + q) → M)), D.KTail X ↔ D.KDTail k X := by
    intro q X
    constructor
    · intro h x hx l hl
      obtain ⟨l', rfl⟩ : ∃ l' : Fin q, Fin.natAdd (k + 1) l' = l :=
        ⟨⟨l.val - (k + 1), by omega⟩, Fin.ext (by simp; omega)⟩
      refine h (fun r => x (Fin.castAdd q r)) (fun r => x (Fin.natAdd (k + 1) r)) ?_ l'
      show Fin.append _ _ ∈ X
      convert hx using 1
      funext z
      refine Fin.addCases (fun r => ?_) (fun r => ?_) z <;> simp
    · intro h a c hc l
      have := h _ hc (Fin.natAdd (k + 1) l) (by simp)
      rwa [Fin.append_right] at this
  have hcast : ∀ {q : ℕ} (j : Fin (k + 1)),
      (Fin.castLE (Nat.le_add_right (k + 1) q) j : Fin (k + 1 + q)) = Fin.castAdd q j :=
    fun _ => Fin.ext rfl
  constructor
  · intro h
    refine ⟨⟨subset_rfl, subset_rfl, (htail A).mp h.tailA, (htail B).mp h.tailB, h.defA, h.defA,
      h.tkFunV, h.bij, h.bij.image_eq, fun x hx => absurd hx.1 hx.2, fun x hx => ?_⟩, h.defB⟩
    funext r
    simp only [prOther, hcast]
    exact h.unary x hx _ (Fin.succAbove_ne i r)
  · rintro ⟨h, hB⟩
    refine ⟨h.defA, hB, (htail A).mpr h.tailA, (htail B).mpr h.tailB, h.tkFunV, h.bij,
      fun x hx j hj => ?_⟩
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj
    have := congrFun (h.unary x hx) r
    simp only [prOther, hcast] at this
    exact this

/-- A composition of relatively unary bijections, from `A` onto `C`, with composite `F`. -/
inductive RUChainV (D : TKVFModel hT hexp M) (S : Set M) (n : ℕ) : (m m' : ℕ) →
    Set (Fin (n + m) → M) → Set (Fin (n + m') → M) →
    ((Fin (n + m) → M) → (Fin (n + m') → M)) → Prop
  | nil {m : ℕ} (A : Set (Fin (n + m) → M)) : RUChainV D S n m m A A id
  | cons {m m' m'' : ℕ} {A : Set (Fin (n + m) → M)} {B : Set (Fin (n + m') → M)}
      {C : Set (Fin (n + m'') → M)} {i : Fin n} {G : (Fin (n + m) → M) → (Fin (n + m') → M)}
      {F : (Fin (n + m') → M) → (Fin (n + m'') → M)} (hG : D.RelUnaryV S i A B G)
      (hF : RUChainV D S n m' m'' B C F) : RUChainV D S n m m'' A C (F ∘ G)

/-- **Lemma 4.17**, the form used in this file: for `S`-definable `A ⊆ VF^k × KΔ^m`,
`B ⊆ VF^k × KΔ^{m'}` (`k ≥ 1`) and an `S`-definable bijection `f : A → B`, there is an
`S`-definable finite partition `(P t)` of `A` such that each `f ↾ P t` is a composition of
relatively unary bijections. It is derived from Yin I, Lemma 5.24, in
`Hyp4X.lemma417Input_of_yin`. -/
def Lemma417Input (D : TKVFModel hT hexp M) (S : Set M) : Prop :=
  ∀ {n₀ m m' : ℕ} (A : Set (Fin (n₀ + 1 + m) → M)) (B : Set (Fin (n₀ + 1 + m') → M))
    (f : (Fin (n₀ + 1 + m) → M) → (Fin (n₀ + 1 + m') → M)),
    D.TKDef S A → D.TKDef S B → D.KTail A → D.KTail B → D.TKFunV S f → Set.BijOn f A B →
    ∃ (r : ℕ) (P : Fin r → Set (Fin (n₀ + 1 + m) → M)), (∀ t, D.TKDef S (P t)) ∧
      Pairwise (fun s t => Disjoint (P s) (P t)) ∧ (⋃ t, P t) = A ∧
      ∀ t, ∃ G, RUChainV D S (n₀ + 1) m m' (P t) (f '' P t) G ∧ Set.EqOn G f (P t)

theorem deg_empty {N : ℕ} (x : Fin N → M) : deg (∅ : Finset (Fin N)) x = 0 := by
  simp [deg]

/-! ### Invariance under relatively unary bijections -/

/-- A relatively unary bijection does not change the class of a standard contraction. -/
theorem Hyp4X.contrVal_eq_of_relUnary (H : D.Hyp4X S) (hF : VdDFamily H.vdd)
    (hin : Lemma423Input D S H.vdd) {n₀ m m' : ℕ} {i : Fin (n₀ + 1)}
    {A : Set (Fin (n₀ + 1 + m) → M)} {B : Set (Fin (n₀ + 1 + m') → M)}
    {G : (Fin (n₀ + 1 + m) → M) → (Fin (n₀ + 1 + m') → M)} (hG : D.RelUnaryV S i A B G)
    {c c' : DimEuler2} (hc : ContrVal S H.vdd (n₀ + 1) m ∅ A c)
    (hc' : ContrVal S H.vdd (n₀ + 1) m' ∅ B c') : c = c' := by
  set σ : Perm (Fin (n₀ + 1)) := swap i (Fin.last n₀) with hσ
  have hσσ : ∀ {k : ℕ} (x : Fin (n₀ + 1 + k) → M), (x ∘ vfPerm σ) ∘ vfPerm σ = x := by
    intro k x
    funext q
    have e : vfPerm (m := k) σ * vfPerm σ = 1 := by
      rw [← vfPerm_mul, hσ, swap_mul_self, vfPerm_one]
    have := congrArg (fun p : Perm (Fin (n₀ + 1 + k)) => x (p q)) e
    show x (vfPerm σ (vfPerm σ q)) = x q
    simpa only [Perm.mul_apply, Perm.one_apply] using this
  set G₁ : (Fin (n₀ + 1 + m) → M) → (Fin (n₀ + 1 + m') → M) :=
    fun x => G (x ∘ vfPerm σ) ∘ vfPerm σ with hG₁
  have hG₁f : D.TKFunV S G₁ :=
    ((tkFunV_comp_map (D := D) (P := S) (vfPerm (m := m) σ)).comp hG.tkFunV).comp
      (tkFunV_comp_map (D := D) (P := S) (vfPerm (m := m') σ))
  have hb : Set.BijOn G₁ (permV σ A) (permV σ B) := by
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
    · show G₁ x ∘ vfPerm σ ∈ B
      simp only [hG₁]
      rw [hσσ]
      exact hG.bij.mapsTo hx
    · have h1 : G (x ∘ vfPerm σ) = G (y ∘ vfPerm σ) := by
        have := congrArg (· ∘ vfPerm σ) hxy
        simpa only [hG₁, hσσ] using this
      have h2 := hG.bij.injOn hx hy h1
      have := congrArg (· ∘ vfPerm σ) h2
      simpa only [hσσ] using this
    · obtain ⟨z, hz, hze⟩ := hG.bij.surjOn hy
      refine ⟨z ∘ vfPerm σ, ?_, ?_⟩
      · show (z ∘ vfPerm σ) ∘ vfPerm σ ∈ A
        rwa [hσσ]
      · simp only [hG₁]
        rw [hσσ, hze, hσσ]
  have hrel : ∀ x ∈ permV σ A, ∀ i' : Fin n₀,
      G₁ x (Fin.castAdd m' i'.castSucc) = x (Fin.castAdd m i'.castSucc) := by
    intro x hx i'
    have hk : σ i'.castSucc ≠ i := by
      intro e
      have := congrArg σ e
      rw [hσ, swap_apply_self, swap_apply_left] at this
      exact (Fin.castSucc_lt_last i').ne this
    simp only [hG₁, Function.comp_apply, vfPerm_castAdd]
    rw [hG.unary _ hx _ hk]
    simp only [Function.comp_apply, vfPerm_castAdd, hσ, swap_apply_self]
  have hdeg : ∀ x ∈ permV σ A, deg (∅ : Finset (Fin m')) (fun l => G₁ x (Fin.natAdd (n₀ + 1) l)) =
      deg (∅ : Finset (Fin m)) (fun l => x (Fin.natAdd (n₀ + 1) l)) := fun _ _ => by
    rw [deg_empty, deg_empty]
  obtain ⟨c₁, hc₁⟩ := H.exists_contrVal (n₀ + 1) (∅ : Finset (Fin m))
    (tkDef_permV (σ := σ) hG.defA) (kTail_permV hG.tailA)
  obtain ⟨c₂, hc₂⟩ := H.exists_contrVal (n₀ + 1) (∅ : Finset (Fin m'))
    (tkDef_permV (σ := σ) hG.defB) (kTail_permV hG.tailB)
  have e12 := H.cor_4_22 hF (tkDef_permV hG.defA) (tkDef_permV hG.defB) (kTail_permV hG.tailA)
    (kTail_permV hG.tailB) hG₁f hb hrel hdeg hc₁ hc₂
  have e1 : c = c₁ := H.contrVal_perm hF hin hG.defA hG.tailA 1 σ (by rwa [permV_one]) hc₁
  have e2 : c' = c₂ := H.contrVal_perm hF hin hG.defB hG.tailB 1 σ (by rwa [permV_one]) hc₂
  rw [e1, e2]
  exact e12

/-- A composition of relatively unary bijections does not change the class of a standard
contraction. -/
theorem Hyp4X.contrVal_eq_of_chain (H : D.Hyp4X S) (hF : VdDFamily H.vdd)
    (hin : Lemma423Input D S H.vdd) {n₀ m m' : ℕ} {A : Set (Fin (n₀ + 1 + m) → M)}
    {B : Set (Fin (n₀ + 1 + m') → M)} {G : (Fin (n₀ + 1 + m) → M) → (Fin (n₀ + 1 + m') → M)}
    (hch : RUChainV D S (n₀ + 1) m m' A B G) :
    D.TKDef S A → D.KTail A → ∀ {c c' : DimEuler2}, ContrVal S H.vdd (n₀ + 1) m ∅ A c →
      ContrVal S H.vdd (n₀ + 1) m' ∅ B c' → c = c' := by
  induction hch with
  | nil A =>
    intro hA hK c c' hc hc'
    exact H.contrVal_unique hF hA hK hc hc'
  | @cons m m' m'' A B C i G F hG _ ih =>
    intro _ _ c c' hc hc'
    obtain ⟨c₁, hc₁⟩ := H.exists_contrVal (n₀ + 1) (∅ : Finset (Fin m')) hG.defB hG.tailB
    rw [H.contrVal_eq_of_relUnary hF hin hG hc hc₁]
    exact ih hG.defB hG.tailB hc₁ hc'

/-! ### Additivity over a finite partition -/

section Tag

variable {n m : ℕ}

/-- Drop the last `KΔ`-coordinate. -/
def dropT (y : Fin (n + (m + 1)) → M) : Fin (n + m) → M :=
  Fin.append (fun i => y (Fin.castAdd (m + 1) i)) fun l => y (Fin.natAdd n l.castSucc)

/-- Append a last `KΔ`-coordinate `t`. -/
def appT (x : Fin (n + m) → M) (t : M) : Fin (n + (m + 1)) → M :=
  Fin.append (fun i => x (Fin.castAdd m i)) (Fin.snoc (fun l => x (Fin.natAdd n l)) t)

theorem dropT_appT (x : Fin (n + m) → M) (t : M) : dropT (appT x t) = x := by
  funext q
  refine Fin.addCases (fun i => ?_) (fun l => ?_) q <;>
    simp [dropT, appT, Fin.append_left, Fin.append_right]

theorem appT_last (x : Fin (n + m) → M) (t : M) :
    appT x t (Fin.natAdd n (Fin.last m)) = t := by
  unfold appT
  rw [Fin.append_right, Fin.snoc_last]

theorem eq_of_dropT {y y' : Fin (n + (m + 1)) → M} (h : dropT y = dropT y')
    (ht : y (Fin.natAdd n (Fin.last m)) = y' (Fin.natAdd n (Fin.last m))) : y = y' := by
  funext q
  refine Fin.addCases (fun i => ?_) (fun l => ?_) q
  · have := congrFun h (Fin.castAdd m i)
    simpa [dropT, Fin.append_left] using this
  · induction l using Fin.lastCases with
    | last => exact ht
    | cast l =>
      have := congrFun h (Fin.natAdd n l)
      simpa [dropT, Fin.append_right] using this

theorem dropT_append (a : Fin n → M) (c : Fin (m + 1) → M) :
    dropT (Fin.append a c : Fin (n + (m + 1)) → M) = Fin.append a fun l => c l.castSucc := by
  funext q
  refine Fin.addCases (fun i => ?_) (fun l => ?_) q <;>
    simp [dropT, Fin.append_left, Fin.append_right]

theorem tkFunV_dropT {P : Set M} : D.TKFunV P (dropT (n := n) (m := m)) := by
  refine tkFunV_of_coords fun q => ?_
  refine Fin.addCases (fun i => ?_) (fun l => ?_) q
  · simp only [dropT, Fin.append_left]; exact tkFun1_var _
  · simp only [dropT, Fin.append_right]; exact tkFun1_var _

/-- `A₁ ⊔ A₂`, the pieces separated by a last coordinate `0` or `1`. -/
def tagSet (A₁ A₂ : Set (Fin (n + m) → M)) : Set (Fin (n + (m + 1)) → M) :=
  {y | (dropT y ∈ A₁ ∧ y (Fin.natAdd n (Fin.last m)) = 0) ∨
    (dropT y ∈ A₂ ∧ y (Fin.natAdd n (Fin.last m)) = 1)}

theorem tkDef_tagSet {A₁ A₂ : Set (Fin (n + m) → M)} (h₁ : D.TKDef S A₁) (h₂ : D.TKDef S A₂)
    (h0 : (0 : M) ∈ S) (h1 : (1 : M) ∈ S) : D.TKDef S (tagSet A₁ A₂) := by
  have e0 : D.TKDef S {y : Fin (n + (m + 1)) → M | y (Fin.natAdd n (Fin.last m)) = 0} :=
    tkDef_eq (tkFun1_var _) (tkFun1_const h0)
  have e1 : D.TKDef S {y : Fin (n + (m + 1)) → M | y (Fin.natAdd n (Fin.last m)) = 1} :=
    tkDef_eq (tkFun1_var _) (tkFun1_const h1)
  exact ((tkFunV_dropT.preimage h₁).inter e0).union ((tkFunV_dropT.preimage h₂).inter e1)

theorem kTail_tagSet {A₁ A₂ : Set (Fin (n + m) → M)} (k₁ : D.KTail A₁) (k₂ : D.KTail A₂) :
    D.KTail (tagSet A₁ A₂) := by
  intro a c hc l
  have hc' : Fin.append a c ∈ tagSet A₁ A₂ := hc
  simp only [tagSet, Set.mem_setOf_eq, dropT_append, Fin.append_right] at hc'
  induction l using Fin.lastCases with
  | last =>
    rcases hc' with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
    · exact D.zero_mem_KΔ
    · exact D.K_subset_KΔ D.K.one_mem
  | cast l =>
    rcases hc' with ⟨h, -⟩ | ⟨h, -⟩
    · exact k₁ a _ h l
    · exact k₂ a _ h l

theorem bijOn_dropT_tagSet {A₁ A₂ : Set (Fin (n + m) → M)} (hd : Disjoint A₁ A₂) :
    Set.BijOn dropT (tagSet A₁ A₂) (A₁ ∪ A₂) := by
  refine ⟨fun y hy => ?_, fun y hy y' hy' e => ?_, fun x hx => ?_⟩
  · rcases hy with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  · refine eq_of_dropT e ?_
    rcases hy with ⟨h, ht⟩ | ⟨h, ht⟩ <;> rcases hy' with ⟨h', ht'⟩ | ⟨h', ht'⟩
    · rw [ht, ht']
    · exact absurd (e ▸ h) (Set.disjoint_left.1 hd |> fun hd' => fun hh => hd' hh h')
    · exact absurd (e ▸ h) (Set.disjoint_right.1 hd |> fun hd' => fun hh => hd' hh h')
    · rw [ht, ht']
  · rcases hx with hx | hx
    · exact ⟨appT x 0, Or.inl ⟨by rw [dropT_appT]; exact hx, appT_last x 0⟩, dropT_appT x 0⟩
    · exact ⟨appT x 1, Or.inr ⟨by rw [dropT_appT]; exact hx, appT_last x 1⟩, dropT_appT x 1⟩

theorem bijOn_dropT_tsl_zero {A₁ A₂ : Set (Fin (n + m) → M)} :
    Set.BijOn dropT (tsl (tagSet A₁ A₂) (Fin.last m) {0}) A₁ := by
  refine ⟨fun y hy => ?_, fun y hy y' hy' e => ?_, fun x hx => ?_⟩
  · obtain ⟨hy, ht⟩ := hy
    rcases hy with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd (h.symm.trans ht) one_ne_zero
  · exact eq_of_dropT e (hy.2.trans hy'.2.symm)
  · exact ⟨appT x 0, ⟨Or.inl ⟨by rw [dropT_appT]; exact hx, appT_last x 0⟩, appT_last x 0⟩,
      dropT_appT x 0⟩

theorem bijOn_dropT_tsl_ne {A₁ A₂ : Set (Fin (n + m) → M)} :
    Set.BijOn dropT (tsl (tagSet A₁ A₂) (Fin.last m) {0}ᶜ) A₂ := by
  have hone : ∀ y ∈ tsl (tagSet A₁ A₂) (Fin.last m) {0}ᶜ,
      dropT y ∈ A₂ ∧ y (Fin.natAdd n (Fin.last m)) = 1 := by
    rintro y ⟨hy, ht⟩
    rcases hy with ⟨-, h⟩ | h
    · exact absurd h ht
    · exact h
  refine ⟨fun y hy => (hone y hy).1, fun y hy y' hy' e => ?_, fun x hx => ?_⟩
  · exact eq_of_dropT e ((hone y hy).2.trans (hone y' hy').2.symm)
  · refine ⟨appT x 1, ⟨Or.inr ⟨by rw [dropT_appT]; exact hx, appT_last x 1⟩, ?_⟩, dropT_appT x 1⟩
    show appT x 1 (Fin.natAdd n (Fin.last m)) ∉ ({0} : Set M)
    rw [appT_last]
    exact one_ne_zero

end Tag

theorem kTail_union {n m : ℕ} {A₁ A₂ : Set (Fin (n + m) → M)} (k₁ : D.KTail A₁)
    (k₂ : D.KTail A₂) : D.KTail (A₁ ∪ A₂) := by
  rintro a c (hc | hc) l
  · exact k₁ a c hc l
  · exact k₂ a c hc l

/-- **Additivity** of the class of a standard contraction over a disjoint union. -/
theorem Hyp4X.contrVal_union (H : D.Hyp4X S) (hF : VdDFamily H.vdd) {n₀ m : ℕ}
    {A₁ A₂ : Set (Fin (n₀ + 1 + m) → M)} (h₁ : D.TKDef S A₁) (h₂ : D.TKDef S A₂)
    (k₁ : D.KTail A₁) (k₂ : D.KTail A₂) (hd : Disjoint A₁ A₂) {c c₁ c₂ : DimEuler2}
    (hc : ContrVal S H.vdd (n₀ + 1) m ∅ (A₁ ∪ A₂) c) (hc₁ : ContrVal S H.vdd (n₀ + 1) m ∅ A₁ c₁)
    (hc₂ : ContrVal S H.vdd (n₀ + 1) m ∅ A₂ c₂) : c = c₁ + c₂ := by
  have h0 : (0 : M) ∈ S := zero_mem_of_closed H.closed
  have h1 : (1 : M) ∈ S := one_mem_of_closed H.closed
  have hZ := tkDef_tagSet h₁ h₂ h0 h1
  have hKZ := kTail_tagSet k₁ k₂
  obtain ⟨cZ, hcZ⟩ := H.exists_contrVal (n₀ + 1) (∅ : Finset (Fin (m + 1))) hZ hKZ
  have hV : D.TKDef S {u : Fin 1 → M | u 0 ∈ ({0} : Set M)} :=
    tkDef_eq (tkFun1_var 0) (tkFun1_const h0)
  obtain ⟨ca, cb, ha, hb, e⟩ := H.contrVal_tsl hV hcZ hZ hKZ (Fin.last m)
  have hrel : ∀ (Y : Set (Fin (n₀ + 1 + (m + 1)) → M)), ∀ x ∈ Y, ∀ i : Fin n₀,
      dropT x (Fin.castAdd m i.castSucc) = x (Fin.castAdd (m + 1) i.castSucc) := by
    intro Y x _ i
    simp [dropT, Fin.append_left]
  have hdeg : ∀ (Y : Set (Fin (n₀ + 1 + (m + 1)) → M)), ∀ x ∈ Y,
      deg (∅ : Finset (Fin m)) (fun l => dropT x (Fin.natAdd (n₀ + 1) l)) =
        deg (∅ : Finset (Fin (m + 1))) (fun l => x (Fin.natAdd (n₀ + 1) l)) := by
    intro _ _ _; rw [deg_empty, deg_empty]
  have eZ : cZ = c := H.cor_4_22 hF hZ (h₁.union h₂) hKZ (kTail_union k₁ k₂) tkFunV_dropT
    (bijOn_dropT_tagSet hd) (hrel _) (hdeg _) hcZ hc
  have ea : ca = c₁ := H.cor_4_22 hF (tkDef_tsl hZ _ hV) h₁ (kTail_tsl hKZ _ _) k₁ tkFunV_dropT
    bijOn_dropT_tsl_zero (hrel _) (hdeg _) ha hc₁
  have eb : cb = c₂ := H.cor_4_22 hF (tkDef_tsl hZ _ (tkDef_compl_pred hV)) h₂
    (kTail_tsl hKZ _ _) k₂ tkFunV_dropT bijOn_dropT_tsl_ne (hrel _) (hdeg _) hb hc₂
  rw [← eZ, e, ea, eb]

/-- **Additivity** of the class of a standard contraction over a definable finite partition. -/
theorem Hyp4X.contrVal_iUnion (H : D.Hyp4X S) (hF : VdDFamily H.vdd) {n₀ m : ℕ} :
    ∀ {r : ℕ} (P : Fin r → Set (Fin (n₀ + 1 + m) → M)), (∀ t, D.TKDef S (P t)) →
      (∀ t, D.KTail (P t)) → Pairwise (fun s t => Disjoint (P s) (P t)) → ∀ {c : DimEuler2} (cs : Fin r → DimEuler2),
      ContrVal S H.vdd (n₀ + 1) m ∅ (⋃ t, P t) c →
      (∀ t, ContrVal S H.vdd (n₀ + 1) m ∅ (P t) (cs t)) → c = ∑ t, cs t
  | 0, P, _, _, _, c, cs, hc, _ => by
    have e : (⋃ t, P t) = ∅ := Set.iUnion_of_empty _
    rw [e] at hc
    have h0 := H.contrVal_of_isRVPullback (n₀ + 1) (∅ : Finset (Fin m))
      (tkDef_empty (D := D) (P := S)) (fun _ _ hc _ => absurd hc (Set.notMem_empty _))
      (fun _ hx => absurd hx (Set.notMem_empty _))
    rw [τG_empty H.toHyp4K] at h0
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact H.contrVal_unique hF tkDef_empty (fun _ _ hc _ => absurd hc (Set.notMem_empty _)) hc h0
  | r + 1, P, hd, hk, hdisj, c, cs, hc, hcs => by
    have hU : (⋃ t, P t) = (⋃ t : Fin r, P t.castSucc) ∪ P (Fin.last r) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ']
    have hQd : D.TKDef S (⋃ t : Fin r, P t.castSucc) := tkDef_iUnion_fin fun t => hd _
    have hQk : D.KTail (⋃ t : Fin r, P t.castSucc) := by
      intro a z hz l
      obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hz
      exact hk _ a z ht l
    have hdis : Disjoint (⋃ t : Fin r, P t.castSucc) (P (Fin.last r)) :=
      Set.disjoint_iUnion_left.2 fun t => hdisj (Fin.castSucc_lt_last t).ne
    obtain ⟨cq, hcq⟩ := H.exists_contrVal (n₀ + 1) (∅ : Finset (Fin m)) hQd hQk
    rw [hU] at hc
    have e1 := H.contrVal_union hF hQd (hd _) hQk (hk _) hdis hc hcq (hcs _)
    have e2 := H.contrVal_iUnion hF (fun t : Fin r => P t.castSucc) (fun t => hd _)
      (fun t => hk _) (fun a b hab => hdisj ((Fin.castSucc_injective r).ne hab))
      (fun t => cs t.castSucc) hcq (fun t => hcs _)
    rw [e1, e2, Fin.sum_univ_castSucc]

/-- **Standard contractions of definably bijective sets have the same class** (from Lemma 4.17:
the pieces of the partition, the chains of relatively unary bijections, and additivity). -/
theorem Hyp4X.contrVal_eq_of_pieces (H : D.Hyp4X S) (hF : VdDFamily H.vdd)
    (hin3 : Lemma423Input D S H.vdd) {n₀ m m' : ℕ}
    {A : Set (Fin (n₀ + 1 + m) → M)} {B : Set (Fin (n₀ + 1 + m') → M)}
    (hB : D.TKDef S B) (hKA : D.KTail A) (hKB : D.KTail B)
    {f : (Fin (n₀ + 1 + m) → M) → (Fin (n₀ + 1 + m') → M)} (hf : D.TKFunV S f)
    (hbij : Set.BijOn f A B) {r : ℕ} (P : Fin r → Set (Fin (n₀ + 1 + m) → M))
    (hP : ∀ t, D.TKDef S (P t)) (hdisj : Pairwise (fun s t => Disjoint (P s) (P t)))
    (hU : (⋃ t, P t) = A)
    (hch : ∀ t, ∃ G, RUChainV D S (n₀ + 1) m m' (P t) (f '' P t) G ∧ Set.EqOn G f (P t))
    {c c' : DimEuler2} (hc : ContrVal S H.vdd (n₀ + 1) m ∅ A c)
    (hc' : ContrVal S H.vdd (n₀ + 1) m' ∅ B c') : c = c' := by
  have hPs : ∀ t, P t ⊆ A := fun t => hU ▸ Set.subset_iUnion P t
  have hKP : ∀ t, D.KTail (P t) := fun t a z hz => hKA a z (hPs t hz)
  have hQ : ∀ t, D.TKDef S (f '' P t) := fun t => tkDef_image (hP t) hf
  have hQs : ∀ t, f '' P t ⊆ B := fun t =>
    (Set.image_mono (hPs t)).trans hbij.mapsTo.image_subset
  have hKQ : ∀ t, D.KTail (f '' P t) := fun t a z hz => hKB a z (hQs t hz)
  have hQU : (⋃ t, f '' P t) = B := by rw [← Set.image_iUnion, hU, hbij.image_eq]
  have hQd : Pairwise (fun s t => Disjoint (f '' P s) (f '' P t)) := by
    intro s t hst
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have := hbij.injOn (hPs _ hy) (hPs _ hx) hxy
    subst this
    exact Set.disjoint_left.1 (hdisj hst) hx hy
  choose cs hcs using fun t => H.exists_contrVal (n₀ + 1) (∅ : Finset (Fin m)) (hP t) (hKP t)
  choose cs' hcs' using fun t => H.exists_contrVal (n₀ + 1) (∅ : Finset (Fin m')) (hQ t) (hKQ t)
  have e : ∀ t, cs t = cs' t := fun t => by
    obtain ⟨G, hG, -⟩ := hch t
    exact H.contrVal_eq_of_chain hF hin3 hG (hP t) (hKP t) (hcs t) (hcs' t)
  rw [← hU] at hc
  rw [← hQU] at hc'
  rw [H.contrVal_iUnion hF P hP hKP hdisj cs hc hcs,
    H.contrVal_iUnion hF _ hQ hKQ hQd cs' hc' hcs']
  exact Finset.sum_congr rfl fun t _ => e t

/-- With Lemma 4.17 (as the input `Lemma417Input`), standard contractions of definably bijective
sets have the same class. -/
theorem Hyp4X.contrVal_eq_of_bij (H : D.Hyp4X S) (hF : VdDFamily H.vdd)
    (hin3 : Lemma423Input D S H.vdd) (hin7 : Lemma417Input D S) {n₀ m m' : ℕ}
    {A : Set (Fin (n₀ + 1 + m) → M)} {B : Set (Fin (n₀ + 1 + m') → M)} (hA : D.TKDef S A)
    (hB : D.TKDef S B) (hKA : D.KTail A) (hKB : D.KTail B)
    {f : (Fin (n₀ + 1 + m) → M) → (Fin (n₀ + 1 + m') → M)} (hf : D.TKFunV S f)
    (hbij : Set.BijOn f A B) {c c' : DimEuler2} (hc : ContrVal S H.vdd (n₀ + 1) m ∅ A c)
    (hc' : ContrVal S H.vdd (n₀ + 1) m' ∅ B c') : c = c' := by
  obtain ⟨r, P, hP, hdisj, hU, hch⟩ := hin7 A B f hA hB hKA hKB hf hbij
  exact H.contrVal_eq_of_pieces hF hin3 hB hKA hKB hf hbij P hP hdisj hU hch hc hc'

/-- **Standard contractions of definably bijective sets have the same class** (the statement
behind Proposition 4.25). It follows from Lemma 4.17 (`Hyp4X.bijInv_of_lemma417`) and from
Yin I, Lemma 5.24 (`Hyp4X.bijInv_of_yin`). -/
def Hyp4X.BijInv (H : D.Hyp4X S) : Prop :=
  ∀ {n₀ m m' : ℕ} {A : Set (Fin (n₀ + 1 + m) → M)} {B : Set (Fin (n₀ + 1 + m') → M)},
    D.TKDef S A → D.TKDef S B → D.KTail A → D.KTail B →
    ∀ {f : (Fin (n₀ + 1 + m) → M) → (Fin (n₀ + 1 + m') → M)}, D.TKFunV S f → Set.BijOn f A B →
    ∀ {c c' : DimEuler2}, ContrVal S H.vdd (n₀ + 1) m ∅ A c →
      ContrVal S H.vdd (n₀ + 1) m' ∅ B c' → c = c'

theorem Hyp4X.bijInv_of_lemma417 (H : D.Hyp4X S) (hF : VdDFamily H.vdd)
    (hin3 : Lemma423Input D S H.vdd) (hin7 : Lemma417Input D S) : H.BijInv :=
  fun hA hB hKA hKB _ hf hbij _ _ hc hc' =>
    H.contrVal_eq_of_bij hF hin3 hin7 hA hB hKA hKB hf hbij hc hc'

/-! ### The standard contraction of `𝕃U`, and Proposition 4.25 -/

section Lift

/-- A set in `VF^m` followed by `ℓ` zero coordinates, read in `VF^N` with `m + ℓ = N`. -/
def padN {m : ℕ} (ℓ : ℕ) {N : ℕ} (h : m + ℓ = N) (X : Set (Fin m → M)) : Set (Fin N → M) :=
  (fun z => z ∘ Fin.cast h) ⁻¹' padTo ℓ X

theorem padN_rfl {m ℓ : ℕ} (X : Set (Fin m → M)) : padN ℓ rfl X = padTo ℓ X := by
  ext z
  simp only [padN, Set.mem_preimage]
  have : z ∘ Fin.cast (rfl : m + ℓ = m + ℓ) = z := by funext q; simp
  rw [this]

theorem tkDef_padN {m ℓ N : ℕ} (h : m + ℓ = N) {X : Set (Fin m → M)} (hX : D.TKDef S X) :
    D.TKDef S (padN ℓ h X) :=
  (tkFunV_comp_map (D := D) (P := S) (Fin.cast h)).preimage (tkDef_padTo hX ℓ)

/-- An object of `VF_*` is isomorphic to its padding. -/
theorem iso_padN (A : D.VFObj S) {ℓ N : ℕ} (h : A.m + ℓ = N) :
    A.Iso ⟨N, padN ℓ h A.carrier, tkDef_padN h A.tkDef⟩ := by
  subst h
  refine ⟨padPt ℓ, tkFunV_padPt ℓ, ?_⟩
  show Set.BijOn (padPt ℓ) A.carrier (padN ℓ rfl A.carrier)
  rw [padN_rfl]
  exact (padPt_injective ℓ).injOn.bijOn_image

theorem τG_empty_flags (H : D.Hyp4K S) {N : ℕ} (Y : Set (Fin N → M)) :
    τG H.vdd (∅ : Finset (Fin N)) Y = toDE2 (gclsR H.vdd Y) := by
  unfold τG
  rw [Finset.sum_eq_single 0]
  · have : gpart (∅ : Finset (Fin N)) Y 0 = Y := by
      ext y; simp [gpart, deg_empty]
    rw [this, pow_zero, one_mul]
  · intro d _ hd
    have : gpart (∅ : Finset (Fin N)) Y d = ∅ := by
      ext y; simp [gpart, deg_empty, Ne.symm hd]
    rw [this, gclsR_empty H, mul_zero]
  · intro h; simp at h

/-- **The standard contraction of `𝕃U`** (padded with zeros, all coordinates read as
`VF`-coordinates) has the class of `U` in `𝒪 ⌞ 𝒪`. -/
theorem Hyp4X.contrVal_padN_liftG (H : D.Hyp4X S) {n : ℕ} (U : D.GObj S n) {ℓ N : ℕ}
    (h : (liftG H.closed U).m + ℓ = N) :
    ContrVal S H.vdd N 0 ∅ (padN ℓ h (liftG H.closed U).carrier) (toDE2 (H.gcls U)) := by
  subst h
  rw [padN_rfl]
  set Lc := (liftG H.closed U).carrier
  have hL : D.TKDef S Lc := (liftG H.closed U).tkDef
  have hX : D.TKDef S (padTo ℓ Lc) := tkDef_padTo hL ℓ
  have hpb : D.IsRVPullback (padTo ℓ Lc) := isRVPullback_padTo (isRVPullback_liftG (hS := H.closed) (U := U)) ℓ
  have h1 := H.contrVal_of_isRVPullback ((liftG H.closed U).m + ℓ) (∅ : Finset (Fin 0)) hX
    (fun _ _ _ l => l.elim0) hpb
  have hv : τG H.vdd ((∅ : Finset (Fin 0)).map (Fin.natAddEmb ((liftG H.closed U).m + ℓ)))
      (padTo ℓ Lc) = toDE2 (H.gcls U) := by
    rw [Finset.map_empty, τG_empty_flags H.toHyp4K, ← H.toHyp4K.gcls_pullbackG_eq hX,
      H.toHyp4K.gcls_padTo hL ℓ hX, H.toHyp4K.gcls_pullbackG_liftG U hL]
  rw [hv] at h1
  exact h1

/-- **Proposition 4.25**: for `U, V ∈ Λ[≤ n]`, `[𝕃U] = [𝕃V]` if and only if
`([U], [V]) ∈ isp`. -/
theorem Hyp4X.prop_4_25 (H : D.Hyp4X S) (hbij : H.BijInv) {n : ℕ} (U V : D.GObj S n) :
    (liftG H.closed U).Iso (liftG H.closed V) ↔ H.toHyp4K.Isp U V := by
  refine ⟨fun hiso => ?_, H.toHyp4K.lift_iso_of_isp⟩
  rw [H.toHyp4K.isp_iff]
  have hS0 := zero_mem_of_closed H.closed
  have hU' : (liftG H.closed U).m + ((liftG H.closed V).m + 1) =
      (liftG H.closed U).m + (liftG H.closed V).m + 1 := by omega
  have hV' : (liftG H.closed V).m + ((liftG H.closed U).m + 1) =
      (liftG H.closed U).m + (liftG H.closed V).m + 1 := by omega
  obtain ⟨f, hf, hfb⟩ :=
    (((iso_padN (liftG H.closed U) hU').symm hS0).trans hiso).trans (iso_padN _ hV')
  exact hbij (n₀ := (liftG H.closed U).m + (liftG H.closed V).m)
    (m := 0) (m' := 0) (tkDef_padN hU' (liftG H.closed U).tkDef)
    (tkDef_padN hV' (liftG H.closed V).tkDef) (fun _ _ _ l => l.elim0) (fun _ _ _ l => l.elim0)
    hf hfb (H.contrVal_padN_liftG U hU') (H.contrVal_padN_liftG V hV')

end Lift

end TKVFModel

end PseudoExp.Section2
