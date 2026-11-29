module

public import PseudoExpSection2.Prop29Cited

/-!
# The finiteness claim in the proof of Proposition 2.9

The proof of Proposition 2.9 ends with a claim, added during the revision and checked by hand
only: if `D ⊆ 𝕜^m` and `g : D → Γ` are definable in `(VF, 𝒪)` (with parameters), then `g(D)` is
finite. This file proves it (`finiteness_claim`), assuming the cited `TheoremA` and `Prop58b`.

The proof follows the paper: by induction on `m`. For `γ ∈ g(D)` the set `P_γ` of first
coordinates `a` such that `γ` is a value of `g(a, ·)` is nonempty and, by Theorem A, definable in
the o-minimal field `K`, hence a finite union of points and open intervals. Choosing the least
point of `P_γ`, or else a point of its leftmost interval determined by the endpoints, uses only
the order of `K`, so it is a map `θ : g(D) → 𝕜` definable in `(VF, 𝒪)`
(`exists_definable_choice`). By Proposition 5.8 its image is finite, and each fiber of `θ`
consists of values of some `g(a, ·)`, finite by induction.

In the case `m = 1` the paper uses the first half of Proposition 5.8; the argument above already
covers it, so only the second half is used.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u

/-! ### Finite unions of cells -/

section Cells

variable {K : Type*} [LinearOrder K] [DenselyOrdered K] [NoMaxOrder K] [Nonempty K]

/-- The lower end of a set: empty, or containing an initial ray, or with an infimum that is a
point of the set or the left end of an interval in the set. -/
def LowerGood (s : Set K) : Prop :=
  s = ∅ ∨ (∃ b, Set.Iio b ⊆ s) ∨ ∃ α, IsGLB s α ∧ (α ∈ s ∨ ∃ ε, α < ε ∧ Set.Ioo α ε ⊆ s)

theorem lowerGood_cell {s : Set K} (hs : IsUnaryCell s) : LowerGood s := by
  rcases hs with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · obtain ⟨x⟩ := ‹Nonempty K›
    exact Or.inr (Or.inl ⟨x, Set.subset_univ _⟩)
  · exact Or.inr (Or.inr ⟨a, isGLB_singleton, Or.inl rfl⟩)
  · exact Or.inr (Or.inl ⟨a, subset_rfl⟩)
  · obtain ⟨ε, hε⟩ := exists_gt a
    exact Or.inr (Or.inr ⟨a, isGLB_Ioi, Or.inr ⟨ε, hε, Set.Ioo_subset_Ioi_self⟩⟩)
  · rcases lt_or_ge a b with hab | hab
    · exact Or.inr (Or.inr ⟨a, isGLB_Ioo hab, Or.inr ⟨b, hab, subset_rfl⟩⟩)
    · exact Or.inl (Set.Ioo_eq_empty hab.not_gt)

omit [DenselyOrdered K] [NoMaxOrder K] [Nonempty K] in
theorem LowerGood.union {s t : Set K} (hs : LowerGood s) (ht : LowerGood t) :
    LowerGood (s ∪ t) := by
  rcases hs with rfl | ⟨b, hb⟩ | ⟨α, hα, hαs⟩
  · rwa [Set.empty_union]
  · exact Or.inr (Or.inl ⟨b, hb.trans Set.subset_union_left⟩)
  rcases ht with rfl | ⟨b, hb⟩ | ⟨β, hβ, hβt⟩
  · rw [Set.union_empty]; exact Or.inr (Or.inr ⟨α, hα, hαs⟩)
  · exact Or.inr (Or.inl ⟨b, hb.trans Set.subset_union_right⟩)
  right; right
  rcases le_total α β with h | h
  · refine ⟨α, ?_, ?_⟩
    · refine ⟨fun x hx => ?_, fun y hy => hα.2 fun x hx => hy (Or.inl hx)⟩
      rcases hx with hx | hx
      · exact hα.1 hx
      · exact h.trans (hβ.1 hx)
    · rcases hαs with h' | ⟨ε, hε, hsub⟩
      · exact Or.inl (Or.inl h')
      · exact Or.inr ⟨ε, hε, hsub.trans Set.subset_union_left⟩
  · refine ⟨β, ?_, ?_⟩
    · refine ⟨fun x hx => ?_, fun y hy => hβ.2 fun x hx => hy (Or.inr hx)⟩
      rcases hx with hx | hx
      · exact h.trans (hα.1 hx)
      · exact hβ.1 hx
    · rcases hβt with h' | ⟨ε, hε, hsub⟩
      · exact Or.inl (Or.inr h')
      · exact Or.inr ⟨ε, hε, hsub.trans Set.subset_union_right⟩

theorem lowerGood_of_cells {s : Set K} (h : ∃ cells : Finset (Set K),
    (∀ c ∈ cells, IsUnaryCell c) ∧ s = ⋃ c ∈ cells, c) : LowerGood s := by
  classical
  obtain ⟨cells, hc, rfl⟩ := h
  induction cells using Finset.induction_on with
  | empty => simp [LowerGood]
  | insert c cells hnot ih =>
    rw [Finset.set_biUnion_insert]
    exact (lowerGood_cell (hc c (Finset.mem_insert_self _ _))).union
      (ih fun d hd => hc d (Finset.mem_insert_of_mem hd))

end Cells

/-! ### Sets with coordinate `0` a value and the others residues -/

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M] {D : TKVFModel hT hexp M}

theorem σv_eq_true_iff {n : ℕ} (i : Fin n) : σv n i = true ↔ (i : ℕ) = 0 := by
  simp [σv]

theorem TKVFModel.SDef.reindexV {k n : ℕ} {S : Set (Fin k → D.kSubstructure)} (h : D.SDef (σv k) S)
    (f : Fin k → Fin n) (hf : ∀ i, (f i : ℕ) = 0 ↔ (i : ℕ) = 0) :
    D.SDef (σv n) {Y | Y ∘ f ∈ S} :=
  h.preimage f (fun i => by simp only [σv, hf i])

theorem TKVFModel.SDef.exLast {n : ℕ} {W : Set (Fin (n + 2) → D.kSubstructure)} (h : D.SDef (σv (n + 2)) W)
    (hW : ∀ Z ∈ W, 0 < Z 0) : D.SDef (σv (n + 1)) {Y | ∃ b, Fin.snoc Y b ∈ W} := by
  have h' := h.proj Fin.castSucc (Fin.castSucc_injective _)
  have e : σv (n + 2) ∘ Fin.castSucc = σv (n + 1) := by
    funext i; simp [σv]
  rw [e] at h'
  refine h'.congr ?_
  ext Y
  constructor
  · rintro ⟨Z, ⟨hZ, -⟩, rfl⟩
    refine ⟨Z (Fin.last _), ?_⟩
    show Fin.snoc (Fin.init Z) (Z (Fin.last _)) ∈ W
    rw [Fin.snoc_init_self]
    exact hZ
  · rintro ⟨b, hb⟩
    refine ⟨Fin.snoc Y b, ⟨hb, fun i hi => ?_⟩, ?_⟩
    · have : i = 0 := Fin.ext ((σv_eq_true_iff i).mp hi)
      subst this
      exact hW _ hb
    · funext i; exact Fin.snoc_castSucc (α := fun _ => D.kSubstructure) _ _ _

/-! ### The choice of a point in a finite union of cells -/

section Choice

variable {K : Type*} [LinearOrder K]

/-- `α` is the infimum of `s`. -/
def IsInfOf (s : Set K) (α : K) : Prop := (∀ b ∈ s, α ≤ b) ∧ ∀ c, α < c → ∃ b ∈ s, b < c

/-- `β` is the right end of the interval of `s` that starts at `α`. -/
def IsRightEnd (s : Set K) (α β : K) : Prop :=
  α < β ∧ (∀ c, α < c → c < β → c ∈ s) ∧ ∀ d, β < d → ∃ c, α < c ∧ c < d ∧ c ∉ s

/-- `β` is the right end of the initial ray of `s`. -/
def IsLeftEnd (s : Set K) (β : K) : Prop :=
  (∀ c, c < β → c ∈ s) ∧ ∀ d, β < d → ∃ c, c < d ∧ c ∉ s

theorem isInfOf_unique {s : Set K} {α α' : K} (h : IsInfOf s α) (h' : IsInfOf s α') : α = α' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨b, hb, hblt⟩ := h.2 α' hlt
    exact absurd (h'.1 b hb) (not_le.mpr hblt)
  · obtain ⟨b, hb, hblt⟩ := h'.2 α hlt
    exact absurd (h.1 b hb) (not_le.mpr hblt)

theorem isRightEnd_unique {s : Set K} {α β β' : K} (h : IsRightEnd s α β)
    (h' : IsRightEnd s α β') : β = β' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨c, hαc, hcd, hcs⟩ := h.2.2 β' hlt
    exact hcs (h'.2.1 c hαc hcd)
  · obtain ⟨c, hαc, hcd, hcs⟩ := h'.2.2 β hlt
    exact hcs (h.2.1 c hαc hcd)

theorem isLeftEnd_unique {s : Set K} {β β' : K} (h : IsLeftEnd s β) (h' : IsLeftEnd s β') :
    β = β' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨c, hcd, hcs⟩ := h.2 β' hlt
    exact hcs (h'.1 c hcd)
  · obtain ⟨c, hcd, hcs⟩ := h'.2 β hlt
    exact hcs (h.1 c hcd)

theorem isInfOf_of_min {s : Set K} {a : K} (ha : a ∈ s) (hmin : ∀ b ∈ s, a ≤ b) :
    IsInfOf s a :=
  ⟨hmin, fun _ hc => ⟨a, ha, hc⟩⟩

theorem isInfOf_iff_isGLB {s : Set K} {α : K} : IsInfOf s α ↔ IsGLB s α := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun b hb => h1 b hb, fun c hc => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨b, hb, hbc⟩ := h2 c hlt
    exact absurd (hc hb) (not_le.mpr hbc)
  · intro h
    refine ⟨fun b hb => h.1 hb, fun c hc => ?_⟩
    by_contra hno
    push Not at hno
    exact absurd (h.2 (fun b hb => hno b hb)) (not_le.mpr hc)

section Field

variable [Field K] [IsStrictOrderedRing K]

/-- The point chosen in `s`: its least point; or else, if `s` has an infimum `α`, the midpoint of
the interval of `s` starting at `α` (or `α + 1` if that interval is unbounded); or else, the
point `β - 1` below the right end `β` of the initial ray of `s` (or `0` if `s = K`). -/
def ChoiceGraph (s : Set K) (a : K) : Prop :=
  (a ∈ s ∧ ∀ b ∈ s, a ≤ b) ∨
  ((¬∃ a', a' ∈ s ∧ ∀ b ∈ s, a' ≤ b) ∧ ∃ α, IsInfOf s α ∧
    ((∃ β, IsRightEnd s α β ∧ a = 2⁻¹ * α + 2⁻¹ * β) ∨
      ((¬∃ β, IsRightEnd s α β) ∧ a = α + 1))) ∨
  ((¬∃ α, IsInfOf s α) ∧
    ((∃ β, IsLeftEnd s β ∧ a = β - 1) ∨ ((¬∃ β, IsLeftEnd s β) ∧ a = 0)))

/-- The choice picks exactly one point, and it lies in `s`, when `s` and the derived sets have
lower ends of the o-minimal kind. -/
theorem choiceGraph_spec {s : Set K} (hne : s.Nonempty) (hs : LowerGood s) (hsc : LowerGood sᶜ)
    (hR : ∀ α, LowerGood (sᶜ ∩ Set.Ioi α)) :
    (∃ a, ChoiceGraph s a ∧ a ∈ s) ∧ ∀ a a', ChoiceGraph s a → ChoiceGraph s a' → a = a' := by
  -- the three lower configurations of `s`
  have hnoGLB_of_ray : (∃ b, Set.Iio b ⊆ s) → ¬∃ α, IsInfOf s α := by
    rintro ⟨b, hb⟩ ⟨α, hα, -⟩
    have : min b α - 1 ∈ s := hb (by simp only [Set.mem_Iio]; linarith [min_le_left b α])
    have h1 := hα _ this
    linarith [min_le_right b α]
  constructor
  · rcases hs with h0 | hray | ⟨α, hα, hαs⟩
    · exact absurd h0 hne.ne_empty
    · -- unbounded below: case 3
      have hnoinf := hnoGLB_of_ray hray
      obtain ⟨b, hb⟩ := hray
      rcases hsc with h0 | ⟨b', hb'⟩ | ⟨β, hβ, -⟩
      · have huniv : ∀ c, c ∈ s := fun c => by
          by_contra hc; exact (Set.eq_empty_iff_forall_notMem.mp h0) c hc
        refine ⟨0, Or.inr (Or.inr ⟨hnoinf, Or.inr ⟨?_, rfl⟩⟩), huniv 0⟩
        rintro ⟨β, -, h2⟩
        obtain ⟨c, -, hc⟩ := h2 (β + 1) (by linarith)
        exact hc (huniv c)
      · have h1 : min b b' - 1 ∈ s := hb (by simp only [Set.mem_Iio]; linarith [min_le_left b b'])
        have h2 : min b b' - 1 ∈ sᶜ := hb' (by simp only [Set.mem_Iio]; linarith [min_le_right b b'])
        exact absurd h1 h2
      · have hle : IsLeftEnd s β := by
          refine ⟨fun c hc => ?_, fun d hd => ?_⟩
          · by_contra hcs
            exact absurd (hβ.1 hcs) (not_le.mpr hc)
          · have := (isInfOf_iff_isGLB.mpr hβ).2 d hd
            obtain ⟨c, hc, hcd⟩ := this
            exact ⟨c, hcd, hc⟩
        refine ⟨β - 1, Or.inr (Or.inr ⟨hnoinf, Or.inl ⟨β, hle, rfl⟩⟩), hle.1 _ (by linarith)⟩
    · have hinf : IsInfOf s α := isInfOf_iff_isGLB.mpr hα
      by_cases hαin : α ∈ s
      · exact ⟨α, Or.inl ⟨hαin, hinf.1⟩, hαin⟩
      · obtain ⟨ε, hαε, hε⟩ := hαs.resolve_left hαin
        have hnomin : ¬∃ a', a' ∈ s ∧ ∀ b ∈ s, a' ≤ b := by
          rintro ⟨a', ha', hmin⟩
          exact hαin (isInfOf_unique (isInfOf_of_min ha' hmin) hinf ▸ ha')
        rcases hR α with h0 | ⟨b, hb⟩ | ⟨β, hβ, -⟩
        · have hall : ∀ c, α < c → c ∈ s := fun c hc => by
            by_contra hcs
            exact (Set.eq_empty_iff_forall_notMem.mp h0) c ⟨hcs, hc⟩
          refine ⟨α + 1, Or.inr (Or.inl ⟨hnomin, α, hinf, Or.inr ⟨?_, rfl⟩⟩),
            hall _ (by linarith)⟩
          rintro ⟨β, hαβ, -, h3⟩
          obtain ⟨c, hαc, -, hc⟩ := h3 (β + 1) (by linarith)
          exact hc (hall c hαc)
        · have hc : min b α - 1 ∈ sᶜ ∩ Set.Ioi α :=
            hb (by simp only [Set.mem_Iio]; linarith [min_le_left b α])
          have := hc.2
          simp only [Set.mem_Ioi] at this
          linarith [min_le_right b α]
        · have hεβ : ε ≤ β := by
            refine hβ.2 fun r hr => ?_
            by_contra hlt
            rw [not_le] at hlt
            exact hr.1 (hε ⟨hr.2, hlt⟩)
          have hre : IsRightEnd s α β := by
            refine ⟨hαε.trans_le hεβ, fun c hαc hcβ => ?_, fun d hd => ?_⟩
            · by_contra hcs
              exact absurd (hβ.1 ⟨hcs, hαc⟩) (not_le.mpr hcβ)
            · obtain ⟨r, hr, hrd⟩ := (isInfOf_iff_isGLB.mpr hβ).2 d hd
              exact ⟨r, hr.2, hrd, hr.1⟩
          have hαβ := hre.1
          refine ⟨2⁻¹ * α + 2⁻¹ * β, Or.inr (Or.inl ⟨hnomin, α, hinf, Or.inl ⟨β, hre, rfl⟩⟩),
            hre.2.1 _ (by linarith) (by linarith)⟩
  · intro a a' ha ha'
    rcases ha with ⟨has, hamin⟩ | ⟨hnm, α, hα, hc⟩ | ⟨hni, hc⟩
    · rcases ha' with ⟨has', hamin'⟩ | ⟨hnm', -⟩ | ⟨hni', -⟩
      · exact le_antisymm (hamin a' has') (hamin' a has)
      · exact absurd ⟨a, has, hamin⟩ hnm'
      · exact absurd ⟨a, isInfOf_of_min has hamin⟩ hni'
    · rcases ha' with ⟨has', hamin'⟩ | ⟨-, α', hα', hc'⟩ | ⟨hni', -⟩
      · exact absurd ⟨a', has', hamin'⟩ hnm
      · have e := isInfOf_unique hα hα'
        subst e
        rcases hc with ⟨β, hβ, rfl⟩ | ⟨hnb, rfl⟩ <;>
          rcases hc' with ⟨β', hβ', rfl⟩ | ⟨hnb', rfl⟩
        · rw [isRightEnd_unique hβ hβ']
        · exact absurd ⟨β, hβ⟩ hnb'
        · exact absurd ⟨β', hβ'⟩ hnb
        · rfl
      · exact absurd ⟨α, hα⟩ hni'
    · rcases ha' with ⟨has', hamin'⟩ | ⟨-, α', hα', -⟩ | ⟨-, hc'⟩
      · exact absurd ⟨a', isInfOf_of_min has' hamin'⟩ hni
      · exact absurd ⟨α', hα'⟩ hni
      · rcases hc with ⟨β, hβ, rfl⟩ | ⟨hnb, rfl⟩ <;>
          rcases hc' with ⟨β', hβ', rfl⟩ | ⟨hnb', rfl⟩
        · rw [isLeftEnd_unique hβ hβ']
        · exact absurd ⟨β, hβ⟩ hnb'
        · exact absurd ⟨β', hβ'⟩ hnb
        · rfl

end Field

end Choice

/-! ### The choice is definable -/

section Definable

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M] {D : TKVFModel hT hexp M}

theorem definable₁_Ioi_K (c : D.kSubstructure) :
    (Set.univ : Set D.kSubstructure).Definable₁ L (Set.Ioi c) := by
  have hF := D.interprets_terms_K
  show (Set.univ : Set D.kSubstructure).Definable L {x : Fin 1 → D.kSubstructure | x 0 ∈ Set.Ioi c}
  rw [Set.definable_iff_exists_formula_sum]
  refine ⟨∼(Relations.formula₂ hT.terms.le (Term.var (Sum.inr 0))
    (Term.var (Sum.inl ⟨c, Set.mem_univ c⟩))), ?_⟩
  ext x
  simp only [Set.mem_Ioi, Set.mem_ofPred_eq, Formula.realize_not, Formula.realize_rel₂,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl]
  rw [hF.le]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, not_le]

theorem sdef_res_le' {n : ℕ} (i j : Fin n) (hi : (i : ℕ) ≠ 0) (hj : (j : ℕ) ≠ 0) :
    D.SDef (σv n) {Y | Y i ≤ Y j} :=
  TKVFModel.sdef_res_le i j (by simp [σv, hi]) (by simp [σv, hj])

theorem sdef_res_lt' {n : ℕ} (i j : Fin n) (hi : (i : ℕ) ≠ 0) (hj : (j : ℕ) ≠ 0) :
    D.SDef (σv n) {Y | Y i < Y j} :=
  TKVFModel.sdef_res_lt i j (by simp [σv, hi]) (by simp [σv, hj])

/-- The fiber of a set of (value, residue) pairs over a value is a set of residues definable in
`(VF, 𝒪)`. -/
theorem kdef_fiber {Q : Set (Fin 2 → D.kSubstructure)} (hQ : D.SDef (σv 2) Q)
    (γ : D.kSubstructure) (hγ : 0 < γ) : D.KDef {Y : Fin 1 → D.kSubstructure | ![γ, Y 0] ∈ Q} := by
  have h := (hQ.inter (TKVFModel.sdef_val_const (σ := σv 2) 0 (by simp [σv]) γ hγ)).proj
    (fun _ : Fin 1 => (1 : Fin 2)) (fun a b _ => Subsingleton.elim a b)
  have e : (σv 2 ∘ fun _ : Fin 1 => (1 : Fin 2)) = fun _ => false := by
    funext i; simp [σv]
  rw [e] at h
  refine h.congr ?_
  ext Y
  constructor
  · rintro ⟨Z, ⟨⟨hZ, hZ0⟩, -⟩, rfl⟩
    show ![γ, Z 1] ∈ Q
    have e' : ![γ, Z 1] = Z := by
      funext k
      fin_cases k
      · exact hZ0.symm
      · rfl
    rw [e']
    exact hZ
  · intro hY
    refine ⟨![γ, Y 0], ⟨⟨hY, rfl⟩, fun k hk => ?_⟩, ?_⟩
    · have : k = 0 := Fin.ext ((σv_eq_true_iff k).mp hk)
      subst this; exact hγ
    · funext k; fin_cases k; rfl

/-- Definable choice for families of residue sets indexed by values: the choice `θ` in the proof
of the finiteness claim. Assumes the cited `TheoremA`. -/
theorem exists_definable_choice (hA : TheoremA hT hexp) (Q : Set (Fin 2 → D.kSubstructure))
    (B : Set D.kSubstructure) (hB : ∀ γ ∈ B, 0 < γ) (hBdef : D.SDef (σv 1) {Y | Y 0 ∈ B})
    (hQ : D.SDef (σv 2) Q) (hne : ∀ γ ∈ B, ∃ b, ![γ, b] ∈ Q) :
    ∃ θ : D.kSubstructure → D.kSubstructure, (∀ γ ∈ B, ![γ, θ γ] ∈ Q) ∧
      D.SDef (σv 2) {Y | Y 0 ∈ B ∧ Y 1 = θ (Y 0)} := by
  classical
  -- basic definable sets
  have hMemAt : ∀ {n : ℕ} (i : Fin (n + 1)), (i : ℕ) ≠ 0 →
      D.SDef (σv (n + 1)) {Y | ![Y 0, Y i] ∈ Q} := by
    intro n i hi
    refine (hQ.reindexV ![0, i] (fun j => ?_)).congr ?_
    · fin_cases j <;> simp [hi]
    · ext Y
      show Y ∘ ![0, i] ∈ Q ↔ ![Y 0, Y i] ∈ Q
      rw [show Y ∘ ![0, i] = ![Y 0, Y i] by funext j; fin_cases j <;> rfl]
  have hBc : ∀ n : ℕ, D.SDef (σv (n + 1)) {Y | Y 0 ∈ B} := fun n =>
    (hBdef.reindexV (fun _ => 0) (fun j => by fin_cases j; simp)).congr (by ext Y; exact Iff.rfl)
  have hAll : ∀ {n : ℕ} {W : Set (Fin (n + 2) → D.kSubstructure)}, D.SDef (σv (n + 2)) W →
      D.SDef (σv (n + 1)) {Y | Y 0 ∈ B ∧ ∀ b, Fin.snoc Y b ∈ W} := by
    intro n W hW
    have h1 := ((hBc (n + 1)).inter hW.compl).exLast (fun Z hZ => hB _ hZ.1)
    refine ((hBc n).inter h1.compl).congr ?_
    ext Y
    constructor
    · rintro ⟨hY, h⟩
      refine ⟨hY, fun b => ?_⟩
      by_contra hb
      exact h ⟨b, hY, hb⟩
    · rintro ⟨hY, h⟩
      exact ⟨hY, fun ⟨b, _, hb⟩ => hb (h b)⟩
  -- the least point
  have hW1 : D.SDef (σv 3) {Z | ![Z 0, Z 2] ∈ Q → Z 1 ≤ Z 2} :=
    ((hMemAt (n := 2) 2 (by decide)).compl.union
      (sdef_res_le' (n := 3) 1 2 (by decide) (by decide))).congr (by
        ext Z; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]; tauto)
  have hS1 : D.SDef (σv 2)
      {Y | Y 0 ∈ B ∧ (![Y 0, Y 1] ∈ Q ∧ ∀ b, ![Y 0, b] ∈ Q → Y 1 ≤ b)} :=
    (((hBc 1).inter (hMemAt (n := 1) 1 (by decide))).inter (hAll hW1)).congr (by
      ext Y
      exact ⟨fun ⟨⟨h0, h1⟩, _, h2⟩ => ⟨h0, h1, fun b => h2 b⟩,
        fun ⟨h0, h1, h2⟩ => ⟨⟨h0, h1⟩, h0, fun b => h2 b⟩⟩)
  have hHasMin := hS1.exLast (fun Z hZ => hB _ hZ.1)
  have hNoMin : D.SDef (σv 2)
      {Y | Y 0 ∈ B ∧ ¬∃ a', a' ∈ {b | ![Y 0, b] ∈ Q} ∧ ∀ b ∈ {b | ![Y 0, b] ∈ Q}, a' ≤ b} :=
    ((hBc 1).inter (hHasMin.reindexV (n := 2) (fun _ => 0)
      (fun j => by fin_cases j; simp)).compl).congr (by
        ext Y
        exact ⟨fun ⟨h0, h1⟩ => ⟨h0, fun ⟨a, ha, hm⟩ => h1 ⟨a, h0, ha, hm⟩⟩,
          fun ⟨h0, h1⟩ => ⟨h0, fun ⟨a, _, ha, hm⟩ => h1 ⟨a, ha, hm⟩⟩⟩)
  -- the infimum
  have hW2a : D.SDef (σv 4) {W | W 0 ∈ B ∧ ![W 0, W 3] ∈ Q ∧ W 3 < W 2} :=
    (((hBc 3).inter (hMemAt (n := 3) 3 (by decide))).inter
      (sdef_res_lt' (n := 4) 3 2 (by decide) (by decide))).congr (by
        ext W; exact ⟨fun ⟨⟨h0, h1⟩, h2⟩ => ⟨h0, h1, h2⟩, fun ⟨h0, h1, h2⟩ => ⟨⟨h0, h1⟩, h2⟩⟩)
  have hW2 : D.SDef (σv 3) {Z | Z 1 < Z 2 → ∃ b, Z 0 ∈ B ∧ ![Z 0, b] ∈ Q ∧ b < Z 2} :=
    ((sdef_res_lt' (n := 3) 1 2 (by decide) (by decide)).compl.union
      (hW2a.exLast (fun W hW => hB _ hW.1))).congr (by
        ext Z; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
        exact ⟨fun h hlt => h.resolve_left (not_not.mpr hlt), fun h =>
          (em (Z 1 < Z 2)).elim (fun hlt => Or.inr (h hlt)) Or.inl⟩)
  have hS2 : D.SDef (σv 2) {Y | Y 0 ∈ B ∧ IsInfOf {b | ![Y 0, b] ∈ Q} (Y 1)} :=
    ((hAll hW1).inter (hAll hW2)).congr (by
      ext Y
      exact ⟨fun ⟨⟨h0, h1⟩, _, h2⟩ => ⟨h0, fun b hb => h1 b hb,
          fun c hc => (h2 c hc).imp fun b hb => ⟨hb.2.1, hb.2.2⟩⟩,
        fun ⟨h0, h1, h2⟩ => ⟨⟨h0, fun b hb => h1 b hb⟩, h0,
          fun c hc => (h2 c hc).imp fun b hb => ⟨h0, hb.1, hb.2⟩⟩⟩)
  -- the right end of the interval at the infimum
  have hW3a : D.SDef (σv 4) {Z | Z 1 < Z 3 → Z 3 < Z 2 → ![Z 0, Z 3] ∈ Q} :=
    (((sdef_res_lt' (n := 4) 1 3 (by decide) (by decide)).compl.union
      (sdef_res_lt' (n := 4) 3 2 (by decide) (by decide)).compl).union
        (hMemAt (n := 3) 3 (by decide))).congr (by
          ext Z; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]; tauto)
  have hW3b' : D.SDef (σv 5) {W | W 0 ∈ B ∧ W 1 < W 4 ∧ W 4 < W 3 ∧ ![W 0, W 4] ∉ Q} :=
    ((((hBc 4).inter (sdef_res_lt' (n := 5) 1 4 (by decide) (by decide))).inter
      (sdef_res_lt' (n := 5) 4 3 (by decide) (by decide))).inter
        (hMemAt (n := 4) 4 (by decide)).compl).congr (by
          ext W; exact ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ => ⟨h0, h1, h2, h3⟩,
            fun ⟨h0, h1, h2, h3⟩ => ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩⟩)
  have hW3b : D.SDef (σv 4)
      {Z | Z 2 < Z 3 → ∃ c, Z 0 ∈ B ∧ Z 1 < c ∧ c < Z 3 ∧ ![Z 0, c] ∉ Q} :=
    ((sdef_res_lt' (n := 4) 2 3 (by decide) (by decide)).compl.union
      (hW3b'.exLast (fun W hW => hB _ hW.1))).congr (by
        ext Z; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
        exact ⟨fun h hlt => h.resolve_left (not_not.mpr hlt), fun h =>
          (em (Z 2 < Z 3)).elim (fun hlt => Or.inr (h hlt)) Or.inl⟩)
  have hS3 : D.SDef (σv 3) {Y | Y 0 ∈ B ∧ IsRightEnd {b | ![Y 0, b] ∈ Q} (Y 1) (Y 2)} :=
    ((((hBc 2).inter (sdef_res_lt' (n := 3) 1 2 (by decide) (by decide))).inter
      (hAll hW3a)).inter (hAll hW3b)).congr (by
        ext Y
        exact ⟨fun ⟨⟨⟨h0, h1⟩, _, h2⟩, _, h3⟩ => ⟨h0, h1, fun c hc hc' => h2 c hc hc',
            fun d hd => (h3 d hd).imp fun c hc => hc.2⟩,
          fun ⟨h0, h1, h2, h3⟩ => ⟨⟨⟨h0, h1⟩, h0, fun c hc hc' => h2 c hc hc'⟩, h0,
            fun d hd => (h3 d hd).imp fun c hc => ⟨h0, hc⟩⟩⟩)
  -- the right end of the initial ray
  have hW4a : D.SDef (σv 3) {Z | Z 2 < Z 1 → ![Z 0, Z 2] ∈ Q} :=
    ((sdef_res_lt' (n := 3) 2 1 (by decide) (by decide)).compl.union
      (hMemAt (n := 2) 2 (by decide))).congr (by
        ext Z; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]; tauto)
  have hW4b' : D.SDef (σv 4) {W | W 0 ∈ B ∧ W 3 < W 2 ∧ ![W 0, W 3] ∉ Q} :=
    (((hBc 3).inter (sdef_res_lt' (n := 4) 3 2 (by decide) (by decide))).inter
      (hMemAt (n := 3) 3 (by decide)).compl).congr (by
        ext W; exact ⟨fun ⟨⟨h0, h1⟩, h2⟩ => ⟨h0, h1, h2⟩, fun ⟨h0, h1, h2⟩ => ⟨⟨h0, h1⟩, h2⟩⟩)
  have hW4b : D.SDef (σv 3) {Z | Z 1 < Z 2 → ∃ c, Z 0 ∈ B ∧ c < Z 2 ∧ ![Z 0, c] ∉ Q} :=
    ((sdef_res_lt' (n := 3) 1 2 (by decide) (by decide)).compl.union
      (hW4b'.exLast (fun W hW => hB _ hW.1))).congr (by
        ext Z; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
        exact ⟨fun h hlt => h.resolve_left (not_not.mpr hlt), fun h =>
          (em (Z 1 < Z 2)).elim (fun hlt => Or.inr (h hlt)) Or.inl⟩)
  have hS4 : D.SDef (σv 2) {Y | Y 0 ∈ B ∧ IsLeftEnd {b | ![Y 0, b] ∈ Q} (Y 1)} :=
    ((hAll hW4a).inter (hAll hW4b)).congr (by
      ext Y
      exact ⟨fun ⟨⟨h0, h1⟩, _, h2⟩ => ⟨h0, fun c hc => h1 c hc,
          fun d hd => (h2 d hd).imp fun c hc => hc.2⟩,
        fun ⟨h0, h1, h2⟩ => ⟨⟨h0, fun c hc => h1 c hc⟩, h0,
          fun d hd => (h2 d hd).imp fun c hc => ⟨h0, hc⟩⟩⟩)
  -- the second case of the choice
  have hREat : D.SDef (σv 4)
      {W | W 0 ∈ B ∧ IsRightEnd {b | ![W 0, b] ∈ Q} (W 2) (W 3)} :=
    (hS3.reindexV ![0, 2, 3] (fun j => by fin_cases j <;> simp)).congr (by
      ext W; exact Iff.rfl)
  have hMid : D.SDef (σv 4) {W | W 1 = 2⁻¹ * W 2 + 2⁻¹ * W 3} :=
    (TKVFModel.sdef_res_affine (σ := σv 4) 2 3 1 (by simp [σv]) (by simp [σv]) (by simp [σv])
      2⁻¹ 2⁻¹ 0).congr (by ext W; simp only [Set.mem_ofPred_eq, add_zero])
  have hV : D.SDef (σv 3) {Z | ∃ β, (Z 0 ∈ B ∧ IsRightEnd {b | ![Z 0, b] ∈ Q} (Z 2) β) ∧
      Z 1 = 2⁻¹ * Z 2 + 2⁻¹ * β} :=
    (hREat.inter hMid).exLast (fun W hW => hB _ hW.1.1)
  have hREex := hS3.exLast (fun Z hZ => hB _ hZ.1)
  have hNoRE : D.SDef (σv 3)
      {Z | ¬∃ β, Z 0 ∈ B ∧ IsRightEnd {b | ![Z 0, b] ∈ Q} (Z 2) β} :=
    (hREex.reindexV (n := 3) ![0, 2] (fun j => by fin_cases j <;> simp)).compl.congr (by
      ext Z; exact Iff.rfl)
  have hPlus1 : D.SDef (σv 3) {Z | Z 1 = Z 2 + 1} :=
    (TKVFModel.sdef_res_affine (σ := σv 3) 2 2 1 (by simp [σv]) (by simp [σv]) (by simp [σv])
      1 0 1).congr (by ext Z; simp only [Set.mem_ofPred_eq, one_mul, zero_mul, add_zero])
  have hInfAt : D.SDef (σv 3) {Z | Z 0 ∈ B ∧ IsInfOf {b | ![Z 0, b] ∈ Q} (Z 2)} :=
    (hS2.reindexV ![0, 2] (fun j => by fin_cases j <;> simp)).congr (by ext Z; exact Iff.rfl)
  have hG2 := (hInfAt.inter (hV.union (hNoRE.inter hPlus1))).exLast
    (fun Z hZ => hB _ hZ.1.1)
  -- the third case of the choice
  have hInfEx := hS2.exLast (fun Z hZ => hB _ hZ.1)
  have hNoInf : D.SDef (σv 2)
      {Y | Y 0 ∈ B ∧ ¬∃ α, Y 0 ∈ B ∧ IsInfOf {b | ![Y 0, b] ∈ Q} α} :=
    ((hBc 1).inter (hInfEx.reindexV (n := 2) (fun _ => 0)
      (fun j => by fin_cases j; simp)).compl).congr (by ext Y; exact Iff.rfl)
  have hLEat : D.SDef (σv 3) {Z | Z 0 ∈ B ∧ IsLeftEnd {b | ![Z 0, b] ∈ Q} (Z 2)} :=
    (hS4.reindexV ![0, 2] (fun j => by fin_cases j <;> simp)).congr (by ext Z; exact Iff.rfl)
  have hMinus1 : D.SDef (σv 3) {Z | Z 1 = Z 2 - 1} :=
    (TKVFModel.sdef_res_affine (σ := σv 3) 2 2 1 (by simp [σv]) (by simp [σv]) (by simp [σv])
      1 0 (-1)).congr (by
        ext Z; simp only [Set.mem_ofPred_eq, one_mul, zero_mul, add_zero, sub_eq_add_neg])
  have hV3 := (hLEat.inter hMinus1).exLast (fun Z hZ => hB _ hZ.1.1)
  have hLEex := hS4.exLast (fun Z hZ => hB _ hZ.1)
  have hNoLE : D.SDef (σv 2)
      {Y | ¬∃ β, Y 0 ∈ B ∧ IsLeftEnd {b | ![Y 0, b] ∈ Q} β} :=
    (hLEex.reindexV (n := 2) (fun _ => 0) (fun j => by fin_cases j; simp)).compl.congr (by
      ext Y; exact Iff.rfl)
  have hZero : D.SDef (σv 2) {Y | Y 1 = 0} :=
    TKVFModel.sdef_res_const (σ := σv 2) 1 (by simp [σv]) 0
  -- the graph of the choice
  have hGraph : D.SDef (σv 2) {Y | Y 0 ∈ B ∧ ChoiceGraph {b | ![Y 0, b] ∈ Q} (Y 1)} := by
    refine ((hS1.union (hNoMin.inter hG2)).union
      (hNoInf.inter (hV3.union (hNoLE.inter hZero)))).congr ?_
    ext Y
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ((⟨h0, h1⟩ | ⟨⟨h0, hnm⟩, α, ⟨-, hα⟩, hc⟩) | ⟨⟨h0, hni⟩, hc⟩)
      · exact ⟨h0, Or.inl h1⟩
      · refine ⟨h0, Or.inr (Or.inl ⟨hnm, α, hα, ?_⟩)⟩
        rcases hc with ⟨β, ⟨-, hβ⟩, hY⟩ | ⟨hnb, hY⟩
        · exact Or.inl ⟨β, hβ, hY⟩
        · exact Or.inr ⟨fun ⟨β, hβ⟩ => hnb ⟨β, h0, hβ⟩, hY⟩
      · refine ⟨h0, Or.inr (Or.inr ⟨fun ⟨α, hα⟩ => hni ⟨α, h0, hα⟩, ?_⟩)⟩
        rcases hc with ⟨β, ⟨-, hβ⟩, hY⟩ | ⟨hnb, hY⟩
        · exact Or.inl ⟨β, hβ, hY⟩
        · exact Or.inr ⟨fun ⟨β, hβ⟩ => hnb ⟨β, h0, hβ⟩, hY⟩
    · rintro ⟨h0, h1 | ⟨hnm, α, hα, hc⟩ | ⟨hni, hc⟩⟩
      · exact Or.inl (Or.inl ⟨h0, h1⟩)
      · refine Or.inl (Or.inr ⟨⟨h0, hnm⟩, α, ⟨h0, hα⟩, ?_⟩)
        rcases hc with ⟨β, hβ, hY⟩ | ⟨hnb, hY⟩
        · exact Or.inl ⟨β, ⟨h0, hβ⟩, hY⟩
        · exact Or.inr ⟨fun ⟨β, _, hβ⟩ => hnb ⟨β, hβ⟩, hY⟩
      · refine Or.inr ⟨⟨h0, fun ⟨α, _, hα⟩ => hni ⟨α, hα⟩⟩, ?_⟩
        rcases hc with ⟨β, hβ, hY⟩ | ⟨hnb, hY⟩
        · exact Or.inl ⟨β, ⟨h0, hβ⟩, hY⟩
        · exact Or.inr ⟨fun ⟨β, _, hβ⟩ => hnb ⟨β, hβ⟩, hY⟩
  -- each fiber is a finite union of cells, by Theorem A and o-minimality of `K`
  have hspec : ∀ γ ∈ B, (∃ a, ChoiceGraph {b | ![γ, b] ∈ Q} a ∧ ![γ, a] ∈ Q) ∧
      ∀ a a', ChoiceGraph {b | ![γ, b] ∈ Q} a → ChoiceGraph {b | ![γ, b] ∈ Q} a' → a = a' := by
    intro γ hγ
    have hdef : (Set.univ : Set D.kSubstructure).Definable₁ L {b | ![γ, b] ∈ Q} :=
      hA M D _ (kdef_fiber hQ γ (hB γ hγ))
    have hom := D.isOMinimal_K
    obtain ⟨b₀, hb₀⟩ := hne γ hγ
    refine choiceGraph_spec ⟨b₀, hb₀⟩ (lowerGood_of_cells (hom _ hdef))
      (lowerGood_of_cells (hom _ (Set.Definable.compl hdef))) (fun α => ?_)
    exact lowerGood_of_cells (hom _ ((Set.Definable.compl hdef).inter (definable₁_Ioi_K α)))
  let θ : D.kSubstructure → D.kSubstructure := fun γ =>
    if h : ∃ a, ChoiceGraph {b | ![γ, b] ∈ Q} a then Classical.choose h else 0
  have hθ : ∀ γ ∈ B, ChoiceGraph {b | ![γ, b] ∈ Q} (θ γ) := by
    intro γ hγ
    obtain ⟨⟨a, ha, -⟩, -⟩ := hspec γ hγ
    have h : ∃ a, ChoiceGraph {b | ![γ, b] ∈ Q} a := ⟨a, ha⟩
    simp only [θ, dite_eq_left h]
    exact Classical.choose_spec h
  refine ⟨θ, fun γ hγ => ?_, hGraph.congr ?_⟩
  · obtain ⟨⟨a, ha, haQ⟩, huniq⟩ := hspec γ hγ
    rw [huniq _ _ (hθ γ hγ) ha]
    exact haQ
  · ext Y
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h0, hc⟩
      exact ⟨h0, (hspec _ h0).2 _ _ hc (hθ _ h0)⟩
    · rintro ⟨h0, h1⟩
      exact ⟨h0, h1 ▸ hθ _ h0⟩

/-! ### The claim -/

/-- The labels of a graph: `m` residue coordinates and one value coordinate. -/
@[expose] def σg (m : ℕ) : Fin m ⊕ Fin 1 → Bool := Sum.elim (fun _ => false) (fun _ => true)

/-- The finiteness claim at the end of the proof of Proposition 2.9: a map `g` from a set `A` of
residue tuples to values, with graph definable in `(VF, 𝒪)`, has finite image. Assumes the cited
`TheoremA` and `Prop58b`. -/
theorem finiteness_claim (hA : TheoremA hT hexp) (h58 : Prop58b hT hexp) :
    ∀ {m : ℕ} (A : Set (Fin m → D.kSubstructure))
      (g : (Fin m → D.kSubstructure) → D.kSubstructure), (∀ X ∈ A, 0 < g X) →
      D.SDef (σg m) {Z | Z ∘ Sum.inl ∈ A ∧ Z (Sum.inr 0) = g (Z ∘ Sum.inl)} →
      (g '' A).Finite := by
  intro m
  induction m with
  | zero =>
    intro A g _ _
    refine (Set.finite_singleton (g default)).subset ?_
    rintro _ ⟨X, -, rfl⟩
    rw [Subsingleton.elim X default]
    rfl
  | succ m ih =>
    intro A g hpos hG
    classical
    have hGpos : ∀ Z ∈ {Z : Fin (m + 1) ⊕ Fin 1 → D.kSubstructure |
        Z ∘ Sum.inl ∈ A ∧ Z (Sum.inr 0) = g (Z ∘ Sum.inl)}, Z ∈ D.PosS (σg (m + 1)) := by
      rintro Z ⟨hZ, hZg⟩ (i | j) hi
      · exact absurd hi (by simp [σg])
      · rw [Fin.fin_one_eq_zero j, hZg]; exact hpos _ hZ
    -- (i) the fibers over a first coordinate
    have hfib : ∀ a : D.kSubstructure,
        ((fun X' => g (Fin.cons a X' : Fin (m + 1) → D.kSubstructure)) '' {X' | (Fin.cons a X' : Fin (m + 1) → D.kSubstructure) ∈ A}).Finite := by
      intro a
      refine ih {X' | (Fin.cons a X' : Fin (m + 1) → D.kSubstructure) ∈ A} (fun X' => g (Fin.cons a X' : Fin (m + 1) → D.kSubstructure))
        (fun X' (hX' : (Fin.cons a X' : Fin (m + 1) → D.kSubstructure) ∈ A) => hpos _ hX') ?_
      have h := (hG.inter (TKVFModel.sdef_res_const (σ := σg (m + 1)) (Sum.inl 0) rfl a)).proj
        (Sum.map Fin.succ id) (Sum.map_injective.mpr ⟨Fin.succ_injective _, Function.injective_id⟩)
      have e : σg (m + 1) ∘ Sum.map Fin.succ id = σg m := by
        funext i; rcases i with i | j <;> rfl
      rw [e] at h
      refine h.congr ?_
      ext Z'
      constructor
      · rintro ⟨Z, ⟨⟨⟨hZ, hZg⟩, hZ0⟩, -⟩, rfl⟩
        have hcons : Fin.cons a ((Z ∘ Sum.map Fin.succ id) ∘ Sum.inl) = Z ∘ Sum.inl := by
          funext i
          refine Fin.cases ?_ (fun k => ?_) i
          · exact hZ0.symm
          · rfl
        refine ⟨?_, ?_⟩
        · show Fin.cons a ((Z ∘ Sum.map Fin.succ id) ∘ Sum.inl) ∈ A
          rw [hcons]; exact hZ
        · show Z (Sum.inr 0) = g (Fin.cons a ((Z ∘ Sum.map Fin.succ id) ∘ Sum.inl))
          rw [hcons]; exact hZg
      · rintro ⟨hZ', hZ'g⟩
        let Z : Fin (m + 1) ⊕ Fin 1 → D.kSubstructure :=
          Sum.elim (Fin.cons a (Z' ∘ Sum.inl)) (Z' ∘ Sum.inr)
        have hZin : Z ∈ {Z : Fin (m + 1) ⊕ Fin 1 → D.kSubstructure |
            Z ∘ Sum.inl ∈ A ∧ Z (Sum.inr 0) = g (Z ∘ Sum.inl)} := ⟨hZ', hZ'g⟩
        refine ⟨Z, ⟨⟨hZin, rfl⟩, hGpos Z hZin⟩, ?_⟩
        funext i
        rcases i with i | j <;> rfl
    -- (ii) the image, as a set of values
    have hBdef : D.SDef (σv 1) {Y | Y 0 ∈ g '' A} := by
      have h := hG.proj (fun _ : Fin 1 => (Sum.inr 0 : Fin (m + 1) ⊕ Fin 1))
        (fun a b _ => Subsingleton.elim a b)
      have e : (σg (m + 1) ∘ fun _ : Fin 1 => (Sum.inr 0 : Fin (m + 1) ⊕ Fin 1)) = σv 1 := by
        funext i; fin_cases i; rfl
      rw [e] at h
      refine h.congr ?_
      ext Y
      constructor
      · rintro ⟨Z, ⟨⟨hZ, hZg⟩, -⟩, rfl⟩
        exact ⟨_, hZ, hZg.symm⟩
      · rintro ⟨X, hX, hXg⟩
        let Z : Fin (m + 1) ⊕ Fin 1 → D.kSubstructure := Sum.elim X (fun _ => g X)
        have hZin : Z ∈ {Z : Fin (m + 1) ⊕ Fin 1 → D.kSubstructure |
            Z ∘ Sum.inl ∈ A ∧ Z (Sum.inr 0) = g (Z ∘ Sum.inl)} := ⟨hX, rfl⟩
        refine ⟨Z, ⟨hZin, hGpos Z hZin⟩, ?_⟩
        funext i; fin_cases i; exact hXg
    -- (iii) the (value, first coordinate) pairs
    let Q : Set (Fin 2 → D.kSubstructure) := {Y | ∃ X ∈ A, X 0 = Y 1 ∧ g X = Y 0}
    have hQ : D.SDef (σv 2) Q := by
      let f : Fin 2 → Fin (m + 1) ⊕ Fin 1 := ![Sum.inr 0, Sum.inl 0]
      have hf : Function.Injective f := by
        intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | cases hij
      have h := hG.proj f hf
      have e : σg (m + 1) ∘ f = σv 2 := by
        funext i; fin_cases i <;> rfl
      rw [e] at h
      refine h.congr ?_
      ext Y
      constructor
      · rintro ⟨Z, ⟨⟨hZ, hZg⟩, -⟩, rfl⟩
        exact ⟨_, hZ, rfl, hZg.symm⟩
      · rintro ⟨X, hX, hX0, hXg⟩
        let Z : Fin (m + 1) ⊕ Fin 1 → D.kSubstructure := Sum.elim X (fun _ => g X)
        have hZin : Z ∈ {Z : Fin (m + 1) ⊕ Fin 1 → D.kSubstructure |
            Z ∘ Sum.inl ∈ A ∧ Z (Sum.inr 0) = g (Z ∘ Sum.inl)} := ⟨hX, rfl⟩
        refine ⟨Z, ⟨hZin, hGpos Z hZin⟩, ?_⟩
        funext i; fin_cases i
        · exact hXg
        · exact hX0
    -- (iv) the definable choice, with finite image by Proposition 5.8
    obtain ⟨θ, hθQ, hθdef⟩ := exists_definable_choice hA Q (g '' A)
      (by rintro _ ⟨X, hX, rfl⟩; exact hpos X hX) hBdef hQ
      (by rintro _ ⟨X, hX, rfl⟩; exact ⟨X 0, X, hX, rfl, rfl⟩)
    have hθfin : (θ '' (g '' A)).Finite :=
      h58 M D (g '' A) θ (by rintro _ ⟨X, hX, rfl⟩; exact hpos X hX) hθdef
    -- (v) every value is a value of `g(θ γ, ·)`
    refine (hθfin.biUnion fun a _ => hfib a).subset ?_
    intro γ hγ
    obtain ⟨X, hX, hX0, hXg⟩ := hθQ γ hγ
    replace hX0 : X 0 = θ γ := hX0
    replace hXg : g X = γ := hXg
    refine Set.mem_biUnion (x := θ γ) ⟨γ, hγ, rfl⟩ ⟨Fin.tail X, ?_, ?_⟩
    · show Fin.cons (θ γ) (Fin.tail X) ∈ A
      rw [← hX0, Fin.cons_self_tail]; exact hX
    · show g (Fin.cons (θ γ) (Fin.tail X)) = γ
      rw [← hX0, Fin.cons_self_tail]; exact hXg

end Definable

end PseudoExp.Section2
