module

public import PseudoExpSection4.DimFlag

/-!
# The index `k + l` of Lemma 4.21

* `ContrEnd D S n m Fl A m₁ Fl₁ Z`: a standard contraction of `A` together with its final
  object `Z ⊆ KΔ^{m₁}` with the flags `Fl₁` (an object of `Λ[*]`, graded by `deg Fl₁`); its class
  is `τG Fl₁ Z` (`ContrEnd.contrVal`), and every `ContrVal` comes from one
  (`ContrVal.exists_end`).
* `ContrEnd.tsl`: a standard contraction restricts to the slices along a `KΔ`-coordinate, with
  the final object sliced along the corresponding coordinate.
* `Hyp4X.contrEnd_deg_le`: **the degree bound**: if the fibers of `A` have degrees at most `k`
  and `dim(pr_VF A) ≤ l`, the final object of every standard contraction of `A` has degrees at
  most `k + l`, that is, it is an object of `Λ[≤ k + l]`. A step adds `1` to the degree of a point
  only where the contracted coordinate is not frozen, and those points lie over a set of smaller
  dimension (`Hyp4X.projDim_flag_one`).
* `Hyp4X.lemma_4_21_index`: **Lemma 4.21 with the index**: under its hypotheses, the two
  standard contractions are objects of `Λ[≤ k + l]` with the same class in `𝒪 ⌞ 𝒪`, so they are
  `isp`-related in `Λ[≤ k + l]` (Remark 4.12).
* `Hyp4X.dimHyp`: `DimHyp` follows from `Hyp4X` and Section 2's cited `VFDimRankBound`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 PseudoExp.Section4

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

open SignedValuedData

/-- A standard contraction together with its final object. -/
inductive ContrEnd (D : TKVFModel hT hexp M) (S : Set M) : (n m : ℕ) → Finset (Fin m) →
    Set (Fin (n + m) → M) → (m₁ : ℕ) → Finset (Fin m₁) → Set (Fin m₁ → M) → Prop
  | nil {m : ℕ} (Fl : Finset (Fin m)) (A : Set (Fin (0 + m) → M)) :
      ContrEnd D S 0 m Fl A m Fl (fib0 A)
  | cons {n₀ m r m₁ : ℕ} {Fl : Finset (Fin m)} {A : Set (Fin (n₀ + 1 + m) → M)}
      {g : (Fin n₀ → M) → (Fin (m + 1) → M) → M}
      {h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin r → M)} {Fl₁ : Finset (Fin m₁)}
      {Z : Set (Fin m₁ → M)} (hstep : D.IsStep S A g h)
      (hrest : ContrEnd D S n₀ (m + 1 + r + 1) (newFl Fl r) (D.contr A g h) m₁ Fl₁ Z) :
      ContrEnd D S (n₀ + 1) m Fl A m₁ Fl₁ Z

variable {D : TKVFModel hT hexp M} {S : Set M}

theorem ContrEnd.contrVal {Vd : VdDEuler D} {n m m₁ : ℕ} {Fl : Finset (Fin m)}
    {A : Set (Fin (n + m) → M)} {Fl₁ : Finset (Fin m₁)} {Z : Set (Fin m₁ → M)}
    (hc : ContrEnd D S n m Fl A m₁ Fl₁ Z) : ContrVal S Vd n m Fl A (τG Vd Fl₁ Z) := by
  induction hc with
  | nil Fl A => exact ContrVal.nil Fl A
  | cons hstep _ ih => exact ContrVal.cons hstep ih

theorem ContrVal.exists_end {Vd : VdDEuler D} {n m : ℕ} {Fl : Finset (Fin m)}
    {A : Set (Fin (n + m) → M)} {c : DimEuler2} (hc : ContrVal S Vd n m Fl A c) :
    ∃ (m₁ : ℕ) (Fl₁ : Finset (Fin m₁)) (Z : Set (Fin m₁ → M)),
      ContrEnd D S n m Fl A m₁ Fl₁ Z ∧ c = τG Vd Fl₁ Z := by
  induction hc with
  | nil Fl A => exact ⟨_, Fl, _, ContrEnd.nil Fl A, rfl⟩
  | cons hstep _ ih =>
    obtain ⟨m₁, Fl₁, Z, hZ, e⟩ := ih
    exact ⟨m₁, Fl₁, Z, ContrEnd.cons hstep hZ, e⟩

theorem ContrEnd.cons_inv {n₀ m m₁ : ℕ} {Fl : Finset (Fin m)} {A : Set (Fin (n₀ + 1 + m) → M)}
    {Fl₁ : Finset (Fin m₁)} {Z : Set (Fin m₁ → M)}
    (hc : ContrEnd D S (n₀ + 1) m Fl A m₁ Fl₁ Z) :
    ∃ (r : ℕ) (g : (Fin n₀ → M) → (Fin (m + 1) → M) → M)
      (h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin r → M)),
      D.IsStep S A g h ∧ ContrEnd D S n₀ (m + 1 + r + 1) (newFl Fl r) (D.contr A g h) m₁ Fl₁ Z := by
  cases hc with
  | cons hstep hrest => exact ⟨_, _, _, hstep, hrest⟩

theorem ContrEnd.nil_inv {m m₁ : ℕ} {Fl : Finset (Fin m)} {A : Set (Fin (0 + m) → M)}
    {Fl₁ : Finset (Fin m₁)} {Z : Set (Fin m₁ → M)} (hc : ContrEnd D S 0 m Fl A m₁ Fl₁ Z) :
    ∃ e : m₁ = m, e ▸ Fl₁ = Fl ∧ e ▸ Z = fib0 A := by
  cases hc with
  | nil => exact ⟨rfl, rfl, rfl⟩

/-- A nonempty final object comes from a nonempty set. -/
theorem ContrEnd.nonempty {n m m₁ : ℕ} {Fl : Finset (Fin m)} {A : Set (Fin (n + m) → M)}
    {Fl₁ : Finset (Fin m₁)} {Z : Set (Fin m₁ → M)} (hc : ContrEnd D S n m Fl A m₁ Fl₁ Z)
    (hZ : Z.Nonempty) : A.Nonempty := by
  induction hc with
  | nil Fl A =>
    obtain ⟨z, hz⟩ := hZ
    exact ⟨_, hz⟩
  | cons hstep _ ih =>
    obtain ⟨x, hx⟩ := ih hZ
    have hx' : (fun l => x (Fin.natAdd _ l)) ∈ D.cfib _ _ _ fun j => x (Fin.castAdd _ j) := hx
    obtain ⟨w, ⟨y, hy, -⟩, -⟩ := hx'
    exact ⟨_, hy⟩

/-- **Slices of a standard contraction.** -/
theorem ContrEnd.tsl {n m m₁ : ℕ} {Fl : Finset (Fin m)} {A : Set (Fin (n + m) → M)}
    {Fl₁ : Finset (Fin m₁)} {Z : Set (Fin m₁ → M)} (hc : ContrEnd D S n m Fl A m₁ Fl₁ Z) :
    D.KTail A → ∀ j : Fin m, ∃ j₁ : Fin m₁,
      (∀ V : Set M, ContrEnd D S n m Fl (tsl A j V) m₁ Fl₁ (csl Z j₁ V)) ∧
      ∀ z ∈ Z, ∃ a, ∃ t ∈ vfib A a, t j = z j₁ := by
  induction hc with
  | @nil m Fl A =>
    intro _ j
    refine ⟨j, fun V => ?_, fun z hz => ⟨Fin.elim0, z, hz, rfl⟩⟩
    rw [← fib0_tsl]
    exact ContrEnd.nil Fl _
  | @cons n₀ m r m₁ Fl A g h Fl₁ Z hstep hrest ih =>
    intro hK j
    obtain ⟨j₁, hsl, hval⟩ := ih (kTail_contr A g h) (Fin.castSucc (Fin.castAdd r j.succ))
    refine ⟨j₁, fun V => ?_, fun z hz => ?_⟩
    · have := hsl V
      rw [← contr_tsl hK] at this
      exact ContrEnd.cons (isStep_tsl hstep hK j V) this
    · obtain ⟨a, t, ht, htz⟩ := hval z hz
      rw [vfib_contr] at ht
      obtain ⟨w, ⟨y, hy, rfl⟩, rfl⟩ := ht
      refine ⟨Fin.snoc a (y 0), Fin.tail y, hy, ?_⟩
      rw [← htz]
      simp only [cmap0, Fin.snoc_castSucc, lgv, stepMap_castAdd_succ]
      exact (D.lg_of_mem_KΔ (hK _ _ hy j)).symm

/-- **The degree bound**: if the fibers of `A` have degrees at most `k` and `dim(pr_VF A) ≤ l`,
the final object of a standard contraction of `A` has degrees at most `k + l`. -/
theorem Hyp4X.contrEnd_deg_le (H : D.Hyp4X S) (hd : D.DimHyp) : ∀ (n : ℕ) {m : ℕ}
    {Fl : Finset (Fin m)} {A : Set (Fin (n + m) → M)} {k l : ℕ}, D.TKDef S A → D.KTail A →
    (∀ a, ∀ t ∈ vfib A a, deg Fl t ≤ k) → projectionDimension (vfProj A) ≤ l →
    ∀ {m₁ : ℕ} {Fl₁ : Finset (Fin m₁)} {Z : Set (Fin m₁ → M)},
      ContrEnd D S n m Fl A m₁ Fl₁ Z → ∀ z ∈ Z, deg Fl₁ z ≤ k + l
  | 0, m, Fl, A, k, l, _, _, hdeg, _, m₁, Fl₁, Z, hc => by
    obtain ⟨e, eFl, eZ⟩ := hc.nil_inv
    subst e
    subst eFl
    subst eZ
    intro z hz
    exact (hdeg Fin.elim0 z hz).trans (Nat.le_add_right k l)
  | n₀ + 1, m, Fl, A, k, l, hA, hK, hdeg, hdim, m₁, Fl₁, Z, hc => by
    classical
    obtain ⟨r, g, h, hstep, hrest⟩ := hc.cons_inv
    have hB : D.TKDef S (D.contr A g h) := tkDef_contr hA hstep
    have hKB : D.KTail (D.contr A g h) := kTail_contr A g h
    obtain ⟨j₁, hsl, hval⟩ := hrest.tsl hKB (Fin.last (m + 1 + r))
    have hS0 : (0 : M) ∈ S := zero_mem_of_closed H.closed
    have hS1 : (1 : M) ∈ S := one_mem_of_closed H.closed
    have hVv : ∀ v ∈ S, D.TKDef S {u : Fin 1 → M | u 0 ∈ ({v} : Set M)} := fun v hv =>
      tkDef_eq (tkFun1_var 0) (tkFun1_const hv)
    -- the degrees on the contracted fibers
    have hdegB : ∀ a, ∀ t ∈ vfib (D.contr A g h) a, ∃ (y : Fin (m + 1) → M), deg (newFl Fl r) t ≤
        k + t (Fin.last (m + 1 + r)) ∧ (t (Fin.last (m + 1 + r)) = 0 ∨
          t (Fin.last (m + 1 + r)) = 1) ∧ (t (Fin.last (m + 1 + r)) = 0 →
            deg (newFl Fl r) t ≤ k) ∧ (t (Fin.last (m + 1 + r)) = 1 →
              deg (newFl Fl r) t ≤ k + 1) := by
      intro a t ht
      rw [vfib_contr] at ht
      obtain ⟨w, ⟨y, hy, rfl⟩, rfl⟩ := ht
      have hyK : ∀ j, Fin.tail y j ∈ D.KΔ := fun j => hK _ _ hy j
      have hdy := hdeg _ _ hy
      refine ⟨y, ?_⟩
      rw [stepMap, deg_newFl_cfib Fl _ _ y hyK, cmap0_last]
      simp only [flag0]
      split_ifs <;> simp <;> omega
    have hdimB : projectionDimension (vfProj (D.contr A g h)) ≤ l :=
      ((projectionDimension_mono (vfProj_contr_subset A g h)).trans
        (projectionDimension_image_init _)).trans hdim
    intro z hz
    obtain ⟨a, t, ht, htz⟩ := hval z hz
    obtain ⟨y, -, h01, h0, h1⟩ := hdegB a t ht
    rcases h01 with hv0 | hv1
    · -- flag `0`
      have hz0 : z ∈ csl Z j₁ {0} := ⟨hz, by rw [← htz, hv0]; rfl⟩
      refine Hyp4X.contrEnd_deg_le H hd n₀ (tkDef_tsl hB _ (hVv 0 hS0)) (kTail_tsl hKB _ _)
        (fun a' t' ht' => ?_) ((projectionDimension_mono (vfProj_mono fun _ h => h.1)).trans
          hdimB) (hsl {0}) z hz0
      obtain ⟨-, -, -, h0', -⟩ := hdegB a' t' ht'.1
      exact h0' ((Fin.append_right a' t' (Fin.last (m + 1 + r))).symm.trans ht'.2)
    · -- flag `1`
      have hz1 : z ∈ csl Z j₁ {1} := ⟨hz, by rw [← htz, hv1]; rfl⟩
      have hne : (vfProj (tsl (D.contr A g h) (Fin.last (m + 1 + r)) {1})).Nonempty := by
        obtain ⟨x, hx⟩ := (hsl {1}).nonempty ⟨z, hz1⟩
        exact ⟨_, _, show Fin.append (fun j => x (Fin.castAdd _ j)) (fun l => x (Fin.natAdd _ l))
          ∈ _ by rw [split_append]; exact hx⟩
      have hdim1 := H.projDim_flag_one hd hA hK hstep hne
      have hl : projectionDimension (vfProj (tsl (D.contr A g h) (Fin.last (m + 1 + r)) {1})) ≤ l - 1 := by
        omega
      have := Hyp4X.contrEnd_deg_le H hd n₀ (k := k + 1) (l := l - 1)
        (tkDef_tsl hB _ (hVv 1 hS1)) (kTail_tsl hKB _ _)
        (fun a' t' ht' => by
          obtain ⟨-, -, -, -, h1'⟩ := hdegB a' t' ht'.1
          exact h1' ((Fin.append_right a' t' (Fin.last (m + 1 + r))).symm.trans ht'.2)) hl (hsl {1}) z hz1
      omega

/-- **Lemma 4.21 with the index `k + l`.** Under the hypotheses of Lemma 4.21, if the fibers of
`A` and `A'` have degrees at most `k` (objects of `Λ[≤ k]`) and their `VF`-projections have
dimension at most `l`, then the final objects of any standard contractions of `A` and `A'` are
objects of `Λ[≤ k + l]` with the same class in `𝒪 ⌞ 𝒪`; by Remark 4.12, they are
`isp`-related in `Λ[≤ k + l]`. -/
theorem Hyp4X.lemma_4_21_index (H : D.Hyp4X S) (hF : VdDFamily H.vdd) (hd : D.DimHyp)
    {n m m' : ℕ} {Fl : Finset (Fin m)} {Fl' : Finset (Fin m')} {A : Set (Fin (n + m) → M)}
    {A' : Set (Fin (n + m') → M)} (hA : D.TKDef S A) (hA' : D.TKDef S A') (hK : D.KTail A)
    (hK' : D.KTail A') (hfib : ∀ a, τG H.vdd Fl (vfib A a) = τG H.vdd Fl' (vfib A' a))
    {k l : ℕ} (hdeg : ∀ a, ∀ t ∈ vfib A a, deg Fl t ≤ k)
    (hdeg' : ∀ a, ∀ t ∈ vfib A' a, deg Fl' t ≤ k)
    (hdim : projectionDimension (vfProj A) ≤ l) (hdim' : projectionDimension (vfProj A') ≤ l)
    {m₁ m₁' : ℕ} {Fl₁ : Finset (Fin m₁)} {Fl₁' : Finset (Fin m₁')} {Z : Set (Fin m₁ → M)}
    {Z' : Set (Fin m₁' → M)} (hc : ContrEnd D S n m Fl A m₁ Fl₁ Z)
    (hc' : ContrEnd D S n m' Fl' A' m₁' Fl₁' Z') :
    (∀ z ∈ Z, deg Fl₁ z ≤ k + l) ∧ (∀ z ∈ Z', deg Fl₁' z ≤ k + l) ∧
      τG H.vdd Fl₁ Z = τG H.vdd Fl₁' Z' :=
  ⟨H.contrEnd_deg_le hd n hA hK hdeg hdim hc, H.contrEnd_deg_le hd n hA' hK' hdeg' hdim' hc',
    H.lemma_4_21 hF n hA hA' hK hK' hfib hc.contrVal hc'.contrVal⟩

/-- `DimHyp` adds only Section 2's cited rank characterization `VFDimRankBound` to `Hyp4X`:
`ω`-saturation follows from `κ`-saturation, since `ℵ₀ < κ`. -/
theorem Hyp4X.dimHyp (H : D.Hyp4X S) (hrank : D.VFDimRankBound) : D.DimHyp :=
  letI := D.toLTKStructure
  ⟨isSat_mono H.sat (H.toHyp34.aleph0_lt H.card).le, ⟨H.Tconvex, H.tconvex⟩, H.res, H.val,
    H.cont, hrank⟩

theorem projectionDimension_le_of_dimDef (hd : D.DimHyp) {n : ℕ} {X : Set (Fin n → M)}
    (hX : D.TKDef S X) {l : ℕ} (h : D.dimDef X ≤ l) : projectionDimension X ≤ l := by
  rcases X.eq_empty_or_nonempty with he | hne
  · rw [he, projectionDimension_eq_zero_of_subsingleton Set.subsingleton_empty]
    exact Nat.zero_le _
  · rw [dimDef_eq_projectionDimension hd (hX.mono (Set.subset_univ _)) hne] at h
    exact_mod_cast h

/-- **Lemma 4.21 with the index**, with `dim A = l` in the sense of Section 2's dimension
(`dimDef`, Remark 2.21). -/
theorem Hyp4X.lemma_4_21_index' (H : D.Hyp4X S) (hF : VdDFamily H.vdd) (hd : D.DimHyp)
    {n m m' : ℕ} {Fl : Finset (Fin m)} {Fl' : Finset (Fin m')} {A : Set (Fin (n + m) → M)}
    {A' : Set (Fin (n + m') → M)} (hA : D.TKDef S A) (hA' : D.TKDef S A') (hK : D.KTail A)
    (hK' : D.KTail A') (hfib : ∀ a, τG H.vdd Fl (vfib A a) = τG H.vdd Fl' (vfib A' a))
    {k l : ℕ} (hdeg : ∀ a, ∀ t ∈ vfib A a, deg Fl t ≤ k)
    (hdeg' : ∀ a, ∀ t ∈ vfib A' a, deg Fl' t ≤ k)
    (hdim : D.dimDef (vfProj A) ≤ l) (hdim' : D.dimDef (vfProj A') ≤ l)
    {m₁ m₁' : ℕ} {Fl₁ : Finset (Fin m₁)} {Fl₁' : Finset (Fin m₁')} {Z : Set (Fin m₁ → M)}
    {Z' : Set (Fin m₁' → M)} (hc : ContrEnd D S n m Fl A m₁ Fl₁ Z)
    (hc' : ContrEnd D S n m' Fl' A' m₁' Fl₁' Z') :
    (∀ z ∈ Z, deg Fl₁ z ≤ k + l) ∧ (∀ z ∈ Z', deg Fl₁' z ≤ k + l) ∧
      τG H.vdd Fl₁ Z = τG H.vdd Fl₁' Z' :=
  H.lemma_4_21_index hF hd hA hA' hK hK' hfib hdeg hdeg'
    (projectionDimension_le_of_dimDef hd (tkDef_vfProj hA) hdim)
    (projectionDimension_le_of_dimDef hd (tkDef_vfProj hA') hdim') hc hc'

end TKVFModel

end PseudoExp.Section2
