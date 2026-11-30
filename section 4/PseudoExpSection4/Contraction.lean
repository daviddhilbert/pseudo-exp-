module

public import PseudoExpSection4.Uniform

/-!
# Standard contractions (the paragraph before Definition 4.18, and Definition 4.18)

Representation (decision U8 continued). A set `A ⊆ VF^n × KΔ^m` is a subset of `M^(n + m)`: the
first `n` coordinates are its `VF`-coordinates and the last `m` lie in `KΔ` (`KTail`). Its
`KΔ`-coordinates are graded by a finite set `Fl ⊆ Fin m` of flags, with values `0` or `1`
(`FlagsIn`); the degree of a point is the number of flags equal to `1` (`deg`).

A contraction step (`IsStep S A g h`) acts on the last `VF`-coordinate. Over each
`a ∈ VF^{n₀}`, the fiber `fib1 A a ⊆ VF × KΔ^m` is mapped injectively by
`y ↦ (g a y, y_1, …, y_m, h a y)` (`stepMap`), which changes only the `VF`-coordinate and appends
`r` coordinates in `KΔ`, onto an `RV`-pullback; and the whole is `S`-definable. Such a step is in
particular relatively unary in that coordinate (Definition 4.15). Then the coordinate is
`lg`-contracted (`cfib`, `contr`): the coordinates of the image of each fiber are replaced by their
`lg`, and a new flag (`flag0`) records whether the moved coordinate is not frozen in its polydisc,
so that the degree of the polydisc is carried along; the flags become `newFl Fl r`.

The paper requires the step to be relatively special. On a fiber, a relatively special bijection
onto an `RV`-pullback is in particular a definable bijection onto an `RV`-pullback, and by
Lemma 4.19 the class in `𝒪 ⌞ 𝒪` of the contracted fiber does not depend on which one is taken.
So the results below are stated for this wider class of steps, which contains the steps of the
paper; the author accepted it for the formalization on 30 November 2026, with the paper unchanged.
As in the paper since its correction of that day, each step records the degree of the contracted
coordinate, and no lift of the steps is built.

A standard contraction contracts the `VF`-coordinates from the last to the first, one step each;
when no `VF`-coordinate is left, the result is a graded set in `KΔ`, an object of `Λ[*]`. Other
orders are obtained by permuting the `VF`-coordinates first (`permV`, in `OrderIndep`).
`ContrVal S Vd n m Fl A c`: some standard contraction of `A ⊆ VF^n × KΔ^m` with flags `Fl` has
the class `c` in `𝒪 ⌞ 𝒪` (`τG`, computed with the cited invariant `Vd` of van den Dries).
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

/-! ### Graded classes without definability proofs -/

/-- The graded class of the `lg`-data of `Y`: in degree `k`, the class of the codes of the
polydiscs with `k` coordinates not frozen. For `S`-definable `Y` it is the class of `pullbackG Y`
(`Hyp4K.gcls_pullbackG_eq`). -/
noncomputable def gclsR (Vd : VdDEuler D) {N : ℕ} (Y : Set (Fin N → M)) : DimEuler[X] :=
  ∑ k ∈ Finset.range (N + 1), C (Vd.cls (D.toK (codesOf D Y Y k))) * X ^ k

theorem Hyp4K.gcls_pullbackG_eq (H : D.Hyp4K S) {N : ℕ} {Y : Set (Fin N → M)}
    (hY : D.TKDef S Y) : H.gcls (pullbackG H.closed hY) = gclsR H.vdd Y := by
  ext k
  rw [H.coeff_gcls_pullbackG' hY k, gclsR, finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · rw [if_pos rfl]
  · intro b _ hb
    rw [if_neg (Ne.symm hb)]
  · intro hk
    rw [if_pos rfl]
    have : N < k := by simpa using hk
    rw [codesOf_eq_empty this]
    exact H.cls_empty _

/-- The degree of a point: the number of flags equal to `1`. -/
noncomputable def deg {N : ℕ} (Fl : Finset (Fin N)) (x : Fin N → M) : ℕ :=
  (Fl.filter fun l => x l = 1).card

theorem deg_le {N : ℕ} (Fl : Finset (Fin N)) (x : Fin N → M) : deg Fl x ≤ N :=
  (Finset.card_filter_le _ _).trans (Finset.card_le_univ _) |>.trans (by simp)

/-- The part of degree `k`. -/
def gpart {N : ℕ} (Fl : Finset (Fin N)) (A : Set (Fin N → M)) (k : ℕ) : Set (Fin N → M) :=
  {x | x ∈ A ∧ deg Fl x = k}

/-- The class in `𝒪 ⌞ 𝒪` of a set with graded `KΔ`-coordinates: the degree of a point adds to the
degree of its polydisc. -/
noncomputable def τG (Vd : VdDEuler D) {N : ℕ} (Fl : Finset (Fin N)) (A : Set (Fin N → M)) :
    DimEuler2 :=
  toDE2 (∑ d ∈ Finset.range (N + 1), X ^ d * gclsR Vd (gpart Fl A d))

/-! ### Sets with graded `KΔ`-coordinates -/

/-- The fiber of `A ⊆ VF^n × KΔ^m` over `a ∈ VF^n`. -/
def vfib {n m : ℕ} (A : Set (Fin (n + m) → M)) (a : Fin n → M) : Set (Fin m → M) :=
  {c | Fin.append a c ∈ A}

/-- The coordinates after the first `n` lie in `KΔ`. -/
def KTail (D : TKVFModel hT hexp M) {n m : ℕ} (A : Set (Fin (n + m) → M)) : Prop :=
  ∀ a, ∀ c ∈ vfib A a, ∀ l, c l ∈ D.KΔ

/-- The flags take the values `0` and `1`. -/
def FlagsIn {n m : ℕ} (Fl : Finset (Fin m)) (A : Set (Fin (n + m) → M)) : Prop :=
  ∀ a, ∀ c ∈ vfib A a, ∀ l ∈ Fl, c l = 0 ∨ c l = 1

/-! ### A contraction step on the last `VF`-coordinate -/

/-- The fiber over `a ∈ VF^{n₀}` of `A ⊆ VF^{n₀+1} × KΔ^m`, as a subset of `VF × KΔ^m`
(the last `VF`-coordinate first). -/
def fib1 {n₀ m : ℕ} (A : Set (Fin (n₀ + 1 + m) → M)) (a : Fin n₀ → M) : Set (Fin (m + 1) → M) :=
  {y | Fin.append (Fin.snoc a (y 0)) (Fin.tail y) ∈ A}

/-- The map of a step on a fiber: the `VF`-coordinate replaced by `g`, the coordinates `h`
appended. -/
noncomputable def stepF {m r : ℕ} (g : M) (hv : Fin r → M) (y : Fin (m + 1) → M) :
    Fin (m + 1 + r) → M :=
  Fin.append (Fin.cons g (Fin.tail y)) hv

/-- The map of a step on `A`, fiber by fiber. -/
noncomputable def stepMap {n₀ m r : ℕ} (g : (Fin n₀ → M) → (Fin (m + 1) → M) → M)
    (h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin r → M)) (a : Fin n₀ → M)
    (y : Fin (m + 1) → M) : Fin (m + 1 + r) → M :=
  stepF (g a y) (h a y) y

/-- The point of `VF^{n₀} × VF^{m+1}` read from `VF^{n₀+1} × KΔ^m`. -/
def splitPt {n₀ m : ℕ} (x : Fin (n₀ + 1 + m) → M) : Fin (n₀ + (m + 1)) → M :=
  Fin.append (fun j => x (Fin.castAdd m j.castSucc))
    (Fin.cons (x (Fin.castAdd m (Fin.last n₀))) fun l => x (Fin.natAdd (n₀ + 1) l))

/-- **A contraction step** on the last `VF`-coordinate of `A ⊆ VF^{n₀+1} × KΔ^m`: on each fiber
over `a ∈ VF^{n₀}`, an injection `y ↦ (g a y, y_1, …, y_m, h a y)` with the appended coordinates in
`KΔ`, whose image is an `RV`-pullback; and the whole is `S`-definable. -/
structure IsStep (S : Set M) {n₀ m r : ℕ} (A : Set (Fin (n₀ + 1 + m) → M))
    (g : (Fin n₀ → M) → (Fin (m + 1) → M) → M)
    (h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin r → M)) : Prop where
  tkFun : D.TKFunV S fun x : Fin (n₀ + (m + 1)) → M =>
    stepMap g h (fun j => x (Fin.castAdd (m + 1) j)) (fun l => x (Fin.natAdd n₀ l))
  inj : ∀ a, Set.InjOn (stepMap g h a) (fib1 A a)
  hK : ∀ a, ∀ y ∈ fib1 A a, ∀ t, h a y t ∈ D.KΔ
  pb : ∀ a, D.IsRVPullback (stepMap g h a '' fib1 A a)

open Classical in
/-- The flag of a point of an `RV`-pullback with one `VF`-coordinate `o`: `1` if that coordinate
is not frozen in its polydisc. -/
noncomputable def flag0 (D : TKVFModel hT hexp M) {K : ℕ} (X : Set (Fin K → M)) (o : Fin K)
    (y : Fin K → M) : M :=
  if o ∈ D.frozen X (D.lgv y) then 0 else 1

/-- `lg`-contraction: all coordinates replaced by their `lg`, and the flag of `o` appended. -/
noncomputable def cmap0 (D : TKVFModel hT hexp M) {K : ℕ} (X : Set (Fin K → M)) (o : Fin K)
    (y : Fin K → M) : Fin (K + 1) → M :=
  Fin.snoc (D.lgv y) (D.flag0 X o y)

/-- The contracted fiber. -/
noncomputable def cfib {n₀ m r : ℕ} (D : TKVFModel hT hexp M) (A : Set (Fin (n₀ + 1 + m) → M))
    (g : (Fin n₀ → M) → (Fin (m + 1) → M) → M)
    (h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin r → M)) (a : Fin n₀ → M) :
    Set (Fin (m + 1 + r + 1) → M) :=
  D.cmap0 (stepMap g h a '' fib1 A a) (Fin.castAdd r 0) '' (stepMap g h a '' fib1 A a)

/-- The contracted set `A_{-i}`: over each `a ∈ VF^{n₀}`, the contracted fiber. -/
def contr {n₀ m r : ℕ} (D : TKVFModel hT hexp M) (A : Set (Fin (n₀ + 1 + m) → M))
    (g : (Fin n₀ → M) → (Fin (m + 1) → M) → M)
    (h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin r → M)) :
    Set (Fin (n₀ + (m + 1 + r + 1)) → M) :=
  {x | (fun l => x (Fin.natAdd n₀ l)) ∈ D.cfib A g h fun j => x (Fin.castAdd _ j)}

/-- The flags after contracting: the old ones (shifted past the contracted coordinate) and the new
last coordinate. -/
def newFl {m : ℕ} (Fl : Finset (Fin m)) (r : ℕ) : Finset (Fin (m + 1 + r + 1)) :=
  insert (Fin.last _) ((Fl.map (Fin.succEmb m)).map ((Fin.castAddEmb r).trans Fin.castSuccEmb))

/-- The fiber of `A` over the empty tuple, for `A ⊆ VF^0 × KΔ^m`. -/
def fib0 {m : ℕ} (A : Set (Fin (0 + m) → M)) : Set (Fin m → M) := vfib A Fin.elim0

/-- **Definition 4.18 (as values).** `ContrVal S Vd n m Fl A c`: some standard contraction of
`A ⊆ VF^n × KΔ^m` (flags `Fl`), contracting the `VF`-coordinates from the last to the first with
steps definable over `S`, has the class `c` in `𝒪 ⌞ 𝒪`. Other orders are obtained by permuting the
`VF`-coordinates first. -/
inductive ContrVal (S : Set M) (Vd : VdDEuler D) : (n m : ℕ) → Finset (Fin m) →
    Set (Fin (n + m) → M) → DimEuler2 → Prop
  | nil {m : ℕ} (Fl : Finset (Fin m)) (A : Set (Fin (0 + m) → M)) :
      ContrVal S Vd 0 m Fl A (τG Vd Fl (fib0 A))
  | cons {n₀ m r : ℕ} {Fl : Finset (Fin m)} {A : Set (Fin (n₀ + 1 + m) → M)}
      {g : (Fin n₀ → M) → (Fin (m + 1) → M) → M}
      {h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin r → M)} {c : DimEuler2}
      (hstep : D.IsStep S A g h)
      (hrest : ContrVal S Vd n₀ (m + 1 + r + 1) (newFl Fl r) (D.contr A g h) c) :
      ContrVal S Vd (n₀ + 1) m Fl A c

/-! ### Basic properties -/

theorem vfib_contr {n₀ m r : ℕ} (A : Set (Fin (n₀ + 1 + m) → M))
    (g : (Fin n₀ → M) → (Fin (m + 1) → M) → M)
    (h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin r → M)) (a : Fin n₀ → M) :
    vfib (D.contr A g h) a = D.cfib A g h a := by
  ext z
  simp only [vfib, contr, Set.mem_ofPred_eq, Fin.append_right]
  have : (fun j => Fin.append a z (Fin.castAdd (m + 1 + r + 1) j)) = a := by
    funext j; simp
  rw [this]

theorem flag0_mem {K : ℕ} (X : Set (Fin K → M)) (o : Fin K) (y : Fin K → M) :
    D.flag0 X o y = 0 ∨ D.flag0 X o y = 1 := by
  unfold flag0; split_ifs <;> simp

theorem flag0_mem_KΔ {K : ℕ} (X : Set (Fin K → M)) (o : Fin K) (y : Fin K → M) :
    D.flag0 X o y ∈ D.KΔ := by
  rcases flag0_mem (D := D) X o y with h | h <;> rw [h]
  · exact D.lg_zero ▸ D.lg_mem_KΔ 0
  · exact D.K_subset_KΔ D.K.one_mem

theorem cmap0_castSucc {K : ℕ} (X : Set (Fin K → M)) (o : Fin K) (y : Fin K → M)
    (j : Fin K) : D.cmap0 X o y j.castSucc = D.lg (y j) := by
  simp [cmap0, lgv]

theorem cmap0_last {K : ℕ} (X : Set (Fin K → M)) (o : Fin K) (y : Fin K → M) :
    D.cmap0 X o y (Fin.last _) = D.flag0 X o y := by
  simp [cmap0]

/-- The contracted set lies in `VF^{n₀} × KΔ^{m+1+r+1}`. -/
theorem kTail_contr {n₀ m r : ℕ} (A : Set (Fin (n₀ + 1 + m) → M))
    (g : (Fin n₀ → M) → (Fin (m + 1) → M) → M)
    (h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin r → M)) : D.KTail (D.contr A g h) := by
  intro a z hz l
  rw [vfib_contr] at hz
  obtain ⟨_, ⟨y, -, rfl⟩, rfl⟩ := hz
  induction l using Fin.lastCases with
  | last => rw [cmap0_last]; exact flag0_mem_KΔ _ _ _
  | cast l => rw [cmap0_castSucc]; exact D.lg_mem_KΔ _

/-- The flags of the contracted set are `0` or `1`. -/
theorem flagsIn_contr {n₀ m r : ℕ} {Fl : Finset (Fin m)} {A : Set (Fin (n₀ + 1 + m) → M)}
    (hA : FlagsIn Fl A) (g : (Fin n₀ → M) → (Fin (m + 1) → M) → M)
    (h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin r → M)) :
    FlagsIn (newFl Fl r) (D.contr A g h) := by
  intro a z hz l hl
  rw [vfib_contr] at hz
  obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hz
  simp only [newFl, Finset.mem_insert, Finset.mem_map, Function.Embedding.trans_apply,
    Fin.castSuccEmb_apply, Fin.castAddEmb_apply, Fin.coe_succEmb] at hl
  rcases hl with rfl | ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  · rw [cmap0_last]; exact flag0_mem _ _ _
  · rw [cmap0_castSucc]
    have e1 : stepMap g h a y (Fin.castAdd r j.succ) = y j.succ := by
      simp [stepMap, stepF, Fin.tail]
    rw [e1]
    have : Fin.tail y j = 0 ∨ Fin.tail y j = 1 := hA (Fin.snoc a (y 0)) (Fin.tail y) hy j hj
    simp only [Fin.tail] at this
    rcases this with e | e <;> rw [e]
    · left; exact D.lg_zero
    · right; exact D.lg_one

end TKVFModel

end PseudoExp.Section2
