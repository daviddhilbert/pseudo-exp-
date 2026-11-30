module

public import PseudoExpSection4.CompFrozen

/-!
# One component of a special bijection is a chain of blowups on classes

Let `X` be an `S`-definable `RV`-pullback and `c` a component valid on `X` (coordinate `i`, slot
`s`, locus `L`). Grouping the codes of `X` by degree (`pullbackG`), and writing `C_k` for the codes
of the points of `L` (degree `k ≥ 1`, since `i` is not frozen on `L`), the codes of `c(X)` in
degree `k` are, up to `S`-definable bijections,

* the codes of the points of `X ∖ L` of degree `k` (`sigNL`: the slot receives the entries of `i`),
* `C_k × Q` (`sigQ`: the points with `x_i − λ(x) ≠ 0`; the entries of `i` are multiplied by
  `q ∈ Q`, which is `(ac, vv)` of `(x_i − λ(x)) / x_i`),
* `C_{k+1}` (`sig0`: the points with `x_i = λ(x)`, where `i` becomes frozen).

So the class of `c(X)` is obtained from that of `X` by blowups at the loci `C_1, …, C_N`
(`cbstar_of_coeffs`, `Hyp4K.cbstar_comp`). This is the content of Lemma 4.14 for one component;
`Hyp4K.cbstar_chain` iterates it along a valid chain.
-/

@[expose] public section

namespace PseudoExp.Section4

open Polynomial

/-- Blowups at the loci `c_1, …, c_n` in degrees `1, …, n`, made in increasing order: if
`p_k = c_k + a_k` and `p'_k = a_k + c_k·[Q] + c_{k+1}` for `k ≤ n`, with `c_0 = c_{n+1} = 0`,
and both vanish above `n`, then `p'` is a blowup of `p`. -/
theorem cbstar_of_coeffs {p p' : DimEuler[X]} (n : ℕ) (a c : ℕ → DimEuler) (hc0 : c 0 = 0)
    (hcn : c (n + 1) = 0) (hp : ∀ k ≤ n, p.coeff k = c k + a k)
    (hp' : ∀ k ≤ n, p'.coeff k = a k + c k * qcls + c (k + 1))
    (hpn : ∀ k, n < k → p.coeff k = 0) (hpn' : ∀ k, n < k → p'.coeff k = 0) : CBStar p p' := by
  have key : ∀ j ≤ n, ∃ q, CBStar p q ∧ ∀ k, q.coeff k =
      if k < j then a k + c k * qcls + c (k + 1) else if k = j then a j + c j * qcls
      else p.coeff k := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨p, Relation.ReflTransGen.refl, fun k => ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [hp 0 (Nat.zero_le _), hc0]
      · simp [show ¬ k < 0 by omega, show k ≠ 0 by omega]
    | succ j ih =>
      intro hj
      obtain ⟨q, hq, hqc⟩ := ih (by omega)
      have hsplit : c (j + 1) + a (j + 1) = q.coeff (j + 1) := by
        rw [hqc]; simp [hp (j + 1) hj]
      refine ⟨stepRes q (j + 1) (c (j + 1)) (a (j + 1)),
        hq.tail (exists_CBStep q (by omega) _ _ hsplit), fun k => ?_⟩
      rw [coeff_stepRes _ (by omega)]
      simp only [Nat.add_sub_cancel]
      by_cases h1 : k = j + 1
      · subst h1; simp [add_comm]
      · by_cases h2 : k = j
        · subst h2; simp [hqc]
        · rw [if_neg h1, if_neg h2, hqc]
          by_cases h3 : k < j
          · simp [h3, show k < j + 1 by omega]
          · simp [h3, h2, show ¬ k < j + 1 by omega, h1]
  obtain ⟨q, hq, hqc⟩ := key n le_rfl
  have : q = p' := by
    ext k
    rw [hqc]
    by_cases h1 : k < n
    · rw [if_pos h1, hp' k h1.le]
    · by_cases h2 : k = n
      · subst h2; rw [if_neg h1, if_pos rfl, hp' k le_rfl, hcn, add_zero]
      · rw [if_neg h1, if_neg h2, hpn k (by omega), hpn' k (by omega)]
  exact this ▸ hq

end PseudoExp.Section4

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 PseudoExp.Section4
  Polynomial SignedValuedData

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

variable {D : TKVFModel hT hexp M} {S : Set M} {N : ℕ}

/-! ### Positions in a code -/

/-- The position of the frozen-indicator of coordinate `i` in a code. -/
def iInd (i : Fin N) : Fin (N + N + N) := Fin.castAdd N (Fin.castAdd N i)
/-- The position of `ac ∘ lg` of coordinate `i` in a code. -/
def iAc (i : Fin N) : Fin (N + N + N) := Fin.castAdd N (Fin.natAdd N i)
/-- The position of `vv ∘ lg` of coordinate `i` in a code. -/
def iVv (i : Fin N) : Fin (N + N + N) := Fin.natAdd (N + N) i

@[simp] theorem iInd_inj {i j : Fin N} : iInd i = iInd j ↔ i = j := by
  simp [iInd, Fin.ext_iff]
@[simp] theorem iAc_inj {i j : Fin N} : iAc i = iAc j ↔ i = j := by
  simp [iAc, Fin.ext_iff]
@[simp] theorem iVv_inj {i j : Fin N} : iVv i = iVv j ↔ i = j := by
  simp [iVv, Fin.ext_iff]
@[simp] theorem iInd_ne_iAc {i j : Fin N} : iInd i ≠ iAc j := by
  simp [iInd, iAc, Fin.ext_iff]; omega
@[simp] theorem iAc_ne_iInd {i j : Fin N} : iAc i ≠ iInd j := fun h => iInd_ne_iAc h.symm
@[simp] theorem iInd_ne_iVv {i j : Fin N} : iInd i ≠ iVv j := by
  simp [iInd, iVv, Fin.ext_iff]; omega
@[simp] theorem iVv_ne_iInd {i j : Fin N} : iVv i ≠ iInd j := fun h => iInd_ne_iVv h.symm
@[simp] theorem iAc_ne_iVv {i j : Fin N} : iAc i ≠ iVv j := by
  simp [iAc, iVv, Fin.ext_iff]; omega
@[simp] theorem iVv_ne_iAc {i j : Fin N} : iVv i ≠ iAc j := fun h => iAc_ne_iVv h.symm

/-- Every position is an indicator, an `ac`- or a `vv`-position. -/
theorem code_cases {P : Fin (N + N + N) → Prop} (h1 : ∀ i, P (iInd i)) (h2 : ∀ i, P (iAc i))
    (h3 : ∀ i, P (iVv i)) (k : Fin (N + N + N)) : P k := by
  refine Fin.addCases (fun k => ?_) (fun i => h3 i) k
  exact Fin.addCases (fun i => h1 i) (fun i => h2 i) k

theorem code_ext {u v : Fin (N + N + N) → M} (h1 : ∀ i, u (iInd i) = v (iInd i))
    (h2 : ∀ i, u (iAc i) = v (iAc i)) (h3 : ∀ i, u (iVv i) = v (iVv i)) : u = v :=
  funext (code_cases h1 h2 h3)

theorem codeF_ind (F : Finset (Fin N)) (x : Fin N → M) (i : Fin N) :
    haveI := Classical.decEq (Fin N)
    codeF D F x (iInd i) = if i ∈ F then 1 else 0 := by
  simp [codeF, iInd]

theorem codeF_ac (F : Finset (Fin N)) (x : Fin N → M) (i : Fin N) :
    codeF D F x (iAc i) = D.ac (D.lg (x i)) := by
  simp only [codeF, iAc, Fin.append_left]
  exact Fin.append_right _ _ i

theorem codeF_vv (F : Finset (Fin N)) (x : Fin N → M) (i : Fin N) :
    codeF D F x (iVv i) = D.vv (D.lg (x i)) := by
  simp [codeF, iVv]

/-- A code determines its frozen set and the `lg`-data of the point. -/
theorem codeF_inj {F F' : Finset (Fin N)} {x x' : Fin N → M}
    (h : codeF D F x = codeF D F' x') : F = F' ∧ D.lgv x = D.lgv x' := by
  classical
  refine ⟨Finset.ext fun i => ?_, funext fun i => ?_⟩
  · have := congrFun h (iInd i)
    rw [codeF_ind, codeF_ind] at this
    by_cases hi : i ∈ F <;> by_cases hi' : i ∈ F' <;> simp_all
  · have ha := congrFun h (iAc i)
    have hv := congrFun h (iVv i)
    rw [codeF_ac, codeF_ac] at ha
    rw [codeF_vv, codeF_vv] at hv
    simp only [lgv]
    rw [← qPt_ac_vv (D := D.toSignedValuedData), ← qPt_ac_vv (D := D.toSignedValuedData) (x' i),
      ← D.ac_lg, ← D.vv_lg, ha, hv, D.ac_lg, D.vv_lg]

/-! ### The code maps -/

/-- Non-locus points: the slot receives the entries of coordinate `i`. -/
noncomputable def sigNL (c : SComp M N) (u : Fin (N + N + N) → M) : Fin (N + N + N) → M :=
  Function.update (Function.update u (iAc c.slot) (u (iAc c.coord))) (iVv c.slot)
    (u (iVv c.coord))

/-- Points with `x_i = λ(x)`: moreover `i` becomes frozen, with entries `0`. -/
noncomputable def sig0 (c : SComp M N) (u : Fin (N + N + N) → M) : Fin (N + N + N) → M :=
  Function.update (Function.update (Function.update (sigNL c u) (iInd c.coord) 1)
    (iAc c.coord) 0) (iVv c.coord) 0

/-- Points with `x_i ≠ λ(x)`: the entries of `i` are multiplied by `q ∈ Q`. -/
noncomputable def sigQ (c : SComp M N) (z : Fin (N + N + N + 2) → M) : Fin (N + N + N) → M :=
  Function.update (Function.update (sigNL c fun j => z (Fin.castAdd 2 j)) (iAc c.coord)
    (z (Fin.castAdd 2 (iAc c.coord)) * z (Fin.natAdd (N + N + N) 0))) (iVv c.coord)
    (z (Fin.castAdd 2 (iVv c.coord)) * z (Fin.natAdd (N + N + N) 1))

theorem TKFunV.update' {α β : Type*} [Finite α] [Finite β] [DecidableEq β] {P : Set M}
    {F : (α → M) → (β → M)} (hF : D.TKFunV P F) (j : β) {g : (α → M) → M} (hg : D.TKFun1 P g) :
    D.TKFunV P fun u => Function.update (F u) j (g u) := by
  refine tkFunV_of_coords fun k => ?_
  by_cases hk : k = j
  · subst hk; simpa using hg
  · simpa [Function.update_of_ne hk] using hF.coord k

theorem tkFunV_sigNL (c : SComp M N) : D.TKFunV S (sigNL c) :=
  TKFunV.update' (TKFunV.update' (tkFunV_comp_map id) _ (tkFun1_var _)) _ (tkFun1_var _)

theorem tkFunV_sig0 (hS : TKClosed D S) (c : SComp M N) : D.TKFunV S (sig0 c) :=
  TKFunV.update' (TKFunV.update' (TKFunV.update' (tkFunV_sigNL c) _
    (tkFun1_const (one_mem_of_closed hS))) _ (tkFun1_const (zero_mem_of_closed hS))) _
    (tkFun1_const (zero_mem_of_closed hS))

theorem tkFunV_sigQ (c : SComp M N) : D.TKFunV S (sigQ c) :=
  TKFunV.update' (TKFunV.update' ((tkFunV_comp_map (Fin.castAdd 2)).comp (tkFunV_sigNL c)) _
    ((tkFun1_var _).mul (tkFun1_var _))) _ ((tkFun1_var _).mul (tkFun1_var _))


@[simp] theorem sigNL_ind (c : SComp M N) (u : Fin (N + N + N) → M) (j : Fin N) :
    sigNL c u (iInd j) = u (iInd j) := by
  simp [sigNL, Function.update_apply]

theorem sigNL_ac (c : SComp M N) (u : Fin (N + N + N) → M) (j : Fin N) :
    sigNL c u (iAc j) = if j = c.slot then u (iAc c.coord) else u (iAc j) := by
  simp [sigNL, Function.update_apply]

theorem sigNL_vv (c : SComp M N) (u : Fin (N + N + N) → M) (j : Fin N) :
    sigNL c u (iVv j) = if j = c.slot then u (iVv c.coord) else u (iVv j) := by
  simp [sigNL, Function.update_apply]

theorem sig0_ind (c : SComp M N) (u : Fin (N + N + N) → M) (j : Fin N) :
    sig0 c u (iInd j) = if j = c.coord then 1 else u (iInd j) := by
  simp [sig0, Function.update_apply]

theorem sig0_ac {c : SComp M N} (hsi : c.slot ≠ c.coord) (u : Fin (N + N + N) → M) (j : Fin N) :
    sig0 c u (iAc j) = if j = c.coord then 0 else if j = c.slot then u (iAc c.coord) else
      u (iAc j) := by
  simp only [sig0, Function.update_apply, iAc_ne_iVv, iAc_ne_iInd, iAc_inj, if_false]
  split_ifs <;> simp_all [sigNL_ac]

theorem sig0_vv {c : SComp M N} (hsi : c.slot ≠ c.coord) (u : Fin (N + N + N) → M) (j : Fin N) :
    sig0 c u (iVv j) = if j = c.coord then 0 else if j = c.slot then u (iVv c.coord) else
      u (iVv j) := by
  simp only [sig0, Function.update_apply, iVv_ne_iAc, iVv_ne_iInd, iVv_inj, if_false]
  split_ifs <;> simp_all [sigNL_vv]

theorem sigQ_ind (c : SComp M N) (z : Fin (N + N + N + 2) → M) (j : Fin N) :
    sigQ c z (iInd j) = z (Fin.castAdd 2 (iInd j)) := by
  simp [sigQ, Function.update_apply]

theorem sigQ_ac {c : SComp M N} (hsi : c.slot ≠ c.coord) (z : Fin (N + N + N + 2) → M)
    (j : Fin N) :
    sigQ c z (iAc j) = if j = c.coord then z (Fin.castAdd 2 (iAc c.coord)) *
      z (Fin.natAdd (N + N + N) 0) else if j = c.slot then z (Fin.castAdd 2 (iAc c.coord)) else
      z (Fin.castAdd 2 (iAc j)) := by
  simp only [sigQ, Function.update_apply, iAc_ne_iVv, iAc_inj, if_false]
  split_ifs <;> simp_all [sigNL_ac]

theorem sigQ_vv {c : SComp M N} (hsi : c.slot ≠ c.coord) (z : Fin (N + N + N + 2) → M)
    (j : Fin N) :
    sigQ c z (iVv j) = if j = c.coord then z (Fin.castAdd 2 (iVv c.coord)) *
      z (Fin.natAdd (N + N + N) 1) else if j = c.slot then z (Fin.castAdd 2 (iVv c.coord)) else
      z (Fin.castAdd 2 (iVv j)) := by
  simp only [sigQ, Function.update_apply, iVv_inj, if_false]
  split_ifs <;> simp_all [sigNL_vv]

/-! ### Frozen sets and codes of points -/

open scoped Classical in
/-- The frozen coordinates of the fiber of `x`, as a finset. -/
noncomputable def frozenFS (D : TKVFModel hT hexp M) (X : Set (Fin N → M)) (x : Fin N → M) :
    Finset (Fin N) :=
  Finset.univ.filter fun i => i ∈ D.frozen X (D.lgv x)

theorem mem_frozenFS {X : Set (Fin N → M)} {x : Fin N → M} {i : Fin N} :
    i ∈ frozenFS D X x ↔ i ∈ D.frozen X (D.lgv x) := by
  simp [frozenFS]

theorem frozenFS_congr {X : Set (Fin N → M)} {x x' : Fin N → M} (h : D.lgv x = D.lgv x') :
    frozenFS D X x = frozenFS D X x' := by
  ext i; rw [mem_frozenFS, mem_frozenFS, h]

theorem codeF_congr (F : Finset (Fin N)) {x x' : Fin N → M} (h : D.lgv x = D.lgv x') :
    codeF D F x = codeF D F x' := by
  have : ∀ i, D.lg (x i) = D.lg (x' i) := fun i => congrFun h i
  simp only [codeF, this]

theorem codeF_mem_K (F : Finset (Fin N)) (x : Fin N → M) (k : Fin (N + N + N)) :
    codeF D F x k ∈ D.K := by
  refine code_cases (P := fun k => codeF D F x k ∈ D.K) (fun i => ?_) (fun i => ?_)
    (fun i => ?_) k
  · rw [codeF_ind]; split_ifs
    · exact D.K.one_mem
    · exact D.K.zero_mem
  · rw [codeF_ac]; exact D.toSignedValuedData.ac_mem_K _
  · rw [codeF_vv]
    rcases eq_or_ne (D.lg (x i)) 0 with h | h
    · rw [h, D.vv_zero]; exact D.K.zero_mem
    · exact D.vv_mem _ h

theorem tkFunV_codeF (hS : TKClosed D S) (F : Finset (Fin N)) : D.TKFunV S (codeF D F) := by
  refine tkFunV_of_coords fun k => ?_
  refine Fin.addCases (fun k => ?_) (fun i => ?_) k
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp only [codeF, Fin.append_left]
      by_cases hi : i ∈ F
      · simp only [hi, if_true]
        exact tkFun1_const (D := D) (α := Fin N) (one_mem_of_closed hS)
      · simp only [hi, if_false]
        exact tkFun1_const (D := D) (α := Fin N) (zero_mem_of_closed hS)
    · simp only [codeF, Fin.append_left, Fin.append_right]
      exact (tkFun1_var (D := D) (P := S) i).lg.ac
  · simp only [codeF, Fin.append_right]
    exact (tkFun1_var (D := D) (P := S) i).lg.vv

/-- The codes of the points of `A` (inside `X`) of degree `k`. -/
def codesOf (D : TKVFModel hT hexp M) (X A : Set (Fin N → M)) (k : ℕ) :
    Set (Fin (N + N + N) → M) :=
  {u | ∃ x ∈ X, x ∈ A ∧ (frozenFS D X x)ᶜ.card = k ∧ codeF D (frozenFS D X x) x = u}

theorem mem_patSet_iff {X : Set (Fin N → M)} {F : Finset (Fin N)} {x : Fin N → M} :
    x ∈ patSet (D := D) X F ↔ x ∈ X ∧ F = frozenFS D X x := by
  constructor
  · rintro ⟨hx, h⟩; exact ⟨hx, Finset.ext fun i => by rw [h i, mem_frozenFS]⟩
  · rintro ⟨hx, rfl⟩; exact ⟨hx, fun i => mem_frozenFS⟩

theorem codesOf_eq (X A : Set (Fin N → M)) (k : ℕ) : codesOf D X A k =
    ⋃ F ∈ Finset.univ.filter (fun F : Finset (Fin N) => Fᶜ.card = k),
      codeF D F '' (patSet (D := D) X F ∩ A) := by
  ext u
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_image,
    Set.mem_inter_iff, mem_patSet_iff, exists_prop]
  constructor
  · rintro ⟨x, hx, hxA, hk, rfl⟩; exact ⟨_, hk, x, ⟨⟨hx, rfl⟩, hxA⟩, rfl⟩
  · rintro ⟨F, hk, x, ⟨⟨hx, rfl⟩, hxA⟩, rfl⟩; exact ⟨x, hx, hxA, hk, rfl⟩

theorem tkDef_codesOf (hS : TKClosed D S) {X A : Set (Fin N → M)} (hX : D.TKDef S X)
    (hA : D.TKDef S A) (k : ℕ) : D.TKDef S (codesOf D X A k) := by
  let _ := D.toLTKStructure
  rw [codesOf_eq]
  refine Set.definable_biUnion_finset (fun F => ?_) _
  exact FirstOrder.Language.Calc.DefFun.image (tkFunV_codeF hS F) ((tkDef_patSet hX F).inter hA)

theorem codesOf_subK {X A : Set (Fin N → M)} {k : ℕ} {u : Fin (N + N + N) → M}
    (hu : u ∈ codesOf D X A k) (j : Fin (N + N + N)) : u j ∈ D.K := by
  obtain ⟨x, -, -, -, rfl⟩ := hu
  exact codeF_mem_K _ _ _

theorem pullbackPart_carrier (hS : TKClosed D S) {X : Set (Fin N → M)} (hX : D.TKDef S X)
    (k : ℕ) : (pullbackPart hS hX k).carrier = codesOf D X X k := by
  rw [codesOf_eq]
  show (⋃ F ∈ Finset.univ.filter (fun F : Finset (Fin N) => Fᶜ.card = k),
    codeF D F '' patSet (D := D) X F) = _
  refine Set.iUnion₂_congr fun F _ => ?_
  rw [Set.inter_eq_left.mpr fun x hx => hx.1]

/-! ### The codes of the image of a component -/

section Comp

variable {X : Set (Fin N → M)} {c : SComp M N}

open scoped Classical in
theorem _root_.PseudoExp.Section2.SignedValuedData.GeoComp.frozenFS_image (hc : D.GeoComp X c) (hpb : D.IsRVPullback X)
    {x : Fin N → M} (hx : x ∈ X) :
    frozenFS D (D.compFun c '' X) (D.compFun c x) =
      if x ∈ c.locus ∧ x c.coord - c.focus x = 0 then insert c.coord (frozenFS D X x)
      else frozenFS D X x := by
  ext j
  rw [mem_frozenFS, hc.frozen_image_eq hpb hx]
  split_ifs with h
  · rw [Finset.mem_insert, mem_frozenFS]
    constructor
    · rintro (h1 | ⟨rfl, -⟩)
      · exact Or.inr h1
      · exact Or.inl rfl
    · rintro (rfl | h1)
      · exact Or.inr ⟨rfl, h⟩
      · exact Or.inl h1
  · rw [mem_frozenFS]
    constructor
    · rintro (h1 | ⟨-, h2, h3⟩)
      · exact h1
      · exact absurd ⟨h2, h3⟩ h
    · exact Or.inl

theorem _root_.PseudoExp.Section2.SignedValuedData.GeoComp.code_image_of_not_mem (hc : D.GeoComp X c) (hpb : D.IsRVPullback X)
    {x : Fin N → M} (hx : x ∈ X) (hxl : x ∉ c.locus) :
    codeF D (frozenFS D (D.compFun c '' X) (D.compFun c x)) (D.compFun c x) =
      sigNL c (codeF D (frozenFS D X x) x) := by
  rw [hc.frozenFS_image hpb hx, if_neg fun h => hxl h.1]
  have hsi := hc.slot_ne
  refine code_ext (fun j => ?_) (fun j => ?_) (fun j => ?_)
  · rw [sigNL_ind, codeF_ind, codeF_ind]
  · rw [sigNL_ac, codeF_ac]
    split_ifs with hjs
    · subst hjs; rw [compFun_slot, D.lg_lg, codeF_ac]
    · rw [codeF_ac]
      by_cases hji : j = c.coord
      · subst hji; rw [compFun_coord_of_not_mem c hsi hxl]
      · rw [compFun_of_ne c x hji hjs]
  · rw [sigNL_vv, codeF_vv]
    split_ifs with hjs
    · subst hjs; rw [compFun_slot, D.lg_lg, codeF_vv]
    · rw [codeF_vv]
      by_cases hji : j = c.coord
      · subst hji; rw [compFun_coord_of_not_mem c hsi hxl]
      · rw [compFun_of_ne c x hji hjs]

theorem _root_.PseudoExp.Section2.SignedValuedData.GeoComp.code_image_of_zero (hc : D.GeoComp X c) (hpb : D.IsRVPullback X)
    {x : Fin N → M} (hx : x ∈ X) (hxl : x ∈ c.locus) (h0 : x c.coord - c.focus x = 0) :
    codeF D (frozenFS D (D.compFun c '' X) (D.compFun c x)) (D.compFun c x) =
      sig0 c (codeF D (frozenFS D X x) x) := by
  classical
  rw [hc.frozenFS_image hpb hx, if_pos ⟨hxl, h0⟩]
  have hsi := hc.slot_ne
  refine code_ext (fun j => ?_) (fun j => ?_) (fun j => ?_)
  · rw [sig0_ind, codeF_ind, codeF_ind]
    split_ifs <;> simp_all
  · rw [sig0_ac hsi, codeF_ac]
    by_cases hji : j = c.coord
    · subst hji
      rw [if_pos rfl, compFun_coord_of_mem c hsi hxl, h0, D.lg_zero, D.ac_zero]
    · rw [if_neg hji]
      split_ifs with hjs
      · subst hjs; rw [compFun_slot, D.lg_lg, codeF_ac]
      · rw [compFun_of_ne c x hji hjs, codeF_ac]
  · rw [sig0_vv hsi, codeF_vv]
    by_cases hji : j = c.coord
    · subst hji
      rw [if_pos rfl, compFun_coord_of_mem c hsi hxl, h0, D.lg_zero, D.vv_zero]
    · rw [if_neg hji]
      split_ifs with hjs
      · subst hjs; rw [compFun_slot, D.lg_lg, codeF_vv]
      · rw [compFun_of_ne c x hji hjs, codeF_vv]

theorem _root_.PseudoExp.Section2.SignedValuedData.GeoComp.code_image_of_ne (hc : D.GeoComp X c) (hpb : D.IsRVPullback X)
    {x : Fin N → M} (hx : x ∈ X) (hxl : x ∈ c.locus) (h0 : x c.coord - c.focus x ≠ 0)
    (z : Fin (N + N + N + 2) → M)
    (hz : (fun j => z (Fin.castAdd 2 j)) = codeF D (frozenFS D X x) x)
    (hz0 : z (Fin.natAdd (N + N + N) 0) = D.ac (x c.coord - c.focus x) / D.ac (x c.coord))
    (hz1 : z (Fin.natAdd (N + N + N) 1) = D.vv (x c.coord - c.focus x) / D.vv (x c.coord)) :
    codeF D (frozenFS D (D.compFun c '' X) (D.compFun c x)) (D.compFun c x) = sigQ c z := by
  rw [hc.frozenFS_image hpb hx, if_neg fun h => h0 h.2]
  have hsi := hc.slot_ne
  have hz' : ∀ j, z (Fin.castAdd 2 j) = codeF D (frozenFS D X x) x j := fun j => congrFun hz j
  have hx0 := hc.coord_ne_zero hxl (D.subset_rvHull X hx)
  refine code_ext (fun j => ?_) (fun j => ?_) (fun j => ?_)
  · rw [sigQ_ind, hz', codeF_ind, codeF_ind]
  · rw [sigQ_ac hsi, codeF_ac]
    by_cases hji : j = c.coord
    · subst hji
      rw [if_pos rfl, hz', hz0, codeF_ac, compFun_coord_of_mem c hsi hxl, D.ac_lg, D.ac_lg]
      field_simp [D.ac_ne_zero _ hx0]
    · rw [if_neg hji]
      split_ifs with hjs
      · subst hjs; rw [compFun_slot, D.lg_lg, hz', codeF_ac]
      · rw [compFun_of_ne c x hji hjs, hz', codeF_ac]
  · rw [sigQ_vv hsi, codeF_vv]
    by_cases hji : j = c.coord
    · subst hji
      rw [if_pos rfl, hz', hz1, codeF_vv, compFun_coord_of_mem c hsi hxl, D.vv_lg, D.vv_lg]
      field_simp [D.vv_ne_zero _ hx0]
    · rw [if_neg hji]
      split_ifs with hjs
      · subst hjs; rw [compFun_slot, D.lg_lg, hz', codeF_vv]
      · rw [compFun_of_ne c x hji hjs, hz', codeF_vv]

theorem _root_.PseudoExp.Section2.SignedValuedData.GeoComp.inQ_image (hc : D.GeoComp X c) {x : Fin N → M} (hx : x ∈ X)
    (hxl : x ∈ c.locus) (h0 : x c.coord - c.focus x ≠ 0) :
    D.InQ (D.ac (x c.coord - c.focus x) / D.ac (x c.coord))
      (D.vv (x c.coord - c.focus x) / D.vv (x c.coord)) := by
  have hx0 := hc.coord_ne_zero hxl (D.subset_rvHull X hx)
  have hfoc := hc.focus_mem x hxl (D.subset_rvHull X hx)
  have hlt := abs_vv_sub_focus_lt (D := D.toSignedValuedData) hx0 hfoc
  have hs : |D.vv (1 + (x c.coord - c.focus x) / x c.coord - 1)| < 1 := by
    rw [add_sub_cancel_left, D.vv_div hx0, abs_div]
    exact (div_lt_one (abs_pos.mpr (D.vv_ne_zero _ hx0))).mpr hlt
  have hs1 : 1 + (x c.coord - c.focus x) / x c.coord ≠ 1 := by
    intro h
    have : (x c.coord - c.focus x) / x c.coord = 0 := by linarith
    rcases div_eq_zero_iff.mp this with h' | h'
    · exact h0 h'
    · exact hx0 h'
  have := (split_forward (D := D.toSignedValuedData) hs hs1).2
  rw [add_sub_cancel_left] at this
  have hac : D.ac ((x c.coord - c.focus x) / x c.coord) =
      D.ac (x c.coord - c.focus x) / D.ac (x c.coord) := by
    rw [eq_div_iff (D.ac_ne_zero _ hx0), ← D.ac_mul, div_mul_cancel₀ _ hx0]
  rw [hac, D.vv_div hx0] at this
  exact this

theorem _root_.PseudoExp.Section2.SignedValuedData.GeoComp.exists_zero (hc : D.GeoComp X c) (hpb : D.IsRVPullback X) {x : Fin N → M}
    (hx : x ∈ X) (hxl : x ∈ c.locus) :
    ∃ x' ∈ X, x' ∈ c.locus ∧ D.lgv x' = D.lgv x ∧ x' c.coord - c.focus x' = 0 := by
  have hfoc := hc.focus_mem x hxl (D.subset_rvHull X hx)
  set x' := Function.update x c.coord (c.focus x)
  have hlv : D.lgv x' = D.lgv x := by
    funext k
    by_cases hk : k = c.coord
    · subst hk; simp [lgv, x', hfoc]
    · simp [lgv, x', Function.update_of_ne hk]
  have hx'X : x' ∈ X := hpb.hullPolydisc_subset hx ⟨hlv, fun k hk => by
    have hkc : k ≠ c.coord := fun h => hc.not_frozen x hxl (D.subset_rvHull X hx) (h ▸ hk)
    simp only [x', Function.update_of_ne hkc]
    exact hk x hx rfl⟩
  have hx'l : x' ∈ c.locus :=
    hc.mem_locus_of_lgv_eq hxl (D.subset_rvHull X hx) (D.subset_rvHull X hx'X) hlv
  have hf' : c.focus x' = c.focus x :=
    hc.focus_dep x' x (fun k hk _ => by simp [x', Function.update_of_ne hk])
      (congrFun hlv c.coord)
  refine ⟨x', hx'X, hx'l, hlv, ?_⟩
  rw [hf']; simp [x']

theorem _root_.PseudoExp.Section2.SignedValuedData.GeoComp.exists_q (hc : D.GeoComp X c) (hpb : D.IsRVPullback X) {x : Fin N → M}
    (hx : x ∈ X) (hxl : x ∈ c.locus) {a b : M} (hq : D.InQ a b) :
    ∃ x' ∈ X, x' ∈ c.locus ∧ D.lgv x' = D.lgv x ∧ x' c.coord - c.focus x' ≠ 0 ∧
      D.ac (x' c.coord - c.focus x') / D.ac (x' c.coord) = a ∧
      D.vv (x' c.coord - c.focus x') / D.vv (x' c.coord) = b := by
  have hfoc := hc.focus_mem x hxl (D.subset_rvHull X hx)
  have hx0 := hc.coord_ne_zero hxl (D.subset_rvHull X hx)
  have hq0 := qPt_ne_zero hq
  have hf0 : c.focus x ≠ 0 := by
    intro h0; rw [h0, D.lg_zero] at hfoc; exact hx0 (D.lg_eq_zero_iff.mp hfoc.symm)
  have he : |D.vv (x c.coord * D.qPt a b)| < |D.vv (c.focus x)| := by
    rw [D.vv_mul, vv_qPt hq, abs_mul, abs_vv_eq_of_lg_eq (D := D.toSignedValuedData) hfoc]
    have hb : |b| < 1 := by
      rcases hq.2.2 with ⟨-, hb, hb1⟩ | ⟨-, hb, hb1⟩
      · rw [abs_of_pos hb]; exact hb1
      · rw [abs_of_neg hb1]; linarith
    exact mul_lt_of_lt_one_right (abs_pos.mpr (D.vv_ne_zero _ hx0)) hb
  set x' := Function.update x c.coord (x c.coord * D.qPt a b + c.focus x)
  have hlg : D.lg (x' c.coord) = D.lg (x c.coord) := by
    simp only [x', Function.update_self]
    rw [(D.toSignedValuedData.lg_add_eq_iff hf0).mpr he, hfoc]
  have hlv : D.lgv x' = D.lgv x := by
    funext k
    by_cases hk : k = c.coord
    · subst hk; exact hlg
    · simp [lgv, x', Function.update_of_ne hk]
  have hx'X : x' ∈ X := hpb.hullPolydisc_subset hx ⟨hlv, fun k hk => by
    have hkc : k ≠ c.coord := fun h => hc.not_frozen x hxl (D.subset_rvHull X hx) (h ▸ hk)
    simp only [x', Function.update_of_ne hkc]
    exact hk x hx rfl⟩
  have hx'l : x' ∈ c.locus :=
    hc.mem_locus_of_lgv_eq hxl (D.subset_rvHull X hx) (D.subset_rvHull X hx'X) hlv
  have hf' : c.focus x' = c.focus x :=
    hc.focus_dep x' x (fun k hk _ => by simp [x', Function.update_of_ne hk]) hlg
  have hd : x' c.coord - c.focus x' = x c.coord * D.qPt a b := by
    rw [hf']; simp [x']
  have hac : D.ac (x' c.coord) = D.ac (x c.coord) := by
    rw [← D.ac_lg, hlg, D.ac_lg]
  have hvv : D.vv (x' c.coord) = D.vv (x c.coord) := by
    rw [← D.vv_lg, hlg, D.vv_lg]
  refine ⟨x', hx'X, hx'l, hlv, by rw [hd]; exact mul_ne_zero hx0 hq0, ?_, ?_⟩
  · rw [hd, D.ac_mul, ac_qPt hq, hac]; field_simp [D.ac_ne_zero _ hx0]
  · rw [hd, D.vv_mul, vv_qPt hq, hvv]; field_simp [D.vv_ne_zero _ hx0]

end Comp


/-! ### The decomposition of the codes of the image -/

/-- `C × Q` inside `K^{3N + 2}`. -/
def prodQ (H : D.Hyp4K S) (C : Set (Fin (N + N + N) → M)) : Set (Fin (N + N + N + 2) → M) :=
  {z | (fun j => z (Fin.castAdd 2 j)) ∈ C ∧
    (fun j => z (Fin.natAdd (N + N + N) j)) ∈ H.Q.carrier}

section Decomp

variable {X : Set (Fin N → M)} {c : SComp M N}

theorem codes_slot (hc : D.GeoComp X c) {A : Set (Fin N → M)} {k : ℕ}
    {u : Fin (N + N + N) → M} (hu : u ∈ codesOf D X A k) :
    u (iAc c.slot) = 0 ∧ u (iVv c.slot) = 0 := by
  obtain ⟨x, hx, -, -, rfl⟩ := hu
  rw [codeF_ac, codeF_vv, hc.slot_zero x hx, D.lg_zero, D.ac_zero, D.vv_zero]
  exact ⟨rfl, rfl⟩

theorem codes_locus (hc : D.GeoComp X c) {k : ℕ} {u : Fin (N + N + N) → M}
    (hu : u ∈ codesOf D X c.locus k) :
    u (iInd c.coord) = 0 ∧ u (iAc c.coord) ≠ 0 ∧ u (iVv c.coord) ≠ 0 := by
  obtain ⟨x, hx, hxl, -, rfl⟩ := hu
  have hx0 := hc.coord_ne_zero hxl (D.subset_rvHull X hx)
  have hi : c.coord ∉ frozenFS D X x := fun h =>
    hc.not_frozen x hxl (D.subset_rvHull X hx) (mem_frozenFS.mp h)
  rw [codeF_ind, codeF_ac, codeF_vv, D.ac_lg, D.vv_lg]
  exact ⟨by simp [hi], D.ac_ne_zero _ hx0, D.vv_ne_zero _ hx0⟩

theorem codes_locus_card (hc : D.GeoComp X c) {k : ℕ} {u : Fin (N + N + N) → M}
    (hu : u ∈ codesOf D X c.locus k) : 1 ≤ k ∧ k ≤ N := by
  obtain ⟨x, hx, hxl, rfl, -⟩ := hu
  have hi : c.coord ∉ frozenFS D X x := fun h =>
    hc.not_frozen x hxl (D.subset_rvHull X hx) (mem_frozenFS.mp h)
  refine ⟨Finset.card_pos.mpr ⟨_, Finset.mem_compl.mpr hi⟩, ?_⟩
  exact (Finset.card_le_univ _).trans (by simp)

theorem _root_.PseudoExp.Section2.SignedValuedData.GeoComp.codesOf_image (H : D.Hyp4K S) (hc : D.GeoComp X c) (hpb : D.IsRVPullback X)
    (k : ℕ) :
    codesOf D (D.compFun c '' X) (D.compFun c '' X) k =
      sigNL c '' codesOf D X c.locusᶜ k ∪ sigQ c '' prodQ H (codesOf D X c.locus k) ∪
        sig0 c '' codesOf D X c.locus (k + 1) := by
  classical
  ext u
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, -, hk, rfl⟩
    by_cases hxl : x ∈ c.locus
    · by_cases h0 : x c.coord - c.focus x = 0
      · right
        have hi : c.coord ∉ frozenFS D X x := fun h =>
          hc.not_frozen x hxl (D.subset_rvHull X hx) (mem_frozenFS.mp h)
        refine ⟨_, ⟨x, hx, hxl, ?_, rfl⟩, (hc.code_image_of_zero hpb hx hxl h0).symm⟩
        rw [hc.frozenFS_image hpb hx, if_pos ⟨hxl, h0⟩, Finset.compl_insert,
          Finset.card_erase_of_mem (Finset.mem_compl.mpr hi)] at hk
        have := Finset.card_pos.mpr ⟨_, Finset.mem_compl.mpr hi⟩
        omega
      · left; right
        refine ⟨Fin.append (codeF D (frozenFS D X x) x)
          ![D.ac (x c.coord - c.focus x) / D.ac (x c.coord),
            D.vv (x c.coord - c.focus x) / D.vv (x c.coord)], ⟨?_, ?_⟩, ?_⟩
        · simp only [Fin.append_left]
          refine ⟨x, hx, hxl, ?_, rfl⟩
          rwa [hc.frozenFS_image hpb hx, if_neg fun h => h0 h.2] at hk
        · simp only [Fin.append_right]
          rw [H.mem_Q_iff]
          simpa using hc.inQ_image hx hxl h0
        · exact (hc.code_image_of_ne hpb hx hxl h0 _ (funext fun j => Fin.append_left _ _ j)
            (Fin.append_right _ _ 0) (Fin.append_right _ _ 1)).symm
    · left; left
      refine ⟨_, ⟨x, hx, hxl, ?_, rfl⟩, (hc.code_image_of_not_mem hpb hx hxl).symm⟩
      rwa [hc.frozenFS_image hpb hx, if_neg fun h => hxl h.1] at hk
  · rintro ((⟨_, ⟨x, hx, hxl, hk, rfl⟩, rfl⟩ | ⟨z, ⟨⟨x, hx, hxl, hk, hz⟩, hq⟩, rfl⟩) |
      ⟨_, ⟨x, hx, hxl, hk, rfl⟩, rfl⟩)
    · refine ⟨_, ⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩, ?_, hc.code_image_of_not_mem hpb hx hxl⟩
      rwa [hc.frozenFS_image hpb hx, if_neg fun h => hxl h.1]
    · rw [H.mem_Q_iff] at hq
      obtain ⟨x', hx', hx'l, hlv, hd, ha, hb⟩ := hc.exists_q hpb hx hxl hq
      have hF : frozenFS D X x' = frozenFS D X x := frozenFS_congr hlv
      refine ⟨_, ⟨x', hx', rfl⟩, ⟨x', hx', rfl⟩, ?_,
        hc.code_image_of_ne hpb hx' hx'l hd z ?_ ha.symm hb.symm⟩
      · rw [hc.frozenFS_image hpb hx', if_neg fun h => hd h.2, hF]; exact hk
      · rw [← hz, hF, codeF_congr _ hlv]
    · obtain ⟨x', hx', hx'l, hlv, h0⟩ := hc.exists_zero hpb hx hxl
      have hF : frozenFS D X x' = frozenFS D X x := frozenFS_congr hlv
      have hi : c.coord ∉ frozenFS D X x' := fun h =>
        hc.not_frozen x' hx'l (D.subset_rvHull X hx') (mem_frozenFS.mp h)
      refine ⟨_, ⟨x', hx', rfl⟩, ⟨x', hx', rfl⟩, ?_, ?_⟩
      · rw [hc.frozenFS_image hpb hx', if_pos ⟨hx'l, h0⟩, Finset.compl_insert,
          Finset.card_erase_of_mem (Finset.mem_compl.mpr hi), hF, hk]
        rfl
      · rw [hc.code_image_of_zero hpb hx' hx'l h0, hF, codeF_congr _ hlv]

theorem _root_.PseudoExp.Section2.SignedValuedData.GeoComp.injOn_sigNL (hc : D.GeoComp X c) {A : Set (Fin N → M)} (k : ℕ) :
    Set.InjOn (sigNL c) (codesOf D X A k) := by
  intro u hu u' hu' e
  have hs := codes_slot hc hu
  have hs' := codes_slot hc hu'
  refine code_ext (fun j => ?_) (fun j => ?_) (fun j => ?_)
  · simpa using congrFun e (iInd j)
  · by_cases hjs : j = c.slot
    · subst hjs; rw [hs.1, hs'.1]
    · simpa [sigNL_ac, hjs] using congrFun e (iAc j)
  · by_cases hjs : j = c.slot
    · subst hjs; rw [hs.2, hs'.2]
    · simpa [sigNL_vv, hjs] using congrFun e (iVv j)

theorem _root_.PseudoExp.Section2.SignedValuedData.GeoComp.injOn_sig0 (hc : D.GeoComp X c) (k : ℕ) :
    Set.InjOn (sig0 c) (codesOf D X c.locus k) := by
  intro u hu u' hu' e
  have hsi := hc.slot_ne
  have hs := codes_slot hc hu
  have hs' := codes_slot hc hu'
  have hl := codes_locus hc hu
  have hl' := codes_locus hc hu'
  have eac := congrFun e (iAc c.slot)
  have evv := congrFun e (iVv c.slot)
  rw [sig0_ac hsi, sig0_ac hsi, if_neg hsi, if_pos rfl, if_neg hsi, if_pos rfl] at eac
  rw [sig0_vv hsi, sig0_vv hsi, if_neg hsi, if_pos rfl, if_neg hsi, if_pos rfl] at evv
  refine code_ext (fun j => ?_) (fun j => ?_) (fun j => ?_)
  · by_cases hji : j = c.coord
    · subst hji; rw [hl.1, hl'.1]
    · simpa [sig0_ind, hji] using congrFun e (iInd j)
  · by_cases hji : j = c.coord
    · subst hji; exact eac
    · by_cases hjs : j = c.slot
      · subst hjs; rw [hs.1, hs'.1]
      · simpa [sig0_ac hsi, hji, hjs] using congrFun e (iAc j)
  · by_cases hji : j = c.coord
    · subst hji; exact evv
    · by_cases hjs : j = c.slot
      · subst hjs; rw [hs.2, hs'.2]
      · simpa [sig0_vv hsi, hji, hjs] using congrFun e (iVv j)

theorem _root_.PseudoExp.Section2.SignedValuedData.GeoComp.injOn_sigQ (H : D.Hyp4K S) (hc : D.GeoComp X c) (k : ℕ) :
    Set.InjOn (sigQ c) (prodQ H (codesOf D X c.locus k)) := by
  intro z hz z' hz' e
  have hsi := hc.slot_ne
  have hs := codes_slot hc hz.1
  have hs' := codes_slot hc hz'.1
  have hl := codes_locus hc hz.1
  have eac := congrFun e (iAc c.slot)
  have evv := congrFun e (iVv c.slot)
  rw [sigQ_ac hsi, sigQ_ac hsi, if_neg hsi, if_pos rfl, if_neg hsi, if_pos rfl] at eac
  rw [sigQ_vv hsi, sigQ_vv hsi, if_neg hsi, if_pos rfl, if_neg hsi, if_pos rfl] at evv
  have hu : (fun j => z (Fin.castAdd 2 j)) = fun j => z' (Fin.castAdd 2 j) := by
    refine code_ext (fun j => ?_) (fun j => ?_) (fun j => ?_)
    · simpa [sigQ_ind] using congrFun e (iInd j)
    · by_cases hji : j = c.coord
      · subst hji; exact eac
      · by_cases hjs : j = c.slot
        · subst hjs; exact hs.1.trans hs'.1.symm
        · simpa [sigQ_ac hsi, hji, hjs] using congrFun e (iAc j)
    · by_cases hji : j = c.coord
      · subst hji; exact evv
      · by_cases hjs : j = c.slot
        · subst hjs; exact hs.2.trans hs'.2.symm
        · simpa [sigQ_vv hsi, hji, hjs] using congrFun e (iVv j)
  have e0 := congrFun e (iAc c.coord)
  have e1 := congrFun e (iVv c.coord)
  rw [sigQ_ac hsi, sigQ_ac hsi, if_pos rfl, if_pos rfl, eac] at e0
  rw [sigQ_vv hsi, sigQ_vv hsi, if_pos rfl, if_pos rfl, evv] at e1
  have hac : z' (Fin.castAdd 2 (iAc c.coord)) ≠ 0 := by
    rw [← eac]; exact hl.2.1
  have hvv : z' (Fin.castAdd 2 (iVv c.coord)) ≠ 0 := by
    rw [← evv]; exact hl.2.2
  funext m
  refine Fin.addCases (fun j => congrFun hu j) (fun j => ?_) m
  fin_cases j
  · exact mul_left_cancel₀ hac e0
  · exact mul_left_cancel₀ hvv e1

theorem _root_.PseudoExp.Section2.SignedValuedData.GeoComp.disjoint_codesOf (hc : D.GeoComp X c) (k : ℕ) :
    Disjoint (codesOf D X c.locus k) (codesOf D X c.locusᶜ k) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, hxl, -, rfl⟩ ⟨x', hx', hx'l, -, e⟩
  obtain ⟨-, hlv⟩ := codeF_inj e
  exact hx'l (hc.mem_locus_of_lgv_eq hxl (D.subset_rvHull X hx) (D.subset_rvHull X hx') hlv)

theorem codesOf_union {X : Set (Fin N → M)} (A : Set (Fin N → M)) (k : ℕ) :
    codesOf D X X k = codesOf D X A k ∪ codesOf D X Aᶜ k := by
  ext u
  constructor
  · rintro ⟨x, hx, -, hk, rfl⟩
    by_cases hxA : x ∈ A
    · exact Or.inl ⟨x, hx, hxA, hk, rfl⟩
    · exact Or.inr ⟨x, hx, hxA, hk, rfl⟩
  · rintro (⟨x, hx, -, hk, rfl⟩ | ⟨x, hx, -, hk, rfl⟩) <;> exact ⟨x, hx, hx, hk, rfl⟩

theorem _root_.PseudoExp.Section2.SignedValuedData.GeoComp.disjoint_NL_Q (H : D.Hyp4K S) (hc : D.GeoComp X c) (k : ℕ) :
    Disjoint (sigNL c '' codesOf D X c.locusᶜ k) (sigQ c '' prodQ H (codesOf D X c.locus k)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, -, rfl⟩ ⟨z, ⟨hz, hq⟩, e⟩
  have hsi := hc.slot_ne
  rw [H.mem_Q_iff] at hq
  have hl := codes_locus hc hz
  have e1 := congrFun e (iVv c.slot)
  have e2 := congrFun e (iVv c.coord)
  rw [sigQ_vv hsi, sigNL_vv, if_neg hsi, if_pos rfl, if_pos rfl] at e1
  rw [sigQ_vv hsi, sigNL_vv, if_pos rfl, if_neg hsi.symm, ← e1] at e2
  have : z (Fin.natAdd (N + N + N) 1) = 1 := by
    have h := hl.2.2
    exact (mul_eq_left₀ h).mp e2
  rcases hq.2.2 with ⟨-, -, h1⟩ | ⟨-, -, h1⟩
  · rw [this] at h1; exact lt_irrefl _ h1
  · rw [this] at h1; linarith

theorem _root_.PseudoExp.Section2.SignedValuedData.GeoComp.disjoint_NL_0 (hc : D.GeoComp X c) (k : ℕ) :
    Disjoint (sigNL c '' codesOf D X c.locusᶜ k) (sig0 c '' codesOf D X c.locus (k + 1)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, -, rfl⟩ ⟨u', hu', e⟩
  have hsi := hc.slot_ne
  have hl := codes_locus hc hu'
  have e1 := congrFun e (iVv c.slot)
  have e2 := congrFun e (iVv c.coord)
  rw [sig0_vv hsi, sigNL_vv, if_neg hsi, if_pos rfl, if_pos rfl] at e1
  rw [sig0_vv hsi, sigNL_vv, if_pos rfl, if_neg hsi.symm, ← e1] at e2
  exact hl.2.2 e2.symm

theorem _root_.PseudoExp.Section2.SignedValuedData.GeoComp.disjoint_Q_0 (H : D.Hyp4K S) (hc : D.GeoComp X c) (k : ℕ) :
    Disjoint (sigQ c '' prodQ H (codesOf D X c.locus k))
      (sig0 c '' codesOf D X c.locus (k + 1)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, ⟨hz, hq⟩, rfl⟩ ⟨u', -, e⟩
  have hsi := hc.slot_ne
  rw [H.mem_Q_iff] at hq
  have hl := codes_locus hc hz
  have e2 := congrFun e (iVv c.coord)
  rw [sigQ_vv hsi, sig0_vv hsi, if_pos rfl, if_pos rfl] at e2
  exact mul_ne_zero hl.2.2 (hq.ne_zero.2) e2.symm

end Decomp


/-! ### Classes -/

theorem Hyp4K.coeff_gcls_pullbackG (H : D.Hyp4K S) {X : Set (Fin N → M)} (hX : D.TKDef S X)
    {k : ℕ} (hk : k ≤ N) :
    (H.gcls (pullbackG H.closed hX)).coeff k = H.vdd.cls (D.toK (codesOf D X X k)) := by
  rw [H.coeff_gcls, Hyp4K.cvN, dif_pos (by omega : k < N + 1)]
  show H.vdd.cls (D.toK (pullbackPart H.closed hX k).carrier) = _
  rw [pullbackPart_carrier]
  rfl

theorem Hyp4K.coeff_gcls_pullbackG_of_lt (H : D.Hyp4K S) {X : Set (Fin N → M)}
    (hX : D.TKDef S X) {k : ℕ} (hk : N < k) : (H.gcls (pullbackG H.closed hX)).coeff k = 0 := by
  rw [H.coeff_gcls, Hyp4K.cvN, dif_neg (by omega)]

theorem Hyp4K.gcls_pullbackG_congr (H : D.Hyp4K S) {X Y : Set (Fin N → M)} (h : X = Y)
    (hX : D.TKDef S X) (hY : D.TKDef S Y) :
    H.gcls (pullbackG H.closed hX) = H.gcls (pullbackG H.closed hY) := by
  subst h; rfl

/-- **Lemma 4.14 for one component.** If `c` is valid on the `S`-definable `RV`-pullback `X`, the
class of the graded `lg`-data of `c(X)` is obtained from that of `X` by blowups. -/
theorem Hyp4K.cbstar_comp (H : D.Hyp4K S) {X : Set (Fin N → M)} (hX : D.TKDef S X)
    (hpb : D.IsRVPullback X) {c : SComp M N} (hc : D.IsComp S X c)
    (hY : D.TKDef S (D.compFun c '' X)) :
    CBStar (H.gcls (pullbackG H.closed hX)) (H.gcls (pullbackG H.closed hY)) := by
  have hg := hc.toGeoComp
  have hS := H.closed
  have hL := hc.def_locus
  have hLc : D.TKDef S c.locusᶜ := hL.compl
  have dC : ∀ k, D.TKDef S (codesOf D X c.locus k) := fun k => tkDef_codesOf hS hX hL k
  have dA : ∀ k, D.TKDef S (codesOf D X c.locusᶜ k) := fun k => tkDef_codesOf hS hX hLc k
  let CO : ℕ → D.KObj S := fun k =>
    ⟨N + N + N, codesOf D X c.locus k, dC k, fun u hu => codesOf_subK hu⟩
  have dP : ∀ k, D.TKDef S (prodQ H (codesOf D X c.locus k)) := fun k => ((CO k).prod H.Q).tkDef
  have kP : ∀ k, ∀ z ∈ prodQ H (codesOf D X c.locus k), ∀ j, z j ∈ D.K :=
    fun k => ((CO k).prod H.Q).subK
  have d1 : ∀ k, D.TKDef S (sigNL c '' codesOf D X c.locusᶜ k) :=
    fun k => tkDef_image (dA k) (tkFunV_sigNL c)
  have d2 : ∀ k, D.TKDef S (sigQ c '' prodQ H (codesOf D X c.locus k)) :=
    fun k => tkDef_image (dP k) (tkFunV_sigQ c)
  have d3 : ∀ k, D.TKDef S (sig0 c '' codesOf D X c.locus (k + 1)) :=
    fun k => tkDef_image (dC _) (tkFunV_sig0 hS c)
  have e := hg.codesOf_image H hpb
  refine cbstar_of_coeffs N (fun k => H.vdd.cls (D.toK (codesOf D X c.locusᶜ k)))
    (fun k => H.vdd.cls (D.toK (codesOf D X c.locus k))) ?_ ?_ ?_ ?_ ?_ ?_
  · have : codesOf D X c.locus 0 = ∅ := by
      ext u
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hu; have := (codes_locus_card hg hu).1; omega
    simp only [this]; exact H.cls_empty _
  · have : codesOf D X c.locus (N + 1) = ∅ := by
      ext u
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hu; have := (codes_locus_card hg hu).2; omega
    simp only [this]; exact H.cls_empty _
  · intro k hk
    rw [H.coeff_gcls_pullbackG hX hk, codesOf_union c.locus k]
    exact H.cls_union (dC k) (dA k) (hg.disjoint_codesOf k)
  · intro k hk
    have kY : ∀ u ∈ codesOf D (D.compFun c '' X) (D.compFun c '' X) k, ∀ j, u j ∈ D.K :=
      fun u hu => codesOf_subK hu
    have k1 : ∀ u ∈ sigNL c '' codesOf D X c.locusᶜ k, ∀ j, u j ∈ D.K :=
      fun u hu => kY u (by rw [e k]; exact Or.inl (Or.inl hu))
    have k2 : ∀ u ∈ sigQ c '' prodQ H (codesOf D X c.locus k), ∀ j, u j ∈ D.K :=
      fun u hu => kY u (by rw [e k]; exact Or.inl (Or.inr hu))
    have k3 : ∀ u ∈ sig0 c '' codesOf D X c.locus (k + 1), ∀ j, u j ∈ D.K :=
      fun u hu => kY u (by rw [e k]; exact Or.inr hu)
    rw [H.coeff_gcls_pullbackG hY hk, e k,
      H.cls_union ((d1 k).union (d2 k)) (d3 k)
        (Set.disjoint_union_left.mpr ⟨hg.disjoint_NL_0 k, hg.disjoint_Q_0 H k⟩),
      H.cls_union (d1 k) (d2 k) (hg.disjoint_NL_Q H k),
      ← H.cls_eq_of_bijOn (dA k) (d1 k) (fun u hu => codesOf_subK hu) k1 (sigNL c)
        (tkFunV_sigNL c) (hg.injOn_sigNL k).bijOn_image,
      ← H.cls_eq_of_bijOn (dP k) (d2 k) (kP k) k2 (sigQ c) (tkFunV_sigQ c)
        (hg.injOn_sigQ H k).bijOn_image,
      ← H.cls_eq_of_bijOn (dC _) (d3 k) (fun u hu => codesOf_subK hu) k3 (sig0 c)
        (tkFunV_sig0 hS c) (hg.injOn_sig0 (k + 1)).bijOn_image]
    have : H.vdd.cls (D.toK (prodQ H (codesOf D X c.locus k))) = H.kcls ((CO k).prod H.Q) := rfl
    rw [this, H.kcls_prod, H.kcls_Q]
    rfl
  · intro k hk; exact H.coeff_gcls_pullbackG_of_lt hX hk
  · intro k hk; exact H.coeff_gcls_pullbackG_of_lt hY hk

/-- **Lemma 4.14, for `RV`-pullbacks.** A special bijection (a valid chain) on an `S`-definable
`RV`-pullback `X` changes the class of the graded `lg`-data by blowups. -/
theorem Hyp4K.cbstar_chain (H : D.Hyp4K S) : ∀ (cs : List (SComp M N)) {X : Set (Fin N → M)}
    (hX : D.TKDef S X) (_ : D.IsRVPullback X) (_ : D.Valid S X cs)
    (hY : D.TKDef S (D.chainFun cs '' X)),
    CBStar (H.gcls (pullbackG H.closed hX)) (H.gcls (pullbackG H.closed hY))
  | [], X, hX, _, _, hY => by
    rw [H.gcls_pullbackG_congr (image_chainFun_nil X) hY hX]
    exact Relation.ReflTransGen.refl
  | c :: cs, X, hX, hpb, hv, hY => by
    have hc : D.IsComp S X c := hv.1
    have hX₁ : D.TKDef S (D.compFun c '' X) :=
      tkDef_image hX (tkFunV_compFun hc.def_locus hc.tkFun1_focus)
    have hpb₁ := hc.toGeoComp.isRVPullback_image hpb
    have e : D.chainFun (c :: cs) '' X = D.chainFun cs '' (D.compFun c '' X) := by
      rw [Set.image_image]; rfl
    have hY₁ : D.TKDef S (D.chainFun cs '' (D.compFun c '' X)) := e ▸ hY
    rw [H.gcls_pullbackG_congr e hY hY₁]
    exact (H.cbstar_comp hX hpb hc hX₁).trans (H.cbstar_chain cs hX₁ hpb₁ hv.2 hY₁)

/-- The invariant `τ(X) = [pullbackG X] ∈ 𝒪 ⌞ 𝒪` does not change under special bijections. -/
theorem Hyp4K.toDE2_chain (H : D.Hyp4K S) (cs : List (SComp M N)) {X : Set (Fin N → M)}
    (hX : D.TKDef S X) (hpb : D.IsRVPullback X) (hv : D.Valid S X cs)
    (hY : D.TKDef S (D.chainFun cs '' X)) :
    toDE2 (H.gcls (pullbackG H.closed hY)) = toDE2 (H.gcls (pullbackG H.closed hX)) :=
  toDE2_CBStar (H.cbstar_chain cs hX hpb hv hY)

end TKVFModel

end PseudoExp.Section2
