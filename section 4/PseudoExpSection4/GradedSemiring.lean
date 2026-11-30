module

public import PseudoExpSection4.Theorem426

/-!
# The Grothendieck semiring `gsk Λ[*]` (Definition 4.3, Remark 4.12)

`Λ[*] = ∐_n Λ[n]`. An object is an object `U = ∐_{i ≤ n} U_i` of some `Λ[≤ n]`; padding `U` with
empty parts above `n` gives the same object of `Λ[*]`. The operations of `Λ[*]` are degreewise:
the disjoint union `(U ⊔ V)_i = U_i ⊔ V_i` and the product `(U × V)_k = ∐_{i + j = k} U_i × V_j`.

* `GObj.partE`, `GObj.pad`: the degree-`i` part (empty above `n`), and `U ∈ Λ[≤ n]` as an object
  of `Λ[≤ m]`; `Hyp4K.gcls_pad`: for `n ≤ m` padding does not change the class.
* `Hyp4K.gsum`, `Hyp4K.gprod`, `GObj.zero`, `GObj.one`: the graded disjoint union and product, the
  empty object and the point in degree `0`. `Hyp4K.gcls_gsum`, `Hyp4K.gcls_gprod`,
  `Hyp4K.gcls_zero`, `Hyp4K.gcls_one`: `gcls` turns them into the operations of `𝒪[X]` (from
  `kcls_sum`, `kcls_prod`, `kcls_sigma`). `Hyp4K.gsumN`: the disjoint union within `Λ[≤ n]`.
* `LamObj`, `LamObj.Iso`: objects of `Λ[*]` and isomorphism (degreewise, after padding to a common
  degree); `Hyp4K.lamIso_iff`: isomorphic iff the same class in `𝒪[X]`.
* `GLam H`: **`gsk Λ[*]`**, the isomorphism classes, with the operations induced by `gsum` and
  `gprod`. `GLam.equiv`: **`gsk Λ[*] ≅ 𝒪[X]` as semirings** (the sentence after Definition 4.3).
* `Hyp4K.isp_equivalence`, `Hyp4K.isp_gsumN`: **Remark 4.12**: `isp[n]` is an equivalence on
  `Λ[≤ n]` compatible with the disjoint union, so a semigroup congruence.
* `Hyp4K.LamIsp`, `Hyp4K.ispLam`: **Remark 4.12**: `isp[*]` is a semiring congruence on
  `gsk Λ[*]`. `Hyp4K.ispLam_eq`: it corresponds to `ispCon = ker toDE2` under `GLam.equiv`.
  `Hyp4K.ispLamQuotEquiv`: `gsk Λ[*] / isp ≅ 𝒪 ⌞ 𝒪`.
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

variable {D : TKVFModel hT hexp M} {S : Set M}

/-! ### Padding -/

/-- The degree-`i` part of `U ∈ Λ[≤ n]`, empty above `n`. -/
def GObj.partE {n : ℕ} (U : D.GObj S n) (i : ℕ) : D.KObj S :=
  if h : i < n + 1 then U.part ⟨i, h⟩ else KObj.empty D S 0

theorem Hyp4K.cvN_mk (H : D.Hyp4K S) {n : ℕ} (F : Fin (n + 1) → D.KObj S) (i : ℕ) :
    H.cvN (⟨F⟩ : D.GObj S n) i = if h : i < n + 1 then H.kcls (F ⟨i, h⟩) else 0 := rfl

theorem Hyp4K.cvN_eq_zero (H : D.Hyp4K S) {n : ℕ} (U : D.GObj S n) {i : ℕ} (hi : n < i) :
    H.cvN U i = 0 := by
  unfold Hyp4K.cvN
  split_ifs with h
  · omega
  · rfl

theorem Hyp4K.kcls_partE (H : D.Hyp4K S) {n : ℕ} (U : D.GObj S n) (i : ℕ) :
    H.kcls (U.partE i) = H.cvN U i := by
  unfold GObj.partE Hyp4K.cvN
  split_ifs
  · rfl
  · exact H.kcls_empty 0

/-- `U ∈ Λ[≤ n]` as an object of `Λ[≤ m]`: the same parts, padded with empty parts (and cut off
above `m`; for `n ≤ m` nothing is cut off, `Hyp4K.gcls_pad`). -/
def GObj.pad {n : ℕ} (U : D.GObj S n) (m : ℕ) : D.GObj S m := ⟨fun i => U.partE i⟩

/-- Padding does not change the class. -/
theorem Hyp4K.gcls_pad (H : D.Hyp4K S) {n : ℕ} (U : D.GObj S n) {m : ℕ} (h : n ≤ m) :
    H.gcls (U.pad m) = H.gcls U := by
  ext i
  rw [H.coeff_gcls, H.coeff_gcls, GObj.pad, H.cvN_mk]
  split_ifs with hi
  · exact H.kcls_partE U i
  · exact (H.cvN_eq_zero U (by omega)).symm

/-! ### The graded operations -/

/-- The empty object of `Λ[*]`, in degree `0`. -/
def GObj.zero : D.GObj S 0 := ⟨fun _ => KObj.empty D S 0⟩

/-- The point in degree `0`, the unit of `Λ[*]`. -/
def GObj.one : D.GObj S 0 := ⟨fun _ => KObj.point D S⟩

theorem Hyp4K.gcls_zero (H : D.Hyp4K S) : H.gcls (GObj.zero (D := D) (S := S)) = 0 := by
  ext i
  rw [H.coeff_gcls, coeff_zero, GObj.zero, H.cvN_mk]
  split_ifs
  · exact H.kcls_empty 0
  · rfl

theorem Hyp4K.gcls_one (H : D.Hyp4K S) : H.gcls (GObj.one (D := D) (S := S)) = 1 := by
  ext i
  rw [H.coeff_gcls, GObj.one, H.cvN_mk]
  rw [coeff_one]
  split_ifs with h1 h2 h2
  · exact H.kcls_point
  · omega
  · omega
  · rfl

/-- The graded disjoint union `(U ⊔ V)_i = U_i ⊔ V_i`, in `Λ[≤ max n m]`. -/
def Hyp4K.gsum (H : D.Hyp4K S) {n m : ℕ} (U : D.GObj S n) (V : D.GObj S m) :
    D.GObj S (max n m) :=
  ⟨fun i => H.sum (U.partE i) (V.partE i)⟩

theorem Hyp4K.gcls_gsum (H : D.Hyp4K S) {n m : ℕ} (U : D.GObj S n) (V : D.GObj S m) :
    H.gcls (H.gsum U V) = H.gcls U + H.gcls V := by
  ext i
  rw [coeff_add, H.coeff_gcls, H.coeff_gcls, H.coeff_gcls, Hyp4K.gsum, H.cvN_mk]
  split_ifs with hi
  · rw [H.kcls_sum, H.kcls_partE, H.kcls_partE]
  · rw [H.cvN_eq_zero U (by omega), H.cvN_eq_zero V (by omega), add_zero]

/-- The disjoint union within `Λ[≤ n]`: `(U ⊔ V)_i = U_i ⊔ V_i`. -/
def Hyp4K.gsumN (H : D.Hyp4K S) {n : ℕ} (U V : D.GObj S n) : D.GObj S n :=
  ⟨fun i => H.sum (U.part i) (V.part i)⟩

theorem Hyp4K.gcls_gsumN (H : D.Hyp4K S) {n : ℕ} (U V : D.GObj S n) :
    H.gcls (H.gsumN U V) = H.gcls U + H.gcls V := by
  ext i
  rw [coeff_add, H.coeff_gcls, H.coeff_gcls, H.coeff_gcls, Hyp4K.gsumN, H.cvN_mk]
  unfold Hyp4K.cvN
  split_ifs with hi
  · exact H.kcls_sum _ _
  · rw [add_zero]

/-- The graded product `(U × V)_k = ∐_{i + j = k} U_i × V_j`, in `Λ[≤ n + m]`. -/
def Hyp4K.gprod (H : D.Hyp4K S) {n m : ℕ} (U : D.GObj S n) (V : D.GObj S m) :
    D.GObj S (n + m) :=
  ⟨fun k => KObj.sigma H.closed fun i : Fin (k.val + 1) =>
    (U.partE i).prod (V.partE (k.val - i))⟩

theorem Hyp4K.gcls_gprod (H : D.Hyp4K S) {n m : ℕ} (U : D.GObj S n) (V : D.GObj S m) :
    H.gcls (H.gprod U V) = H.gcls U * H.gcls V := by
  ext k
  rw [H.coeff_gcls, Hyp4K.gprod, H.cvN_mk]
  split_ifs with hk
  · rw [H.kcls_sigma, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [H.kcls_prod, H.kcls_partE, H.kcls_partE, H.coeff_gcls, H.coeff_gcls]
  · refine (coeff_eq_zero_of_natDegree_lt ?_).symm
    have h1 := H.natDegree_gcls_le U
    have h2 := H.natDegree_gcls_le V
    have h3 := natDegree_mul_le (p := H.gcls U) (q := H.gcls V)
    omega

/-! ### Objects of `Λ[*]` -/

variable (D S) in
/-- An object of `Λ[*] = ∐_n Λ[n]`: an object of some `Λ[≤ n]`. -/
abbrev LamObj : Type u := Σ n : ℕ, D.GObj S n

/-- Isomorphism in `Λ[*]`: degreewise, after padding to a common degree. -/
def LamObj.Iso (U V : D.LamObj S) : Prop :=
  (U.2.pad (max U.1 V.1)).Iso (V.2.pad (max U.1 V.1))

/-- Two objects of `Λ[*]` are isomorphic iff they have the same class in `𝒪[X]`. -/
theorem Hyp4K.lamIso_iff (H : D.Hyp4K S) (U V : D.LamObj S) :
    U.Iso V ↔ H.gcls U.2 = H.gcls V.2 := by
  rw [LamObj.Iso, H.giso_iff, H.gcls_pad _ (le_max_left _ _), H.gcls_pad _ (le_max_right _ _)]

/-- Isomorphism of objects of `Λ[*]`, as a setoid. -/
def Hyp4K.lamSetoid (H : D.Hyp4K S) : Setoid (D.LamObj S) where
  r := LamObj.Iso
  iseqv := ⟨fun U => (H.lamIso_iff U U).mpr rfl,
    fun h => (H.lamIso_iff _ _).mpr ((H.lamIso_iff _ _).mp h).symm,
    fun h h' => (H.lamIso_iff _ _).mpr (((H.lamIso_iff _ _).mp h).trans
      ((H.lamIso_iff _ _).mp h'))⟩

/-- **`gsk Λ[*]`**: the isomorphism classes of objects of `Λ[*]`. -/
abbrev GLam (H : D.Hyp4K S) : Type u := Quotient H.lamSetoid

namespace GLam

variable (H : D.Hyp4K S)

/-- The class in `𝒪[X]` of an element of `gsk Λ[*]`. -/
noncomputable def cls : GLam H → DimEuler[X] :=
  Quotient.lift (fun U => H.gcls U.2) fun U V h => (H.lamIso_iff U V).mp h

theorem cls_mk (U : D.LamObj S) : cls H ⟦U⟧ = H.gcls U.2 := rfl

theorem cls_injective : Function.Injective (cls H) := by
  intro x y h
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact Quotient.sound ((H.lamIso_iff _ _).mpr h)

theorem cls_surjective : Function.Surjective (cls H) := fun p =>
  ⟨⟦⟨p.natDegree, H.gobjOf p p.natDegree⟩⟧, H.gcls_gobjOf le_rfl⟩

/-- The zero of `gsk Λ[*]`: the class of the empty object. -/
instance : Zero (GLam H) := ⟨⟦⟨0, GObj.zero⟩⟧⟩

/-- The unit of `gsk Λ[*]`: the class of the point in degree `0`. -/
instance : One (GLam H) := ⟨⟦⟨0, GObj.one⟩⟧⟩

/-- The sum of `gsk Λ[*]`: the graded disjoint union. -/
instance : Add (GLam H) :=
  ⟨Quotient.map₂ (fun U V => ⟨_, H.gsum U.2 V.2⟩) fun U U' hU V V' hV =>
    (H.lamIso_iff _ _).mpr (by
      rw [H.gcls_gsum, H.gcls_gsum, (H.lamIso_iff _ _).mp hU, (H.lamIso_iff _ _).mp hV])⟩

/-- The product of `gsk Λ[*]`: the graded product. -/
instance : Mul (GLam H) :=
  ⟨Quotient.map₂ (fun U V => ⟨_, H.gprod U.2 V.2⟩) fun U U' hU V V' hV =>
    (H.lamIso_iff _ _).mpr (by
      rw [H.gcls_gprod, H.gcls_gprod, (H.lamIso_iff _ _).mp hU, (H.lamIso_iff _ _).mp hV])⟩

/-- Multiples in `gsk Λ[*]`: iterated sums. -/
instance : SMul ℕ (GLam H) := ⟨nsmulRec⟩

/-- Powers in `gsk Λ[*]`: iterated products. -/
instance : Pow (GLam H) ℕ := ⟨fun x n => npowRec n x⟩

/-- The natural numbers in `gsk Λ[*]`. -/
instance : NatCast (GLam H) := ⟨Nat.unaryCast⟩

theorem mk_zero : (0 : GLam H) = ⟦⟨0, GObj.zero⟩⟧ := rfl

theorem mk_one : (1 : GLam H) = ⟦⟨0, GObj.one⟩⟧ := rfl

theorem mk_add (U V : D.LamObj S) : (⟦U⟧ + ⟦V⟧ : GLam H) = ⟦⟨_, H.gsum U.2 V.2⟩⟧ := rfl

theorem mk_mul (U V : D.LamObj S) : (⟦U⟧ * ⟦V⟧ : GLam H) = ⟦⟨_, H.gprod U.2 V.2⟩⟧ := rfl

theorem cls_zero : cls H 0 = 0 := H.gcls_zero

theorem cls_one : cls H 1 = 1 := H.gcls_one

theorem cls_add (x y : GLam H) : cls H (x + y) = cls H x + cls H y := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact H.gcls_gsum _ _

theorem cls_mul (x y : GLam H) : cls H (x * y) = cls H x * cls H y := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact H.gcls_gprod _ _

theorem cls_nsmul (n : ℕ) (x : GLam H) : cls H (n • x) = n • cls H x := by
  induction n with
  | zero => show cls H 0 = _; rw [zero_nsmul]; exact cls_zero H
  | succ n ih => show cls H (n • x + x) = _; rw [cls_add, ih, succ_nsmul]

theorem cls_npow (x : GLam H) (n : ℕ) : cls H (x ^ n) = cls H x ^ n := by
  induction n with
  | zero => show cls H 1 = _; rw [pow_zero]; exact cls_one H
  | succ n ih => show cls H (x ^ n * x) = _; rw [cls_mul, ih, pow_succ]

theorem cls_natCast (n : ℕ) : cls H n = n := by
  induction n with
  | zero => show cls H 0 = _; rw [Nat.cast_zero]; exact cls_zero H
  | succ n ih => show cls H ((n : GLam H) + 1) = _; rw [cls_add, ih, cls_one, Nat.cast_succ]

/-- `gsk Λ[*]`, with the graded disjoint union and the graded product, is a commutative semiring:
`cls` is injective and preserves the operations. -/
noncomputable instance : CommSemiring (GLam H) :=
  Function.Injective.commSemiring (cls H) (cls_injective H) (cls_zero H) (cls_one H) (cls_add H)
    (cls_mul H) (cls_nsmul H) (cls_npow H) (cls_natCast H)

/-- **`gsk Λ[*] ≅ 𝒪[X]`** (the sentence after Definition 4.3), an isomorphism of semirings: the
class of `U` goes to the polynomial with coefficients `[U_i]`. -/
noncomputable def equiv : GLam H ≃+* DimEuler[X] :=
  { Equiv.ofBijective (cls H) ⟨cls_injective H, cls_surjective H⟩ with
    map_add' := cls_add H
    map_mul' := cls_mul H }

theorem equiv_mk (U : D.LamObj S) : equiv H ⟦U⟧ = H.gcls U.2 := rfl

theorem equiv_apply (x : GLam H) : equiv H x = cls H x := rfl

end GLam

/-! ### `isp[n]` and `isp[*]` (Remark 4.12) -/

/-- `isp[n]` is an equivalence relation on `Λ[≤ n]`. -/
theorem Hyp4K.isp_equivalence (H : D.Hyp4K S) (n : ℕ) :
    Equivalence (H.Isp (n := n)) :=
  ⟨fun U => (H.isp_iff U U).mpr rfl,
    fun h => (H.isp_iff _ _).mpr ((H.isp_iff _ _).mp h).symm,
    fun h h' => (H.isp_iff _ _).mpr (((H.isp_iff _ _).mp h).trans ((H.isp_iff _ _).mp h'))⟩

/-- **Remark 4.12**: `isp[n]` is compatible with the disjoint union of `Λ[≤ n]`, so it is a
semigroup congruence. -/
theorem Hyp4K.isp_gsumN (H : D.Hyp4K S) {n : ℕ} {U U' V V' : D.GObj S n} (h : H.Isp U V)
    (h' : H.Isp U' V') : H.Isp (H.gsumN U U') (H.gsumN V V') := by
  rw [H.isp_iff] at h h' ⊢
  rw [H.gcls_gsumN, H.gcls_gsumN, map_add, map_add, h, h']

/-- `isp[*]` on objects of `Λ[*]`: isomorphic blowups, after padding to a common degree
(Definition 4.11). -/
def Hyp4K.LamIsp (H : D.Hyp4K S) (U V : D.LamObj S) : Prop :=
  H.Isp (U.2.pad (max U.1 V.1)) (V.2.pad (max U.1 V.1))

/-- **Remark 4.12** for `Λ[*]`: `(U, V) ∈ isp[*]` iff `U`, `V` have the same class in `𝒪 ⌞ 𝒪`. -/
theorem Hyp4K.lamIsp_iff (H : D.Hyp4K S) (U V : D.LamObj S) :
    H.LamIsp U V ↔ toDE2 (H.gcls U.2) = toDE2 (H.gcls V.2) := by
  rw [Hyp4K.LamIsp, H.isp_iff, H.gcls_pad _ (le_max_left _ _), H.gcls_pad _ (le_max_right _ _)]

/-- `isp[*]` on `gsk Λ[*]`: by Lemma 4.10 it depends only on the isomorphism classes. -/
def Hyp4K.ispRel (H : D.Hyp4K S) : GLam H → GLam H → Prop :=
  Quotient.lift₂ H.LamIsp fun U V U' V' hU hV => propext (by
    rw [H.lamIsp_iff, H.lamIsp_iff, (H.lamIso_iff _ _).mp hU, (H.lamIso_iff _ _).mp hV])

theorem Hyp4K.ispRel_mk (H : D.Hyp4K S) (U V : D.LamObj S) :
    H.ispRel ⟦U⟧ ⟦V⟧ ↔ H.LamIsp U V := Iff.rfl

theorem Hyp4K.ispRel_iff (H : D.Hyp4K S) (x y : GLam H) :
    H.ispRel x y ↔ toDE2 (GLam.cls H x) = toDE2 (GLam.cls H y) :=
  Quotient.inductionOn₂ x y fun U V => H.lamIsp_iff U V

/-- **Remark 4.12**: `isp[*]` is a semiring congruence on `gsk Λ[*]`. -/
def Hyp4K.ispLam (H : D.Hyp4K S) : RingCon (GLam H) where
  r := H.ispRel
  iseqv := ⟨fun x => (H.ispRel_iff x x).mpr rfl,
    fun h => (H.ispRel_iff _ _).mpr ((H.ispRel_iff _ _).mp h).symm,
    fun h h' => (H.ispRel_iff _ _).mpr (((H.ispRel_iff _ _).mp h).trans
      ((H.ispRel_iff _ _).mp h'))⟩
  mul' h h' := (H.ispRel_iff _ _).mpr (by
    rw [GLam.cls_mul, GLam.cls_mul, map_mul, map_mul, (H.ispRel_iff _ _).mp h,
      (H.ispRel_iff _ _).mp h'])
  add' h h' := (H.ispRel_iff _ _).mpr (by
    rw [GLam.cls_add, GLam.cls_add, map_add, map_add, (H.ispRel_iff _ _).mp h,
      (H.ispRel_iff _ _).mp h'])

theorem Hyp4K.ispLam_mk (H : D.Hyp4K S) (U V : D.LamObj S) :
    H.ispLam ⟦U⟧ ⟦V⟧ ↔ H.LamIsp U V := Iff.rfl

/-- Under `gsk Λ[*] ≅ 𝒪[X]`, `isp[*]` is the kernel `ispCon` of `toDE2`. -/
theorem Hyp4K.ispLam_eq (H : D.Hyp4K S) : H.ispLam = ispCon.comap (GLam.equiv H) := by
  refine RingCon.ext fun x y => ?_
  rw [RingCon.comap_rel]
  exact (H.ispRel_iff x y).trans (RingCon.ker_apply toDE2).symm

/-- **Remark 4.12**: `gsk Λ[*] / isp ≅ 𝒪 ⌞ 𝒪`. -/
noncomputable def Hyp4K.ispLamQuotEquiv (H : D.Hyp4K S) : H.ispLam.Quotient ≃+* DimEuler2 :=
  (RingCon.congr (GLam.equiv H) H.ispLam_eq).trans ispQuotEquiv

theorem Hyp4K.ispLamQuotEquiv_mk (H : D.Hyp4K S) (U : D.LamObj S) :
    H.ispLamQuotEquiv ((⟦U⟧ : GLam H) : H.ispLam.Quotient) = toDE2 (H.gcls U.2) := rfl

end TKVFModel

end PseudoExp.Section2
