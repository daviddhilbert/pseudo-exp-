module

public import PseudoExpSection4.Theorem426

/-!
# Remark 4.12: `Λ[0]` and `Λ'[*]`

`Λ'[*]` is `Λ[*]` with `Λ[0]` replaced by its finite objects. The remark states
`gsk Λ[0] / isp = gsk Λ[0] ≅ 𝒪 ≅ gsk Λ'[*] / isp`.

* `finPart`: the classes of `Λ'[*]` in `gsk Λ[*] = 𝒪[X]`, those whose degree-`0` coefficient is
  the class `(0, k)` of a finite set; a subsemiring.
* `primeHom : finPart →+* 𝒪`, onto (`primeHom_surjective`), with kernel `isp`
  (`primeHom_eq_iff`): **`gsk Λ'[*] / isp ≅ 𝒪`**. A class of top degree `n > 0` and Euler
  characteristic `χ` goes to `(n, χ)`, a class `(0, k)` of degree `0` to itself.
* `Hyp4K.gcls_mem_finPart`, `Hyp4K.exists_gobj_finite`: the classes of the objects of `Λ'[*]`
  (finite degree-`0` part) are exactly `finPart`.
* `Hyp4K.isp_zero_iff`, `Hyp4K.gobj_zero_iso_iff`: **`gsk Λ[0] / isp = gsk Λ[0] ≅ 𝒪`**: in
  `Λ[≤ 0]`, `isp` is isomorphism, and objects are classified by their class in `𝒪`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section4

open Polynomial DimEuler2

/-- The classes of `Λ'[*]`: the degree-`0` coefficient is the class of a finite set. -/
noncomputable def finPart : Subsemiring DimEuler[X] where
  carrier := {p | p.coeff 0 ∈ Set.range DimEuler.ofNat}
  mul_mem' {p q} hp hq := by
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a * b, by rw [mul_coeff_zero, ← ha, ← hb, DimEuler.ofNat_mul]⟩
  one_mem' := ⟨1, by rw [coeff_one_zero]; rfl⟩
  add_mem' {p q} hp hq := by
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by rw [coeff_add, ← ha, ← hb, DimEuler.ofNat_add]⟩
  zero_mem' := ⟨0, by rw [coeff_zero]; rfl⟩

theorem mem_finPart {p : DimEuler[X]} : p ∈ finPart ↔ p.coeff 0 ∈ Set.range DimEuler.ofNat :=
  Iff.rfl

/-- The values of `toDE2` on `finPart`. -/
def PrimeShape (y : DimEuler2) : Prop :=
  y = ofDE .zero ∨ (∃ b, y = ofDE (.fin b)) ∨ ∃ k b, y = dom k b

theorem primeShape_toDE2 {p : DimEuler[X]} (hp : p ∈ finPart) : PrimeShape (toDE2 p) := by
  rw [toDE2_apply]
  rcases Nat.eq_zero_or_pos p.natDegree with h | h
  · rw [toDE2Fun_of_natDegree_eq_zero h]
    obtain ⟨k, hk⟩ := hp
    rw [← hk]
    cases k with
    | zero => exact Or.inl rfl
    | succ b => exact Or.inr (Or.inl ⟨b, rfl⟩)
  · rw [toDE2Fun_of_natDegree_pos h]
    exact Or.inr (Or.inr ⟨_, _, rfl⟩)

/-- `(n, χ)` for a class of top degree `n > 0`; a class of degree `0` is kept. -/
def primeVal : DimEuler2 → DimEuler
  | ofDE x => x
  | dom k b => .pos k b

theorem primeVal_add {x y : DimEuler2} (hx : PrimeShape x) (hy : PrimeShape y) :
    primeVal (x + y) = primeVal x + primeVal y := by
  rcases hx with rfl | ⟨a, rfl⟩ | ⟨k, a, rfl⟩ <;> rcases hy with rfl | ⟨b, rfl⟩ | ⟨l, b, rfl⟩ <;>
    simp [add_def, DimEuler2.add, primeVal, DimEuler.add_def, DimEuler.add] <;> ring

theorem primeVal_mul {x y : DimEuler2} (hx : PrimeShape x) (hy : PrimeShape y) :
    primeVal (x * y) = primeVal x * primeVal y := by
  rcases hx with rfl | ⟨a, rfl⟩ | ⟨k, a, rfl⟩ <;> rcases hy with rfl | ⟨b, rfl⟩ | ⟨l, b, rfl⟩ <;>
    simp [mul_def, DimEuler2.mul, primeVal, DimEuler.mul_def, DimEuler.mul] <;> ring

theorem primeVal_injOn {x y : DimEuler2} (hx : PrimeShape x) (hy : PrimeShape y)
    (h : primeVal x = primeVal y) : x = y := by
  rcases hx with rfl | ⟨a, rfl⟩ | ⟨k, a, rfl⟩ <;> rcases hy with rfl | ⟨b, rfl⟩ | ⟨l, b, rfl⟩ <;>
    simp_all [primeVal]

/-- **`gsk Λ'[*] → 𝒪`**, a semiring homomorphism with kernel `isp`. -/
noncomputable def primeHom : finPart →+* DimEuler where
  toFun p := primeVal (toDE2 p)
  map_one' := by
    show primeVal (toDE2 1) = 1
    rw [map_one]; rfl
  map_mul' p q := by
    show primeVal (toDE2 (p.1 * q.1)) = primeVal (toDE2 p.1) * primeVal (toDE2 q.1)
    rw [map_mul]
    exact primeVal_mul (primeShape_toDE2 p.2) (primeShape_toDE2 q.2)
  map_zero' := by
    show primeVal (toDE2 0) = 0
    rw [map_zero]; rfl
  map_add' p q := by
    show primeVal (toDE2 (p.1 + q.1)) = primeVal (toDE2 p.1) + primeVal (toDE2 q.1)
    rw [map_add]
    exact primeVal_add (primeShape_toDE2 p.2) (primeShape_toDE2 q.2)

/-- The kernel of `primeHom` is `isp`. -/
theorem primeHom_eq_iff (p q : finPart) : primeHom p = primeHom q ↔ toDE2 p.1 = toDE2 q.1 :=
  ⟨primeVal_injOn (primeShape_toDE2 p.2) (primeShape_toDE2 q.2), fun h => by
    show primeVal (toDE2 p.1) = primeVal (toDE2 q.1); rw [h]⟩

/-- **`gsk Λ'[*] / isp ≅ 𝒪`**: `primeHom` is onto. -/
theorem primeHom_surjective : Function.Surjective primeHom := by
  intro x
  cases x with
  | zero => exact ⟨0, map_zero _⟩
  | fin b =>
    refine ⟨⟨C (.fin b), ⟨b + 1, by rw [coeff_C_zero]; rfl⟩⟩, ?_⟩
    show primeVal (toDE2 (C (.fin b))) = _
    rw [toDE2_apply, toDE2Fun_of_natDegree_eq_zero (natDegree_C _), coeff_C_zero]
    rfl
  | pos k b =>
    let p : DimEuler[X] := C (DimEuler.pos 0 ((-1) ^ (k + 1) * b)) * X ^ (k + 1)
    have hp0 : p.coeff 0 = 0 := by simp [p]
    have hd : p.natDegree = k + 1 := natDegree_C_mul_X_pow _ _ (by simp)
    refine ⟨⟨p, ⟨0, by rw [hp0]; rfl⟩⟩, ?_⟩
    show primeVal (toDE2 p) = _
    rw [toDE2_apply, toDE2Fun_of_natDegree_pos (by omega), hd, gEuler_monomial]
    simp only [DimEuler.euler_pos, Nat.add_sub_cancel, primeVal]
    congr 1
    rw [← mul_assoc, ← pow_add]
    have : (-1 : ℤ) ^ (k + 1 + (k + 1)) = 1 := by rw [← two_mul, pow_mul]; simp
    rw [this, one_mul]

end PseudoExp.Section4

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

theorem Hyp4K.cvN_zero (H : D.Hyp4K S) {n : ℕ} (U : D.GObj S n) :
    H.cvN U 0 = H.kcls (U.part 0) := by
  simpa using H.cvN_of_lt U 0

/-- A point of `K^m` is definable in `K` with parameters. -/
theorem edef_singleton {m : ℕ} (x : Fin m → D.kSubstructure) : D.EDef {x} := by
  letI := D.kExpLogStructure
  have : ({x} : Set (Fin m → D.kSubstructure)) = ⋂ i, {v | v ∘ (fun _ : Fin 1 => i) ∈
      {w : Fin 1 → D.kSubstructure | w 0 ∈ ({x i} : Set D.kSubstructure)}} := by
    ext v
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq, Function.comp_apply]
    exact ⟨fun h i => by rw [h], fun h => funext h⟩
  rw [this]
  exact Set.definable_iInter_of_finite fun i =>
    ((Set.Definable.singleton_of_mem (L := Lexp L) (Set.mem_univ (x i))).preimage_comp _)

/-- A finite subset of `K^m` is definable in `K` with parameters. -/
theorem edef_of_finite {m : ℕ} {s : Set (Fin m → D.kSubstructure)} (hs : s.Finite) :
    D.EDef s := by
  letI := D.kExpLogStructure
  induction s, hs using Set.Finite.induction_on with
  | empty => exact Set.definable_empty
  | insert _ _ ih =>
    rw [Set.insert_eq]
    exact (edef_singleton _).union ih

/-- A finite subset of `K^m` has the class `(0, k)` of `k` points. -/
theorem Hyp4K.cls_of_finite (H : D.Hyp4K S) {m : ℕ} {s : Set (Fin m → D.kSubstructure)}
    (hs : s.Finite) : H.vdd.cls s ∈ Set.range DimEuler.ofNat := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    refine ⟨0, ?_⟩
    have h := H.kcls_empty m
    have e : D.toK (KObj.empty D S m).carrier = ∅ := by
      ext y; exact ⟨fun h => h, fun h => h.elim⟩
    change H.vdd.cls (D.toK (KObj.empty D S m).carrier) = 0 at h
    rw [e] at h
    exact h.symm
  | @insert x s hx hsf ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, ?_⟩
    rw [Set.insert_eq, H.vdd.union (edef_singleton x) (edef_of_finite hsf)
      (Set.disjoint_singleton_left.mpr hx), H.vdd.singleton, ← hk, add_comm, DimEuler.ofNat_add]
    rfl

/-- An object of `Def^C_K` with finitely many points has a class `(0, k)`. -/
theorem Hyp4K.kcls_of_finite (H : D.Hyp4K S) (U : D.KObj S) (hU : U.carrier.Finite) :
    H.kcls U ∈ Set.range DimEuler.ofNat :=
  H.cls_of_finite (hU.preimage coe_injective_K.injOn)

/-- The classes of the objects of `Λ'[*]` lie in `finPart`. -/
theorem Hyp4K.gcls_mem_finPart (H : D.Hyp4K S) {n : ℕ} (U : D.GObj S n)
    (hU : (U.part 0).carrier.Finite) : H.gcls U ∈ finPart := by
  rw [mem_finPart, H.coeff_gcls, H.cvN_zero]
  exact H.kcls_of_finite _ hU

/-- `k` points, as an object of `Def^C_K`. -/
noncomputable def Hyp4K.points (H : D.Hyp4K S) (k : ℕ) : D.KObj S :=
  KObj.sigma H.closed fun _ : Fin k => KObj.point D S

theorem Hyp4K.points_finite (H : D.Hyp4K S) (k : ℕ) : (H.points k).carrier.Finite := by
  show (⋃ i, _ '' (KObj.point D S).carrier).Finite
  have h0 : (KObj.point D S).carrier.Finite :=
    (show (Set.univ : Set (Fin 0 → M)).Subsingleton from
      fun x _ y _ => funext fun i => i.elim0).finite
  exact Set.finite_iUnion fun i => h0.image _

theorem Hyp4K.kcls_points (H : D.Hyp4K S) (k : ℕ) : H.kcls (H.points k) = DimEuler.ofNat k := by
  rw [Hyp4K.points, H.kcls_sigma]
  simp only [H.kcls_point, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  exact (map_natCast DimEuler.ofNatHom k).symm

/-- Every class in `finPart` is the class of an object of `Λ'[*]`. -/
theorem Hyp4K.exists_gobj_finite (H : D.Hyp4K S) {p : DimEuler[X]} (hp : p ∈ finPart) :
    ∃ U : D.GObj S p.natDegree, (U.part 0).carrier.Finite ∧ H.gcls U = p := by
  classical
  obtain ⟨k, hk⟩ := hp
  let V := H.gobjOf p p.natDegree
  let U : D.GObj S p.natDegree := ⟨Function.update V.part 0 (H.points k)⟩
  refine ⟨U, by simp only [U, Function.update_self]; exact H.points_finite k, ?_⟩
  refine Eq.trans ?_ (H.gcls_gobjOf (p := p) (n := p.natDegree) le_rfl)
  ext i
  rw [H.coeff_gcls, H.coeff_gcls]
  rcases lt_or_ge i (p.natDegree + 1) with hi | hi
  · rw [show i = ((⟨i, hi⟩ : Fin (p.natDegree + 1)) : ℕ) from rfl, H.cvN_of_lt, H.cvN_of_lt]
    by_cases h0 : (⟨i, hi⟩ : Fin (p.natDegree + 1)) = 0
    · rw [h0]
      simp only [U, Function.update_self]
      rw [H.kcls_points, hk, ← H.cvN_zero V, ← H.coeff_gcls,
        H.gcls_gobjOf (p := p) (n := p.natDegree) le_rfl]
    · simp only [U, Function.update_of_ne h0]
      rfl
  · simp [Hyp4K.cvN, Nat.not_lt.mpr hi]

/-- In `Λ[≤ 0]`, `isp` is isomorphism: **`gsk Λ[0] / isp = gsk Λ[0]`** (the only blowups in
degree `0` are the identities). -/
theorem Hyp4K.isp_zero_iff (H : D.Hyp4K S) (U V : D.GObj S 0) : H.Isp U V ↔ U.Iso V := by
  rw [H.isp_iff, H.giso_iff, toDE2_eq_iff]
  have hU := H.natDegree_gcls_le U
  have hV := H.natDegree_gcls_le V
  constructor
  · rintro ⟨-, h0, -⟩
    have hU0 : (H.gcls U).natDegree = 0 := Nat.le_zero.mp hU
    have hV0 : (H.gcls V).natDegree = 0 := Nat.le_zero.mp hV
    rw [eq_C_of_natDegree_eq_zero hU0, eq_C_of_natDegree_eq_zero hV0, h0 hU0]
  · intro h
    rw [h]
    exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- The observation after Lemma 4.10 for `n = 0`: if `U ∈* Λ[≤ 0]` and `V ∉* Λ[≤ 0]`, they have
no isomorphic blowups (in degree `0`, `isp` is isomorphism). -/
theorem Hyp4K.not_isp_of_topFull_zero (H : D.Hyp4K S) {U V : D.GObj S 0} (hU : U.TopFull)
    (hV : ¬ V.TopFull) : ¬ H.Isp U V := by
  rw [H.isp_zero_iff]
  intro h
  obtain ⟨f, -, hf⟩ := h (Fin.last 0)
  obtain ⟨x, hx⟩ := hU
  exact hV ⟨_, hf.mapsTo hx⟩

/-- **The observation after Lemma 4.10**, for every `n`: if `U ∈* Λ[≤ n]` and `V ∉* Λ[≤ n]`,
they have no isomorphic blowups. -/
theorem Hyp4K.not_isp_of_topFull' (H : D.Hyp4K S) {n : ℕ} {U V : D.GObj S n} (hU : U.TopFull)
    (hV : ¬ V.TopFull) : ¬ H.Isp U V := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact H.not_isp_of_topFull_zero hU hV
  · exact H.not_isp_of_topFull hn hU hV

/-- **`gsk Λ[0] ≅ 𝒪`**: objects of `Λ[≤ 0]` are classified by the class of their part in
degree `0`, and every class occurs. -/
theorem Hyp4K.gobj_zero_iso_iff (H : D.Hyp4K S) (U V : D.GObj S 0) :
    U.Iso V ↔ H.kcls (U.part 0) = H.kcls (V.part 0) := by
  rw [H.giso_iff]
  constructor
  · intro h
    have := congrArg (fun p => Polynomial.coeff p 0) h
    simp only [H.coeff_gcls] at this
    rwa [H.cvN_zero U, H.cvN_zero V] at this
  · intro h
    ext i
    rw [H.coeff_gcls, H.coeff_gcls]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [H.cvN_zero U, H.cvN_zero V]; exact h
    · simp [Hyp4K.cvN, show ¬ i < 0 + 1 by omega]

end TKVFModel

end PseudoExp.Section2
