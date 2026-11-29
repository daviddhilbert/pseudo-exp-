module

public import PseudoExpSection4.GradedAlg
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.LinearCombination

/-!
# Blowups on classes; Lemmas 4.9 and 4.10 on classes

A blowup (Definition 4.7) changes the class `p ∈ 𝒪[X] = gsk Λ[*]` of a graded object as follows: a
locus of class `c` in degree `j ≥ 1`, with complement of class `c'`, turns the coefficient
`c + c'` of `X^j` into `c' + c·[Q]`, and adds `c` to the coefficient of `X^(j−1)`. Here
`[Q] = (2, 2)` (`qcls`).

* `CBStep p p'`: one such change; `CBStar`: finitely many.
* `toDE2_CBStep`: the class in `𝒪 ⌞ 𝒪` does not change (so neither does `χ`, which is (4.?) of the
  paper: `χ([U♯]) = χ([U])`).
* `exists_CBStep`: a step can be made at any `j ≥ 1` and any splitting `c + c'` of the coefficient.
* `lemma_4_9_alg`: Lemma 4.9 on classes, with `l ≥ 3`.
* `lemma_4_10_alg`: two classes of the same positive top degree and the same Euler characteristic
  reach a common class.

These are statements about `𝒪[X]` only; `Blowups.lean` realizes each step by a blowup of objects.
-/

@[expose] public section

namespace PseudoExp.Section4

open Polynomial

/-- The class `[Q] = (2, 2)` of `Q = Q⁺ ∪ Q⁻`. -/
def qcls : DimEuler := .pos 1 2

/-- One blowup on classes: a locus of class `c` in degree `j ≥ 1`, with complement `c'`. -/
def CBStep (p p' : DimEuler[X]) : Prop :=
  ∃ (j : ℕ) (r : DimEuler[X]) (u c c' : DimEuler), 1 ≤ j ∧ r.coeff j = 0 ∧ r.coeff (j - 1) = 0 ∧
    p = r + C (c + c') * X ^ j + C u * X ^ (j - 1) ∧
    p' = r + C (c' + c * qcls) * X ^ j + C (u + c) * X ^ (j - 1)

/-- Finitely many blowups on classes. -/
def CBStar : DimEuler[X] → DimEuler[X] → Prop := Relation.ReflTransGen CBStep

/-! ### `toDE2` of a monomial -/

theorem toDE2_monomial_zero (x : DimEuler) : toDE2 (C x * X ^ 0) = .ofDE x := by
  rw [pow_zero, mul_one, toDE2_apply, toDE2Fun_of_natDegree_eq_zero (natDegree_C x), coeff_C_zero]

theorem toDE2_monomial_pos {x : DimEuler} (hx : x ≠ 0) {i : ℕ} (hi : 1 ≤ i) :
    toDE2 (C x * X ^ i) = .dom (i - 1) ((-1) ^ i * DimEuler.euler x) := by
  rw [toDE2_apply, toDE2Fun_of_natDegree_pos (by rw [natDegree_C_mul_X_pow _ _ hx]; omega),
    natDegree_C_mul_X_pow _ _ hx, gEuler_monomial]

theorem toDE2_monomial_zero_coeff (i : ℕ) : toDE2 (C 0 * X ^ i) = 0 := by
  rw [C_0, zero_mul, map_zero]

namespace DimEuler2

theorem dom_mul_ofDE {y : DimEuler} (hy : y ≠ 0) (k : ℕ) (b : ℤ) :
    dom k b * ofDE y = dom k (b * DimEuler.euler y) := by
  rw [mul_comm, ofDE_mul_dom hy, mul_comm]

end DimEuler2

/-- The key identity: `[C]·[Q] X^j + [C] X^(j−1)` and `[C] X^j` have the same class in
`𝒪 ⌞ 𝒪`. -/
theorem toDE2_locus (c : DimEuler) {j : ℕ} (hj : 1 ≤ j) :
    toDE2 (C c * X ^ j) * toDE2 (C qcls) + toDE2 (C c * X ^ (j - 1)) = toDE2 (C c * X ^ j) := by
  by_cases hc : c = 0
  · subst hc; simp only [toDE2_monomial_zero_coeff, zero_mul, add_zero]
  have hq : qcls ≠ 0 := by simp [qcls]
  rw [toDE2_monomial_pos hc hj, show toDE2 (C qcls) = .ofDE qcls by
    rw [toDE2_apply, toDE2Fun_of_natDegree_eq_zero (natDegree_C _), coeff_C_zero],
    DimEuler2.dom_mul_ofDE hq]
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · obtain rfl : j = 1 := by omega
    rw [show (1 - 1 : ℕ) = 0 from rfl, toDE2_monomial_zero, DimEuler2.dom_add_ofDE]
    simp only [qcls, DimEuler.euler_pos]
    congr 1; ring
  · rw [toDE2_monomial_pos hc (by omega : 1 ≤ j - 1), DimEuler2.dom_add_dom]
    congr 1
    · omega
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
      simp only [qcls, DimEuler.euler_pos, show k + 2 - 1 = k + 1 by omega, pow_succ]
      ring

/-- **A blowup does not change the class in `𝒪 ⌞ 𝒪`.** -/
theorem toDE2_CBStep {p p' : DimEuler[X]} (h : CBStep p p') : toDE2 p' = toDE2 p := by
  obtain ⟨j, r, u, c, c', hj, -, -, rfl, rfl⟩ := h
  have key := toDE2_locus c hj
  simp only [map_mul] at key
  simp only [map_add, map_mul, add_mul]
  calc _ = toDE2 r + toDE2 (C c') * toDE2 (X ^ j) + toDE2 (C u) * toDE2 (X ^ (j - 1)) +
        (toDE2 (C c) * toDE2 (X ^ j) * toDE2 (C qcls) + toDE2 (C c) * toDE2 (X ^ (j - 1))) := by
          ring
    _ = _ := by rw [key]; ring

theorem toDE2_CBStar {p p' : DimEuler[X]} (h : CBStar p p') : toDE2 p' = toDE2 p := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact (toDE2_CBStep hs).trans ih

/-! ### Making a step -/

/-- The result of a step at `j` with locus class `c` and complement class `c'`. -/
noncomputable def stepRes (p : DimEuler[X]) (j : ℕ) (c c' : DimEuler) : DimEuler[X] :=
  (p.erase j).erase (j - 1) + C (c' + c * qcls) * X ^ j + C (p.coeff (j - 1) + c) * X ^ (j - 1)

theorem coeff_stepRes (p : DimEuler[X]) {j : ℕ} (hj : 1 ≤ j) (c c' : DimEuler) (i : ℕ) :
    (stepRes p j c c').coeff i =
      if i = j then c' + c * qcls else if i = j - 1 then p.coeff (j - 1) + c else p.coeff i := by
  simp only [stepRes, coeff_add, coeff_C_mul_X_pow, coeff_erase]
  by_cases h1 : i = j
  · subst h1; simp [show i - 1 ≠ i by omega, show i ≠ i - 1 by omega]
  · by_cases h2 : i = j - 1
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem exists_CBStep (p : DimEuler[X]) {j : ℕ} (hj : 1 ≤ j) (c c' : DimEuler)
    (h : c + c' = p.coeff j) : CBStep p (stepRes p j c c') := by
  refine ⟨j, (p.erase j).erase (j - 1), p.coeff (j - 1), c, c', hj, ?_, ?_, ?_, rfl⟩
  · simp [coeff_erase, show j ≠ j - 1 by omega]
  · simp [coeff_erase]
  · rw [h]
    ext i
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_erase]
    by_cases h1 : i = j
    · subst h1; simp [show i ≠ i - 1 by omega]
    · by_cases h2 : i = j - 1
      · subst h2; simp [h1]
      · simp [h1, h2]

/-- A step described by its coefficients. -/
theorem CBStep_of_coeff {p p' : DimEuler[X]} {j : ℕ} (hj : 1 ≤ j) (c c' : DimEuler)
    (h : c + c' = p.coeff j) (hcj : p'.coeff j = c' + c * qcls)
    (hcj1 : p'.coeff (j - 1) = p.coeff (j - 1) + c)
    (hci : ∀ i, i ≠ j → i ≠ j - 1 → p'.coeff i = p.coeff i) : CBStep p p' := by
  have : p' = stepRes p j c c' := by
    ext i
    rw [coeff_stepRes _ hj]
    split_ifs with h1 h2
    · subst h1; exact hcj
    · subst h2; exact hcj1
    · exact hci i h1 h2
  rw [this]; exact exists_CBStep p hj c c' h

/-- The coefficients of the two sides of a step. -/
theorem coeff_of_CBStep {p p' : DimEuler[X]} (h : CBStep p p') : ∃ (j : ℕ) (c c' : DimEuler),
    1 ≤ j ∧ c + c' = p.coeff j ∧ p'.coeff j = c' + c * qcls ∧
      p'.coeff (j - 1) = p.coeff (j - 1) + c ∧
      ∀ i, i ≠ j → i ≠ j - 1 → p'.coeff i = p.coeff i := by
  obtain ⟨j, r, u, c, c', hj, hr, hr', rfl, rfl⟩ := h
  have hne : j ≠ j - 1 := by omega
  refine ⟨j, c, c', hj, ?_, ?_, ?_, fun i h1 h2 => ?_⟩
  · simp only [coeff_add, coeff_C_mul_X_pow, hr, if_neg hne, zero_add, add_zero, ite_true]
  · simp only [coeff_add, coeff_C_mul_X_pow, hr, if_neg hne, zero_add, add_zero, ite_true]
  · simp only [coeff_add, coeff_C_mul_X_pow, hr', if_neg hne.symm, zero_add, ite_true]
  · simp only [coeff_add, coeff_C_mul_X_pow, if_neg h1, if_neg h2, add_zero]

/-! ### Arithmetic of classes -/

namespace DimEuler

/-- Adding a class of smaller or equal dimension to `pos a b`. -/
theorem pos_add_of_dim_le {a : ℕ} (b : ℤ) {x : DimEuler} (hx : x.dim ≤ WithBot.some (a + 1)) :
    pos a b + x = pos a (b + euler x) := by
  cases x with
  | zero => show DimEuler.add _ _ = _; simp [DimEuler.add]
  | fin d => show DimEuler.add _ _ = _; simp [DimEuler.add]
  | pos c d =>
    simp only [dim_pos, WithBot.coe_le_coe] at hx
    show DimEuler.add _ _ = _; simp [DimEuler.add]; omega

theorem add_pos_of_dim_le {a : ℕ} (b : ℤ) {x : DimEuler} (hx : x.dim ≤ WithBot.some (a + 1)) :
    x + pos a b = pos a (euler x + b) := by
  rw [add_comm, pos_add_of_dim_le b hx, add_comm b]

theorem dim_le_of_pos {a c : ℕ} {d : ℤ} (h : c ≤ a) : (pos c d).dim ≤ WithBot.some (a + 1) := by
  simp only [dim_pos, WithBot.coe_le_coe]; omega

theorem dim_one_le (a : ℕ) : (1 : DimEuler).dim ≤ WithBot.some (a + 1) := by
  simp only [one_def, dim_fin, WithBot.coe_le_coe]; omega

theorem dim_fin_le (b a : ℕ) : (fin b).dim ≤ WithBot.some (a + 1) := by
  simp only [dim_fin, WithBot.coe_le_coe]; omega

theorem dim_zero_le (a : ℕ) : (zero).dim ≤ WithBot.some (a + 1) := by simp

/-- Every nonzero class is a point plus a class (remove one point). -/
theorem exists_add_one {u : DimEuler} (hu : u ≠ 0) : ∃ u', 1 + u' = u ∧ euler u' = euler u - 1 ∧
    (∀ a, u.dim ≤ WithBot.some (a + 1) → u'.dim ≤ WithBot.some (a + 1)) := by
  cases u with
  | zero => exact absurd rfl hu
  | fin b =>
    cases b with
    | zero => exact ⟨zero, rfl, by simp, fun _ _ => by simp⟩
    | succ b =>
      refine ⟨fin b, ?_, by simp, fun a _ => dim_fin_le b a⟩
      show DimEuler.add _ _ = _; simp [DimEuler.add] <;> omega
  | pos a b =>
    refine ⟨pos a (b - 1), ?_, by simp, fun a' h => h⟩
    show DimEuler.add _ _ = _; simp [DimEuler.add]

theorem qcls_pow_succ (k : ℕ) : qcls ^ (k + 1) = pos (2 * k + 1) (2 ^ (k + 1)) := by
  induction k with
  | zero => simp [qcls]
  | succ k ih =>
    rw [pow_succ, ih]
    show DimEuler.mul _ _ = _
    simp [DimEuler.mul, qcls]
    constructor
    · ring
    · ring

end DimEuler

open DimEuler

/-- The class of a class with Euler characteristic `t` and dimension at most `1`. -/
def smallCls (t : ℤ) : DimEuler :=
  if 0 < t then fin (t.toNat - 1) else if t = 0 then zero else pos 0 t

theorem euler_smallCls (t : ℤ) : euler (smallCls t) = t := by
  unfold smallCls
  split_ifs with h1 h2
  · simp; omega
  · simp [h2]
  · simp

theorem dim_smallCls_le (t : ℤ) (a : ℕ) : (smallCls t).dim ≤ WithBot.some (a + 1) := by
  unfold smallCls
  split_ifs
  · exact dim_fin_le _ a
  · exact dim_zero_le a
  · exact dim_le_of_pos (Nat.zero_le a)

/-- The locus classes `A × Q^k` of the proof of Lemma 4.9: `A` a point if `l` is even, an open
interval if `l` is odd. -/
def locusCls (l k : ℕ) : DimEuler := (if l % 2 = 0 then 1 else pos 0 (-1)) * qcls ^ k

/-- The sign `χ(A)`. -/
def locusSign (l : ℕ) : ℤ := if l % 2 = 0 then 1 else -1

theorem euler_locusCls (l k : ℕ) : euler (locusCls l k) = locusSign l * 2 ^ k := by
  unfold locusCls locusSign
  rw [map_mul, map_pow]
  split_ifs <;> simp [qcls]

theorem locusCls_succ (l k : ℕ) : locusCls l (k + 1) = locusCls l k * qcls := by
  simp [locusCls, pow_succ, mul_assoc]

theorem coe_add_eq {a b c : ℕ} (h : a + b = c) :
    (WithBot.some a + WithBot.some b : WithBot ℕ) = WithBot.some c := by
  rw [← WithBot.coe_add, h]

/-- The dimension of `A × Q^k` is `(l mod 2) + 2k`. -/
theorem dim_locusCls (l k : ℕ) : (locusCls l k).dim = WithBot.some (l % 2 + 2 * k) := by
  unfold locusCls
  cases k with
  | zero =>
    rw [pow_zero, mul_one]
    split_ifs with h
    · rw [h]; rfl
    · have : l % 2 = 1 := by omega
      rw [this]; rfl
  | succ k =>
    rw [qcls_pow_succ, dim_mul]
    split_ifs with h
    · simp only [one_def, dim_fin, dim_pos, h]
      exact coe_add_eq (by omega)
    · have : l % 2 = 1 := by omega
      simp only [dim_pos, this]
      exact coe_add_eq (by omega)

/-- The partial sums `Σ_{t < k} [A × Q^t]`. -/
noncomputable def locusSum (l k : ℕ) : DimEuler := ∑ t ∈ Finset.range k, locusCls l t

theorem euler_locusSum (l k : ℕ) : euler (locusSum l k) = locusSign l * (2 ^ k - 1) := by
  unfold locusSum
  rw [map_sum]
  simp only [euler_locusCls]
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

theorem dim_locusSum (l k : ℕ) (hk : 1 ≤ k) :
    (locusSum l k).dim = WithBot.some (l % 2 + 2 * (k - 1)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold locusSum
    rw [Finset.sum_range_succ, dim_add, dim_locusCls]
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simp [zero_def]
    · have := ih hk'
      unfold locusSum at this
      rw [this, ← (WithBot.coe_mono (α := ℕ)).map_max]
      congr 1; omega

/-! ### One degree in the proof of Lemma 4.9 -/

/-- The phase of the proof that blows up `A`, then `A × Q`, …, `k` times. -/
theorem phase (l j : ℕ) (hj : 1 ≤ j) (crest : DimEuler) :
    ∀ (k : ℕ) (p : DimEuler[X]), p.coeff j = crest + locusCls l 0 →
      ∃ p', CBStar p p' ∧ p'.coeff j = crest + locusCls l k ∧
        p'.coeff (j - 1) = p.coeff (j - 1) + locusSum l k ∧
        ∀ i, i ≠ j → i ≠ j - 1 → p'.coeff i = p.coeff i := by
  intro k
  induction k with
  | zero => intro p hp; exact ⟨p, Relation.ReflTransGen.refl, hp, by simp [locusSum], fun _ _ _ => rfl⟩
  | succ k ih =>
    intro p hp
    obtain ⟨p₁, h₁, hj₁, hj₁', hi₁⟩ := ih p hp
    refine ⟨stepRes p₁ j (locusCls l k) crest,
      h₁.tail (exists_CBStep p₁ hj _ _ (by rw [hj₁, add_comm])), ?_, ?_, ?_⟩
    · rw [coeff_stepRes _ hj, if_pos rfl, locusCls_succ]
    · rw [coeff_stepRes _ hj, if_neg (by omega), if_pos rfl, hj₁', locusSum, locusSum,
        Finset.sum_range_succ, add_assoc]
    · intro i h1 h2
      rw [coeff_stepRes _ hj, if_neg h1, if_neg h2, hi₁ i h1 h2]

/-- The dimension `l` as a class dimension. -/
abbrev wb (l : ℕ) : WithBot ℕ := WithBot.some l

/-- **One degree of Lemma 4.9.** Blowing up in degree `d ≥ 1`: the coefficient of `X^d` becomes
`(l, m_d + χ)`, and that of `X^(d−1)` gets dimension `l − 2` and Euler characteristic raised by
`m_d`. -/
theorem degree_step (l : ℕ) (hl : 3 ≤ l) (p : DimEuler[X]) (d : ℕ) (hd : 1 ≤ d)
    (hu : p.coeff d ≠ 0) (hdimd : (p.coeff d).dim ≤ wb l)
    (hdimd1 : (p.coeff (d - 1)).dim ≤ wb (l - 2)) (md : ℤ) :
    ∃ p', CBStar p p' ∧ p'.coeff d = pos (l - 1) (md + euler (p.coeff d)) ∧
      p'.coeff (d - 1) = pos (l - 3) (euler (p.coeff (d - 1)) + md) ∧
      ∀ i, i ≠ d → i ≠ d - 1 → p'.coeff i = p.coeff i := by
  set u0 := p.coeff d
  set v := p.coeff (d - 1)
  -- the point blowup
  obtain ⟨u', hu', heu', hdu'⟩ := exists_add_one hu
  set p₁ := stepRes p d 1 u'
  have h₁ : CBStar p p₁ := Relation.ReflTransGen.single (exists_CBStep p hd 1 u' hu')
  have hc₁d : p₁.coeff d = u' + qcls := by rw [coeff_stepRes _ hd, if_pos rfl, one_mul]
  have hc₁d1 : p₁.coeff (d - 1) = v + 1 := by
    rw [coeff_stepRes _ hd, if_neg (by omega), if_pos rfl]
  have hc₁i : ∀ i, i ≠ d → i ≠ d - 1 → p₁.coeff i = p.coeff i := fun i h1 h2 => by
    rw [coeff_stepRes _ hd, if_neg h1, if_neg h2]
  -- `u₁ = u' + [Q]` has dimension `D ≥ 2`, `D ≤ l`
  set u₁ := u' + qcls
  obtain ⟨D, hD2, hDl, hDu₁⟩ : ∃ D : ℕ, 1 ≤ D ∧ D + 1 ≤ l ∧ u₁ = pos D (euler u₁) := by
    have hl' : u0.dim ≤ WithBot.some ((l - 1) + 1) := by
      rw [show l - 1 + 1 = l by omega]; exact hdimd
    have hu'l := hdu' (l - 1) hl'
    cases u' with
    | zero => exact ⟨1, le_rfl, by omega, rfl⟩
    | fin b => exact ⟨1, le_rfl, by omega, rfl⟩
    | pos a b =>
      simp only [dim_pos, WithBot.coe_le_coe] at hu'l
      refine ⟨max a 1, le_max_right _ _, by omega, ?_⟩
      show DimEuler.add (pos a b) (pos 1 2) =
        pos (max a 1) (DimEuler.euler (DimEuler.add (pos a b) (pos 1 2)))
      simp [DimEuler.add]
  set σ := locusSign l
  set crest := pos D (euler u₁ - σ)
  have hcrest : p₁.coeff d = crest + locusCls l 0 := by
    rw [hc₁d, hDu₁, pos_add_of_dim_le]
    · rw [euler_locusCls]; simp [σ]
    · rw [dim_locusCls]; simp only [mul_zero, add_zero, WithBot.coe_le_coe]; omega
  -- the phase: `h` blowups at `A × Q^k`
  set h := l / 2
  have hh : 1 ≤ h := by omega
  obtain ⟨p₂, h₂, hc₂d, hc₂d1, hc₂i⟩ := phase l d hd crest h p₁ hcrest
  -- now the coefficient of `X^d` is `(l, X)`
  have hLh : locusCls l h = pos (l - 1) (σ * 2 ^ h) := by
    apply ext_dim_euler
    · rw [dim_locusCls, dim_pos]; congr 1; omega
    · rw [euler_locusCls]; rfl
  have hLS : locusSum l h = pos (l - 3) (σ * (2 ^ h - 1)) := by
    apply ext_dim_euler
    · rw [dim_locusSum l h hh, dim_pos]; congr 1; omega
    · rw [euler_locusSum]; rfl
  set Xe := euler crest + σ * 2 ^ h
  have hc₂d' : p₂.coeff d = pos (l - 1) Xe := by
    rw [hc₂d, hLh, add_pos_of_dim_le]
    exact dim_le_of_pos (by omega)
  -- the blowup at `⋃ B_i ∪ C_j`, a class `β` of dimension at most `1`
  set t := md - 1 + σ - σ * 2 ^ h
  set β := smallCls t
  set c'' := pos (l - 1) (Xe - t)
  have hsplit : β + c'' = p₂.coeff d := by
    rw [hc₂d', add_pos_of_dim_le _ (dim_smallCls_le t _), euler_smallCls]; congr 1; ring
  set p₃ := stepRes p₂ d β c''
  have h₃ : CBStar p p₃ := (h₁.trans h₂).tail (exists_CBStep p₂ hd β c'' hsplit)
  refine ⟨p₃, h₃, ?_, ?_, ?_⟩
  · -- the coefficient of `X^d`
    rw [coeff_stepRes _ hd, if_pos rfl, pos_add_of_dim_le]
    · congr 1
      rw [map_mul, euler_smallCls]
      simp only [qcls, euler_pos, Xe, crest, euler_pos]
      rw [show euler u₁ = euler u0 + 1 by
        rw [show u₁ = u' + qcls from rfl, map_add, heu']; simp [qcls]; ring]
      simp only [t]; ring
    · cases hβ : β with
      | zero => exact dim_zero_le _
      | fin b =>
        rw [show fin b * qcls = pos 1 (2 * (b + 1)) by simp [mul_def, DimEuler.mul, qcls]; ring]
        exact dim_le_of_pos (by omega)
      | pos a b =>
        have : (pos a b).dim ≤ WithBot.some (0 + 1) := hβ ▸ dim_smallCls_le t 0
        simp only [dim_pos, WithBot.coe_le_coe] at this
        rw [show pos a b * qcls = pos (a + 1 + 1) (b * 2) by simp [mul_def, DimEuler.mul, qcls]]
        exact dim_le_of_pos (by omega)
  · -- the coefficient of `X^(d−1)`
    rw [coeff_stepRes _ hd, if_neg (by omega), if_pos rfl, hc₂d1, hc₁d1, hLS]
    have hv1 : (v + 1).dim ≤ WithBot.some (l - 3 + 1) := by
      rw [dim_add]
      refine max_le (hdimd1.trans ?_) ?_
      · simp only [wb, WithBot.coe_le_coe]; omega
      · simp only [one_def, dim_fin, WithBot.coe_le_coe]; omega
    rw [show v + 1 + pos (l - 3) (σ * (2 ^ h - 1)) + β =
        pos (l - 3) (σ * (2 ^ h - 1)) + (v + 1) + β by ring,
      pos_add_of_dim_le _ hv1, pos_add_of_dim_le _ (dim_smallCls_le t _)]
    congr 1
    rw [euler_smallCls, map_add]
    simp only [t, one_def, euler_fin]
    ring
  · intro i h1 h2
    rw [coeff_stepRes _ hd, if_neg h1, if_neg h2, hc₂i i h1 h2, hc₁i i h1 h2]

/-- **Lemma 4.9 on classes** (with `l ≥ 3`, as approved). Let `d ≥ 1`, the coefficient of `X^d`
nonzero of dimension at most `l`, the lower ones of dimension at most `l − 2` (the form in which the
bound on `l` is used), and `Σ_{i ≤ d} (−1)^i m_i = 0`. Then finitely many blowups lead to the class
with coefficients `(l − 2, m_0 + χ_0)` and `(l, m_i + χ_i)` for `1 ≤ i ≤ d`, and do not change the
higher coefficients. -/
theorem lemma_4_9_alg (l : ℕ) (hl : 3 ≤ l) (d : ℕ) (hd : 1 ≤ d) : ∀ (p : DimEuler[X])
    (m : ℕ → ℤ), p.coeff d ≠ 0 → (p.coeff d).dim ≤ wb l →
    (∀ i < d, (p.coeff i).dim ≤ wb (l - 2)) →
    ∑ i ∈ Finset.range (d + 1), (-1) ^ i * m i = 0 →
    ∃ p', CBStar p p' ∧ p'.coeff 0 = pos (l - 3) (m 0 + euler (p.coeff 0)) ∧
      (∀ i, 1 ≤ i → i ≤ d → p'.coeff i = pos (l - 1) (m i + euler (p.coeff i))) ∧
      ∀ i, d < i → p'.coeff i = p.coeff i := by
  induction d, hd using Nat.le_induction with
  | base =>
    intro p m hu hdim hlow hsum
    obtain ⟨p', hp', h1, h0, hi⟩ := degree_step l hl p 1 le_rfl hu hdim (hlow 0 one_pos) (m 1)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, one_mul, zero_add,
      pow_one, neg_one_mul] at hsum
    refine ⟨p', hp', ?_, fun i hi1 hi2 => ?_, fun i hi' => hi i (by omega) (by omega)⟩
    · rw [h0]; congr 1; rw [add_comm]; congr 1; omega
    · obtain rfl : i = 1 := by omega
      exact h1
  | succ d hd ih =>
    intro p m hu hdim hlow hsum
    obtain ⟨p₁, h₁, hc₁, hc₁', hi₁⟩ :=
      degree_step l hl p (d + 1) (by omega) hu hdim (hlow d (by omega)) (m (d + 1))
    rw [show d + 1 - 1 = d by omega] at hc₁' hi₁
    set m' := Function.update m d (m d - m (d + 1))
    have hm' : ∀ i, i ≠ d → m' i = m i := fun i hi => Function.update_of_ne hi _ _
    have hu₁ : p₁.coeff d ≠ 0 := by rw [hc₁']; exact fun h => by cases h
    have hdim₁ : (p₁.coeff d).dim ≤ wb l := by
      rw [hc₁']; simp only [dim_pos, wb, WithBot.coe_le_coe]; omega
    have hlow₁ : ∀ i < d, (p₁.coeff i).dim ≤ wb (l - 2) := fun i hi => by
      rw [hi₁ i (by omega) (by omega)]; exact hlow i (by omega)
    have hsum₁ : ∑ i ∈ Finset.range (d + 1), (-1) ^ i * m' i = 0 := by
      rw [Finset.sum_range_succ, show m' d = m d - m (d + 1) from Function.update_self _ _ _]
      have hs : ∑ i ∈ Finset.range d, (-1) ^ i * m' i = ∑ i ∈ Finset.range d, (-1) ^ i * m i :=
        Finset.sum_congr rfl fun i hi => by rw [hm' i (by simp at hi; omega)]
      rw [hs]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ] at hsum
      linear_combination hsum
    obtain ⟨p₂, h₂, hc₂0, hc₂i, hc₂hi⟩ := ih p₁ m' hu₁ hdim₁ hlow₁ hsum₁
    refine ⟨p₂, h₁.trans h₂, ?_, fun i hi1 hi2 => ?_, fun i hi => ?_⟩
    · rw [hc₂0, hm' 0 (by omega), hi₁ 0 (by omega) (by omega)]
    · rcases Nat.lt_or_ge i (d + 1) with hid | hid
      · rw [hc₂i i hi1 (by omega)]
        rcases Nat.lt_or_ge i d with hid' | hid'
        · rw [hm' i (by omega), hi₁ i (by omega) (by omega)]
        · obtain rfl : i = d := by omega
          rw [hc₁', show m' i = m i - m (i + 1) from Function.update_self _ _ _]
          simp only [euler_pos]; congr 1; ring
      · obtain rfl : i = d + 1 := by omega
        rw [hc₂hi _ (by omega), hc₁]
    · rw [hc₂hi i (by omega), hi₁ i (by omega) (by omega)]

/-- The dimension as a natural number (`0` for the empty class). -/
def dimN (x : DimEuler) : ℕ := WithBot.unbotD 0 x.dim

theorem dim_le_unbot (x : DimEuler) : x.dim ≤ WithBot.some (dimN x) := by
  unfold dimN
  cases h : x.dim with
  | bot => exact bot_le
  | coe k => rfl

theorem gEuler_eq_sum (p : DimEuler[X]) {N : ℕ} (hN : p.natDegree ≤ N) :
    gEuler p = ∑ i ∈ Finset.range (N + 1), (-1) ^ i * euler (p.coeff i) := by
  show eval₂ DimEuler.euler (-1) p = _
  rw [eval₂_eq_sum_range' DimEuler.euler (by omega : p.natDegree < N + 1)]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Lemma 4.10 on classes, "if".** Two classes of the same positive top degree and the same Euler
characteristic reach a common class by blowups. -/
theorem lemma_4_10_alg {p q : DimEuler[X]} {d : ℕ} (hd : 1 ≤ d) (hp : p.natDegree = d)
    (hq : q.natDegree = d) (he : gEuler p = gEuler q) : ∃ r, CBStar p r ∧ CBStar q r := by
  have hp0 : p ≠ 0 := fun h => by subst h; simp at hp; omega
  have hq0 : q ≠ 0 := fun h => by subst h; simp at hq; omega
  set N := ∑ i ∈ Finset.range (d + 1), (dimN (p.coeff i) + dimN (q.coeff i))
  set l := N + 3
  have hNp : ∀ i ≤ d, (p.coeff i).dim ≤ WithBot.some N := fun i hi =>
    (dim_le_unbot _).trans (WithBot.coe_le_coe.mpr ((Nat.le_add_right _ _).trans
      (Finset.single_le_sum (f := fun i => dimN (p.coeff i) + dimN (q.coeff i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega)))))
  have hNq : ∀ i ≤ d, (q.coeff i).dim ≤ WithBot.some N := fun i hi =>
    (dim_le_unbot _).trans (WithBot.coe_le_coe.mpr ((Nat.le_add_left _ _).trans
      (Finset.single_le_sum (f := fun i => dimN (p.coeff i) + dimN (q.coeff i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega)))))
  have hNl : WithBot.some N ≤ wb (l - 2) := WithBot.coe_le_coe.mpr (by omega)
  have hNl' : WithBot.some N ≤ wb l := WithBot.coe_le_coe.mpr (by omega)
  set mp : ℕ → ℤ := fun i => euler (q.coeff i) - euler (p.coeff i)
  have hsum : ∑ i ∈ Finset.range (d + 1), (-1) ^ i * mp i = 0 := by
    have h1 := gEuler_eq_sum p hp.le
    have h2 := gEuler_eq_sum q hq.le
    simp only [mp, mul_sub, Finset.sum_sub_distrib, ← h1, ← h2, he, sub_self]
  obtain ⟨p', hp', hp'0, hp'i, hp'hi⟩ := lemma_4_9_alg l (by omega) d hd p mp
    (by rw [← hp]; exact mt leadingCoeff_eq_zero.mp hp0) ((hNp d le_rfl).trans hNl')
    (fun i hi => (hNp i hi.le).trans hNl) hsum
  obtain ⟨q', hq', hq'0, hq'i, hq'hi⟩ := lemma_4_9_alg l (by omega) d hd q (fun _ => 0)
    (by rw [← hq]; exact mt leadingCoeff_eq_zero.mp hq0) ((hNq d le_rfl).trans hNl')
    (fun i hi => (hNq i hi.le).trans hNl) (by simp)
  refine ⟨p', hp', ?_⟩
  convert hq' using 1
  ext i
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [hp'0, hq'0]; simp [mp]
  · rcases Nat.lt_or_ge d i with hdi | hdi
    · rw [hp'hi i hdi, hq'hi i hdi, coeff_eq_zero_of_natDegree_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega)]
    · rw [hp'i i hi hdi, hq'i i hi hdi]; simp [mp]

end PseudoExp.Section4
