module

public import PseudoExpSection4.LiftPullback
public import PseudoExpSection4.GenericInduction

/-!
# Lemma 4.13: lengths of blowups

* `CStepLe k p q`: one blowup on classes, in a degree `1 ≤ j ≤ k` (the coefficients of
  `coeff_of_CBStep`).
* `cstepLe_diamond`: two such steps from one class can be completed to a common class by one step
  each (in the degrees of the given steps). For two steps in the same degree this uses the
  arithmetic of `𝒪` (`diamond_same`); otherwise the steps commute.
* `Hyp4K.BlowupN m U W`: `W` is a blowup of `U` of length `m` (exactly `m` elementary blowups).
* `Hyp4K.lemma_4_13`: Lemma 4.13, by the exact-length grid of generalized Euler
  (`Generic.blowup_exact_grid`, decision U4) on classes, and the realization of each step by a
  blowup of objects.
-/

@[expose] public section

namespace PseudoExp.Section4

open Polynomial DimEuler

theorem dim_qcls : qcls.dim = WithBot.some 2 := rfl
theorem euler_qcls : DimEuler.euler qcls = 2 := rfl

theorem dim_mul_qcls {c : DimEuler} {a : ℕ} (hc : c.dim = WithBot.some a) :
    (c * qcls).dim = WithBot.some (a + 2) := by
  rw [dim_mul, hc, dim_qcls]; rfl

/-- Dimensions read in `ℤ`, with `⊥ ↦ −1`. -/
def dz : WithBot ℕ → ℤ
  | none => -1
  | some n => n

@[simp] theorem dz_bot : dz ⊥ = -1 := rfl
@[simp] theorem dz_some (n : ℕ) : dz (WithBot.some n) = n := rfl

theorem dz_ge (x : WithBot ℕ) : -1 ≤ dz x := by
  cases x with
  | bot => exact le_rfl
  | coe n => show (-1 : ℤ) ≤ n; omega

theorem dz_max (x y : WithBot ℕ) : dz (max x y) = max (dz x) (dz y) := by
  cases x with
  | bot =>
    show dz (max ⊥ y) = max (-1) (dz y)
    rw [max_eq_right bot_le]; have := dz_ge y; omega
  | coe m =>
    cases y with
    | bot =>
      show dz (max (WithBot.some m) ⊥) = max (m : ℤ) (-1)
      rw [max_eq_left bot_le]; simp only [dz_some]; omega
    | coe n =>
      show dz (max (WithBot.some m) (WithBot.some n)) = max (m : ℤ) (n : ℤ)
      rw [← WithBot.coe_max]; show ((max m n : ℕ) : ℤ) = _; push_cast; rfl

theorem dz_inj {x y : WithBot ℕ} (h : dz x = dz y) : x = y := by
  cases x with
  | bot =>
    cases y with
    | bot => rfl
    | coe n => change (-1 : ℤ) = n at h; omega
  | coe m =>
    cases y with
    | bot => change (m : ℤ) = -1 at h; omega
    | coe n => change (m : ℤ) = n at h; rw [Nat.cast_inj.mp h]

theorem dim_eq_coe_of_ne_zero {c : DimEuler} (hc : c ≠ 0) : ∃ a : ℕ, c.dim = WithBot.some a := by
  cases c with
  | zero => exact absurd rfl hc
  | fin _ => exact ⟨0, rfl⟩
  | pos a _ => exact ⟨a + 1, rfl⟩

/-- The arithmetic of a diamond of two blowups in the same degree, at nonempty loci. -/
theorem diamond_same {c c' d d' : DimEuler} (hc : c ≠ 0) (hd : d ≠ 0) (h : c + c' = d + d') :
    ∃ x y, d + x = c' + c * qcls ∧ c + y = d' + d * qcls ∧ x + d * qcls = y + c * qcls := by
  obtain ⟨a, ha⟩ := dim_eq_coe_of_ne_zero hc
  obtain ⟨b, hb⟩ := dim_eq_coe_of_ne_zero hd
  have hdim : max (a : ℤ) (dz c'.dim) = max (b : ℤ) (dz d'.dim) := by
    have := congrArg (fun x => dz (DimEuler.dim x)) h
    simpa only [dim_add, ha, hb, dz_max, dz_some] using this
  have heul := congrArg DimEuler.euler h
  rw [map_add, map_add] at heul
  have hα := dz_ge c'.dim
  have hβ := dz_ge d'.dim
  have hw1 : dz (c' + c * qcls).dim = max (dz c'.dim) ((a : ℤ) + 2) := by
    rw [dim_add, dim_mul_qcls ha, dz_max, dz_some]; push_cast; rfl
  have hw2 : dz (d' + d * qcls).dim = max (dz d'.dim) ((b : ℤ) + 2) := by
    rw [dim_add, dim_mul_qcls hb, dz_max, dz_some]; push_cast; rfl
  set A := (max (dz c'.dim) ((a : ℤ) + 2)).toNat - 1 with hAdef
  set B := (max (dz d'.dim) ((b : ℤ) + 2)).toNat - 1 with hBdef
  have hA : (c' + c * qcls).dim = WithBot.some (A + 1) := dz_inj (by
    rw [hw1, dz_some]; push_cast; omega)
  have hB : (d' + d * qcls).dim = WithBot.some (B + 1) := dz_inj (by
    rw [hw2, dz_some]; push_cast; omega)
  have hAv : (A : ℤ) + 1 = max (dz c'.dim) ((a : ℤ) + 2) := by omega
  have hBv : (B : ℤ) + 1 = max (dz d'.dim) ((b : ℤ) + 2) := by omega
  have hpos : ∀ (n : ℕ) (e : ℤ), dz (pos n e).dim = (n : ℤ) + 1 := fun n e => by
    rw [dim_pos, dz_some]; push_cast; rfl
  refine ⟨pos A (euler (c' + c * qcls) - euler d), pos B (euler (d' + d * qcls) - euler c),
    ?_, ?_, ?_⟩
  · refine ext_dim_euler (dz_inj ?_) (by rw [map_add, euler_pos]; ring)
    rw [dim_add, dz_max, hb, dz_some, hpos, hA, dz_some]
    push_cast; omega
  · refine ext_dim_euler (dz_inj ?_) (by rw [map_add, euler_pos]; ring)
    rw [dim_add, dz_max, ha, dz_some, hpos, hB, dz_some]
    push_cast; omega
  · refine ext_dim_euler (dz_inj ?_) ?_
    · rw [dim_add, dim_add, dz_max, dz_max, hpos, hpos, dim_mul_qcls ha, dim_mul_qcls hb,
        dz_some, dz_some]
      push_cast; omega
    · simp only [map_add, map_mul, euler_pos, euler_qcls]
      linear_combination heul

/-- One blowup on classes in a degree `1 ≤ j ≤ k`. -/
def CStepLe (k : ℕ) (p q : DimEuler[X]) : Prop :=
  ∃ (j : ℕ) (c c' : DimEuler), 1 ≤ j ∧ j ≤ k ∧ c + c' = p.coeff j ∧
    q.coeff j = c' + c * qcls ∧ q.coeff (j - 1) = p.coeff (j - 1) + c ∧
    ∀ i, i ≠ j → i ≠ j - 1 → q.coeff i = p.coeff i

theorem cstepLe_stepRes {k : ℕ} (p : DimEuler[X]) {j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k)
    (c c' : DimEuler) (h : c + c' = p.coeff j) : CStepLe k p (stepRes p j c c') := by
  refine ⟨j, c, c', hj, hjk, h, ?_, ?_, fun i h1 h2 => ?_⟩
  · rw [coeff_stepRes _ hj, if_pos rfl]
  · rw [coeff_stepRes _ hj, if_neg (by omega), if_pos rfl]
  · rw [coeff_stepRes _ hj, if_neg h1, if_neg h2]

/-- An empty step does nothing. -/
theorem cstepLe_refl {k : ℕ} (hk : 1 ≤ k) (p : DimEuler[X]) : CStepLe k p p := by
  refine ⟨1, 0, p.coeff 1, le_rfl, hk, zero_add _, by rw [zero_mul, add_zero], ?_,
    fun _ _ _ => rfl⟩
  rw [add_zero]

theorem eq_of_cstep_zero {p q : DimEuler[X]} {j : ℕ} {c' : DimEuler} (hsplit : 0 + c' = p.coeff j)
    (hj : q.coeff j = c' + 0 * qcls) (hj1 : q.coeff (j - 1) = p.coeff (j - 1) + 0)
    (hi : ∀ i, i ≠ j → i ≠ j - 1 → q.coeff i = p.coeff i) : q = p := by
  ext i
  by_cases h1 : i = j
  · subst h1; rw [hj, zero_mul, add_zero, ← hsplit, zero_add]
  · by_cases h2 : i = j - 1
    · subst h2; rw [hj1, add_zero]
    · exact hi i h1 h2

/-- Two steps in different degrees, the second one degree lower, commute. -/
theorem cstep_adjacent {k : ℕ} {p p₁ p₂ : DimEuler[X]} {j : ℕ} {c c' d d' : DimEuler}
    (hj : 2 ≤ j) (hjk : j ≤ k)
    (h1s : c + c' = p.coeff j) (h1j : p₁.coeff j = c' + c * qcls)
    (h1j1 : p₁.coeff (j - 1) = p.coeff (j - 1) + c)
    (h1i : ∀ i, i ≠ j → i ≠ j - 1 → p₁.coeff i = p.coeff i)
    (h2s : d + d' = p.coeff (j - 1)) (h2j : p₂.coeff (j - 1) = d' + d * qcls)
    (h2j1 : p₂.coeff (j - 1 - 1) = p.coeff (j - 1 - 1) + d)
    (h2i : ∀ i, i ≠ j - 1 → i ≠ j - 1 - 1 → p₂.coeff i = p.coeff i) :
    ∃ q, CStepLe k p₁ q ∧ CStepLe k p₂ q := by
  refine ⟨stepRes p₁ (j - 1) d (d' + c), cstepLe_stepRes p₁ (by omega) (by omega) _ _
    (by rw [h1j1, ← h2s]; ac_rfl), j, c, c', by omega, hjk, ?_, ?_, ?_, fun i hi1 hi2 => ?_⟩
  · rw [h2i j (by omega) (by omega)]; exact h1s
  · rw [coeff_stepRes _ (by omega), if_neg (by omega), if_neg (by omega), h1j]
  · rw [coeff_stepRes _ (by omega), if_pos rfl, h2j]; ac_rfl
  · rw [coeff_stepRes _ (by omega), if_neg hi2]
    by_cases h3 : i = j - 1 - 1
    · subst h3
      rw [if_pos rfl, h1i _ (by omega) (by omega), h2j1]
    · rw [if_neg h3, h1i i hi1 hi2, h2i i hi2 h3]

/-- Two steps in degrees at least two apart commute. -/
theorem cstep_far {k : ℕ} {p p₁ p₂ : DimEuler[X]} {j j' : ℕ} {c c' d d' : DimEuler}
    (hj : 1 ≤ j) (hjk : j ≤ k) (hj' : 1 ≤ j') (hjk' : j' ≤ k) (hfar : j + 2 ≤ j' ∨ j' + 2 ≤ j)
    (h1s : c + c' = p.coeff j) (h1j : p₁.coeff j = c' + c * qcls)
    (h1j1 : p₁.coeff (j - 1) = p.coeff (j - 1) + c)
    (h1i : ∀ i, i ≠ j → i ≠ j - 1 → p₁.coeff i = p.coeff i)
    (h2s : d + d' = p.coeff j') (h2j : p₂.coeff j' = d' + d * qcls)
    (h2j1 : p₂.coeff (j' - 1) = p.coeff (j' - 1) + d)
    (h2i : ∀ i, i ≠ j' → i ≠ j' - 1 → p₂.coeff i = p.coeff i) :
    ∃ q, CStepLe k p₁ q ∧ CStepLe k p₂ q := by
  refine ⟨stepRes p₁ j' d d', cstepLe_stepRes p₁ hj' hjk' _ _
    (by rw [h1i j' (by omega) (by omega)]; exact h2s), j, c, c', hj, hjk, ?_, ?_, ?_,
    fun i hi1 hi2 => ?_⟩
  · rw [h2i j (by omega) (by omega)]; exact h1s
  · rw [coeff_stepRes _ hj', if_neg (by omega), if_neg (by omega), h1j]
  · rw [coeff_stepRes _ hj', if_neg (by omega), if_neg (by omega), h1j1,
      h2i _ (by omega) (by omega)]
  · rw [coeff_stepRes _ hj']
    by_cases h3 : i = j'
    · subst h3; rw [if_pos rfl, h2j]
    · by_cases h4 : i = j' - 1
      · subst h4; rw [if_neg h3, if_pos rfl, h2j1, h1i _ hi1 hi2]
      · rw [if_neg h3, if_neg h4, h1i i hi1 hi2, h2i i h3 h4]

/-- **The one-step diamond for blowups on classes.** -/
theorem cstepLe_diamond {k : ℕ} {p p₁ p₂ : DimEuler[X]} (h1 : CStepLe k p p₁)
    (h2 : CStepLe k p p₂) : ∃ q, CStepLe k p₁ q ∧ CStepLe k p₂ q := by
  obtain ⟨j, c, c', hj, hjk, h1s, h1j, h1j1, h1i⟩ := h1
  obtain ⟨j', d, d', hj', hjk', h2s, h2j, h2j1, h2i⟩ := h2
  by_cases hc : c = 0
  · subst hc
    have := eq_of_cstep_zero h1s h1j h1j1 h1i
    subst this
    exact ⟨p₂, ⟨j', d, d', hj', hjk', h2s, h2j, h2j1, h2i⟩, cstepLe_refl (by omega) p₂⟩
  by_cases hd : d = 0
  · subst hd
    have := eq_of_cstep_zero h2s h2j h2j1 h2i
    subst this
    exact ⟨p₁, cstepLe_refl (by omega) p₁, ⟨j, c, c', hj, hjk, h1s, h1j, h1j1, h1i⟩⟩
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · by_cases hadj : j' = j + 1
    · subst hadj
      obtain ⟨q, hq2, hq1⟩ := cstep_adjacent (p₁ := p₂) (p₂ := p₁) (j := j + 1) (by omega) hjk'
        h2s h2j h2j1 h2i (by simpa using h1s) (by simpa using h1j) (by simpa using h1j1)
        (by simpa using h1i)
      exact ⟨q, hq1, hq2⟩
    · exact cstep_far hj hjk hj' hjk' (Or.inl (by omega)) h1s h1j h1j1 h1i h2s h2j h2j1 h2i
  · subst heq
    obtain ⟨x, y, hx, hy, hxy⟩ := diamond_same hc hd (h1s.trans h2s.symm)
    refine ⟨stepRes p₁ j d x, cstepLe_stepRes p₁ hj hjk d x (by rw [h1j]; exact hx), j, c, y,
      hj, hjk, by rw [h2j]; exact hy, ?_, ?_, fun i hi1 hi2 => ?_⟩
    · rw [coeff_stepRes _ hj, if_pos rfl, hxy]
    · rw [coeff_stepRes _ hj, if_neg (by omega), if_pos rfl, h1j1, h2j1]; ac_rfl
    · rw [coeff_stepRes _ hj, if_neg hi1, if_neg hi2, h1i i hi1 hi2, h2i i hi1 hi2]
  · by_cases hadj : j = j' + 1
    · subst hadj
      exact cstep_adjacent (j := j' + 1) (by omega) hjk h1s h1j h1j1 h1i
        (by simpa using h2s) (by simpa using h2j) (by simpa using h2j1) (by simpa using h2i)
    · exact cstep_far hj hjk hj' hjk' (Or.inr (by omega)) h1s h1j h1j1 h1i h2s h2j h2j1 h2i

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

/-- `W` is a blowup of `U` of length `m` (Definition 4.7). -/
def Hyp4K.BlowupN (H : D.Hyp4K S) {n : ℕ} (m : ℕ) (U W : D.GObj S n) : Prop :=
  Generic.BlowupSteps H.IsBlowup m U W

theorem Hyp4K.cstepLe_of_isBlowup (H : D.Hyp4K S) {n : ℕ} {U W : D.GObj S n}
    (h : H.IsBlowup U W) : CStepLe n (H.gcls U) (H.gcls W) := by
  obtain ⟨j, hj, hjn, C, hC, hCU, h1, h2, h3⟩ := h
  have hsplit := H.kcls_sub_add (U.part ⟨j, hjn⟩) C hC hCU
  refine ⟨j, H.kcls ((U.part ⟨j, hjn⟩).sub C hC hCU),
    H.kcls ((U.part ⟨j, hjn⟩).sub _ ((U.part ⟨j, hjn⟩).tkDef.diff hC) Set.diff_subset), hj,
    by omega, ?_, ?_, ?_, ?_⟩
  · rw [H.coeff_gcls, H.cvN_of_lt U ⟨j, hjn⟩]; exact hsplit
  · rw [H.coeff_gcls, H.cvN_of_lt W ⟨j, hjn⟩, H.kcls_eq_of_iso h1, H.kcls_sum, H.kcls_prod,
      H.kcls_Q]
  · rw [H.coeff_gcls, H.coeff_gcls, H.cvN_of_lt W ⟨j - 1, by omega⟩,
      H.cvN_of_lt U ⟨j - 1, by omega⟩, H.kcls_eq_of_iso h2, H.kcls_sum]
  · intro i hi1 hi2
    rw [H.coeff_gcls, H.coeff_gcls]
    unfold Hyp4K.cvN
    split_ifs with hi
    · exact H.kcls_eq_of_iso (h3 ⟨i, hi⟩ hi1 hi2)
    · rfl

/-- A step on classes in a degree `≤ n` is realized by a blowup of an object of `Λ[≤ n]`. -/
theorem Hyp4K.exists_isBlowup_of_cstepLe (H : D.Hyp4K S) {n : ℕ} (U : D.GObj S n)
    {p : DimEuler[X]} (h : CStepLe n (H.gcls U) p) : ∃ W, H.IsBlowup U W ∧ H.gcls W = p := by
  classical
  obtain ⟨j, c, c', hj, hjk, hsplit, hcj, hcj1, hci⟩ := h
  have hjn : j < n + 1 := by omega
  rw [H.coeff_gcls, H.cvN_of_lt U ⟨j, hjn⟩] at hsplit
  obtain ⟨C, hC, hCU, hc, hc'⟩ := H.exists_sub (U.part ⟨j, hjn⟩) c c' hsplit
  let Uj := U.part ⟨j, hjn⟩
  let W : D.GObj S n := ⟨fun i =>
    if i.val = j then H.sum (Uj.sub (Uj.carrier \ C) (Uj.tkDef.diff hC) Set.diff_subset)
      ((Uj.sub C hC hCU).prod H.Q)
    else if i.val = j - 1 then H.sum (U.part i) (Uj.sub C hC hCU) else U.part i⟩
  have hW1 : W.part ⟨j, hjn⟩ = H.sum (Uj.sub (Uj.carrier \ C) (Uj.tkDef.diff hC)
      Set.diff_subset) ((Uj.sub C hC hCU).prod H.Q) := if_pos rfl
  have hW2 : W.part ⟨j - 1, by omega⟩ = H.sum (U.part ⟨j - 1, by omega⟩) (Uj.sub C hC hCU) := by
    show (if j - 1 = j then _ else _) = _
    rw [if_neg (by omega), if_pos rfl]
  have hW3 : ∀ i : Fin (n + 1), i.val ≠ j → i.val ≠ j - 1 → W.part i = U.part i :=
    fun i h1 h2 => by show (if _ then _ else _) = _; rw [if_neg h1, if_neg h2]
  refine ⟨W, ⟨j, hj, hjn, C, hC, hCU, ?_, ?_, fun i h1 h2 => ?_⟩, ?_⟩
  · rw [hW1]; exact KObj.Iso.refl _
  · rw [hW2]; exact KObj.Iso.refl _
  · rw [hW3 i h1 h2]; exact KObj.Iso.refl _
  · ext i
    rw [H.coeff_gcls]
    by_cases h1 : i = j
    · subst h1
      rw [hcj, H.cvN_of_lt W ⟨i, hjn⟩, hW1, H.kcls_sum, H.kcls_prod, H.kcls_Q, hc, hc']
    · by_cases h2 : i = j - 1
      · subst h2
        rw [hcj1, H.cvN_of_lt W ⟨j - 1, by omega⟩, hW2, H.kcls_sum, hc, H.coeff_gcls,
          H.cvN_of_lt U ⟨j - 1, by omega⟩]
      · rw [hci i h1 h2, H.coeff_gcls]
        unfold Hyp4K.cvN
        split_ifs with hi
        · rw [hW3 ⟨i, hi⟩ h1 h2]
        · rfl

theorem Hyp4K.csteps_of_blowupN (H : D.Hyp4K S) {n : ℕ} : ∀ {m : ℕ} {U W : D.GObj S n},
    H.BlowupN m U W → Generic.BlowupSteps (CStepLe n) m (H.gcls U) (H.gcls W)
  | 0, U, W, h => by
    have he : U = W := h
    subst he; rfl
  | m + 1, U, W, h => by
    obtain ⟨X, hX, tail⟩ := h
    exact ⟨H.gcls X, H.cstepLe_of_isBlowup hX, H.csteps_of_blowupN tail⟩

theorem Hyp4K.exists_blowupN_of_csteps (H : D.Hyp4K S) {n : ℕ} : ∀ {m : ℕ} (U : D.GObj S n)
    {q : DimEuler[X]}, Generic.BlowupSteps (CStepLe n) m (H.gcls U) q →
      ∃ W, H.BlowupN m U W ∧ H.gcls W = q
  | 0, U, q, h => ⟨U, rfl, h⟩
  | m + 1, U, q, h => by
    obtain ⟨p', hs, tail⟩ := h
    obtain ⟨W', hW', e⟩ := H.exists_isBlowup_of_cstepLe U hs
    rw [← e] at tail
    obtain ⟨W, hW, eW⟩ := H.exists_blowupN_of_csteps W' tail
    exact ⟨W, ⟨W', hW', hW⟩, eW⟩

/-- **Lemma 4.13.** If `[U] = [V]` in `Λ[≤ k]` and `U₁`, `V₁` are blowups of `U`, `V` of lengths
`m`, `n`, then `U₁`, `V₁` have blowups `U₂`, `V₂` of lengths `n`, `m` with `[U₂] = [V₂]`. -/
theorem Hyp4K.lemma_4_13 (H : D.Hyp4K S) {k : ℕ} {U V U₁ V₁ : D.GObj S k} (huv : U.Iso V)
    {m n : ℕ} (hU : H.BlowupN m U U₁) (hV : H.BlowupN n V V₁) :
    ∃ U₂ V₂, H.BlowupN n U₁ U₂ ∧ H.BlowupN m V₁ V₂ ∧ U₂.Iso V₂ := by
  have h1 := H.csteps_of_blowupN hU
  have h2 := H.csteps_of_blowupN hV
  rw [← (H.giso_iff U V).mp huv] at h2
  obtain ⟨q, hq1, hq2⟩ := Generic.blowup_exact_grid (CStepLe k) cstepLe_diamond h1 h2
  obtain ⟨U₂, hU₂, e1⟩ := H.exists_blowupN_of_csteps U₁ hq1
  obtain ⟨V₂, hV₂, e2⟩ := H.exists_blowupN_of_csteps V₁ hq2
  exact ⟨U₂, V₂, hU₂, hV₂, (H.giso_iff U₂ V₂).mpr (e1.trans e2.symm)⟩

end TKVFModel

end PseudoExp.Section2
