module

public import PseudoExpSection2.GenericPoint
public import PseudoExpSection2.QECore
public import PseudoExpSection2.Substructures
public import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# The extension in the proof of (*): `HasNewPointExtension`

The proof of statement (*) in Lemma 2.20 needs an elementary extension `N` of a model `M` of `TKVF`
with a point of `𝔪(N)` outside `dcl_T(K(N) ∪ Δ(N) ∪ M)` (`TKVFModel.HasNewPointExtension`). This
file constructs it (`TKVFModel.hasNewPointExtension`), following the paper:

1. `M = 𝕄₀ ≼ 𝕄₁ ≼ ⋯`, each `𝕄ₙ₊₁` an `|𝕄ₙ|⁺`-saturated elementary extension, and `𝕄_ω` their
   union (generalized Euler's direct limit of elementary embeddings);
2. open discs `𝔟₀ = 𝔪 ⊇ 𝔟₁ ⊇ ⋯`, with `𝔟ₙ₊₁` defined in `𝕄ₙ₊₁` and containing no point of `𝕄ₙ`;
3. a common point `x` of the discs in a saturated elementary extension `𝕍` of `𝕄_ω`; `x ∉ 𝕄_ω`;
4. the `L_T`-closure `N` of `𝕄_ω ∪ {x}` in `𝕍` is an immediate extension of `𝕄_ω`;
5. so `N` is closed under `vv`, `ac`, `π`, `exp`, `log`, it is a model of `TKVF` with
   `K(N) = K(𝕄_ω)` and the same `π`, and `𝕄_ω ≼ N` by Theorem 2.13.

**Difference from the paper in step 4.** The paper gets immediacy from Yin I, Corollary 3.16:
`rv` of an `𝕄_ω`-definable function is eventually constant on the discs. Here each disc `𝔟ₙ₊₁` is
chosen, by the saturation of `𝕄ₙ₊₁`, so that `rv ∘ t` is constant on `𝔟ₙ₊₁` for every `L_T`-term
`t` with parameters in `𝕄ₙ` (`exists_next`). The type of such a disc is finitely satisfiable
because every open disc contains a smaller one on which `rv ∘ t` is constant
(`exists_subDisc_rv`): `t` is continuous on a subinterval (the monotonicity theorem, the cited
hypothesis `TermContinuity`), and `rv` is locally constant away from `0`. Then `rv(t(x, m))` is
`rv(t(dₙ₊₁, m))` for parameters `m` in `𝕄ₙ`, where `dₙ₊₁ ∈ 𝕄_ω` is the center of `𝔟ₙ₊₁`.
Corollary 3.16 and the valuation and residue properties are not needed.

Cited inputs: `TermContinuity` (van den Dries 1998, Chapter 3, (1.2)) and the cited hypotheses of
Theorem 2.13 (`TConvexQE`, `ResidualStep`, `ValuationalStep`), for the elementarity in step 5.
-/

set_option linter.style.haveILetI false

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 Cardinal

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

/-! ### Open discs and `rv` in a model of `TKVF` -/

/-- `ε`-`δ` continuity of `g` at every point of the open interval `(a, b)`. -/
@[expose] def ContOnIoo {X : Type*} [Field X] [LinearOrder X] (g : X → X) (a b : X) : Prop :=
  ∀ y, a < y → y < b → ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ y', |y' - y| < δ → |g y' - g y| < ε

namespace TKVFModel

variable (D : TKVFModel hT hexp M)

/-- `y` lies in the open disc `b(d, r) = {y | |vv((y - d)/r)| < 1}`. -/
@[expose] def InDisc (y d r : M) : Prop := |D.vv ((y - d) / r)| < 1

/-- `rv(u) = rv(u')`. -/
@[expose] def RVEq (u u' : M) : Prop := (u = 0 ∧ u' = 0) ∨ (u ≠ 0 ∧ |D.vv ((u' - u) / u)| < 1)

/-- `b(d', r') ⊆ b(d, r)`, through the center and the radius, with `r' ≠ 0`. -/
@[expose] def SubDisc (d' r' d r : M) : Prop :=
  r' ≠ 0 ∧ D.InDisc d' d r ∧ |D.vv r'| ≤ |D.vv r|

theorem abs_vv_le_of_abs_le {a b : M} (h : |a| ≤ |b|) : |D.vv a| ≤ |D.vv b| := by
  rw [← D.toSignedValuedData.vv_abs, ← D.toSignedValuedData.vv_abs]
  exact D.vv_mono h

theorem inDisc_self (d r : M) : D.InDisc d d r := by
  rw [InDisc, sub_self, zero_div, D.vv_zero, abs_zero]
  exact zero_lt_one

theorem subDisc_refl {d r : M} (hr : r ≠ 0) : D.SubDisc d r d r :=
  ⟨hr, D.inDisc_self d r, le_rfl⟩

theorem SubDisc.ne_zero {D : TKVFModel hT hexp M} {d' r' d r : M} (h : D.SubDisc d' r' d r) :
    r ≠ 0 := by
  rintro rfl
  have h1 := h.2.2
  rw [D.vv_zero, abs_zero] at h1
  exact absurd (le_antisymm h1 (abs_nonneg _)) (abs_ne_zero.mpr (D.vv_ne_zero _ h.1))

theorem SubDisc.inDisc {D : TKVFModel hT hexp M} {d' r' d r y : M} (h : D.SubDisc d' r' d r)
    (hy : D.InDisc y d' r') : D.InDisc y d r := by
  have hr := h.ne_zero
  obtain ⟨hr', hd', hle⟩ := h
  have hvr : 0 < |D.vv r| := abs_pos.mpr (D.vv_ne_zero r hr)
  unfold InDisc at *
  have e : (y - d) / r = (y - d') / r' * (r' / r) + (d' - d) / r := by
    field_simp
    ring
  rw [e]
  refine lt_of_le_of_lt (D.toSignedValuedData.abs_vv_add_le _ _) (max_lt ?_ hd')
  rw [D.vv_mul, abs_mul, D.toSignedValuedData.vv_div hr, abs_div]
  have h1 : |D.vv r'| / |D.vv r| ≤ 1 := (div_le_one hvr).mpr hle
  calc |D.vv ((y - d') / r')| * (|D.vv r'| / |D.vv r|) ≤ |D.vv ((y - d') / r')| * 1 :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ < 1 := by rw [mul_one]; exact hy

theorem SubDisc.trans {D : TKVFModel hT hexp M} {d₂ r₂ d₁ r₁ d r : M}
    (h₂ : D.SubDisc d₂ r₂ d₁ r₁) (h₁ : D.SubDisc d₁ r₁ d r) : D.SubDisc d₂ r₂ d r :=
  ⟨h₂.1, h₁.inDisc h₂.2.1, h₂.2.2.trans h₁.2.2⟩

theorem vv_ac_eq_of_abs_vv_div_lt {u u' : M} (hu : u ≠ 0) (h : |D.vv ((u' - u) / u)| < 1) :
    D.vv u' = D.vv u ∧ D.ac u' = D.ac u := by
  have e : u' = u * (1 + (u' - u) / u) := by
    field_simp
    ring
  rw [e, D.vv_mul, D.toSignedValuedData.vv_one_add h, mul_one, D.ac_mul,
    D.toSignedValuedData.ac_one_add h, mul_one]
  exact ⟨rfl, rfl⟩

/-- Equal `rv` gives equal `vv` and `ac`. -/
theorem RVEq.vv_ac {D : TKVFModel hT hexp M} {u u' : M} (h : D.RVEq u u') :
    D.vv u' = D.vv u ∧ D.ac u' = D.ac u := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hu, h⟩
  · exact ⟨rfl, rfl⟩
  · exact D.vv_ac_eq_of_abs_vv_div_lt hu h

theorem rvEq_of_rvEq_of_rvEq {a b c : M} (hab : D.RVEq a b) (hac : D.RVEq a c) : D.RVEq b c := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨ha, hb⟩
  · rcases hac with ⟨-, rfl⟩ | ⟨ha', -⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd rfl ha'
  · rcases hac with ⟨rfl, -⟩ | ⟨-, hc⟩
    · exact absurd rfl ha
    · have hb0 : b ≠ 0 := by
        rintro rfl
        rw [zero_sub, neg_div, div_self ha, D.toSignedValuedData.vv_neg, D.toSignedValuedData.vv_one,
          abs_neg, abs_one] at hb
        exact lt_irrefl _ hb
      refine Or.inr ⟨hb0, ?_⟩
      have hvb : D.vv b = D.vv a := (D.vv_ac_eq_of_abs_vv_div_lt ha hb).1
      have e : (c - b) / b = ((c - a) / a + -((b - a) / a)) * (a / b) := by
        field_simp
        ring
      rw [e, D.vv_mul, abs_mul, D.toSignedValuedData.vv_div hb0, hvb,
        div_self (D.vv_ne_zero a ha), abs_one, mul_one]
      have h1 := D.toSignedValuedData.abs_vv_add_le ((c - a) / a) (-((b - a) / a))
      rw [D.toSignedValuedData.vv_neg, abs_neg] at h1
      exact lt_of_le_of_lt h1 (max_lt hc hb)

/-- A small positive point: `η = π(2)⁻¹`, with `|vv η| = 1/2`. -/
theorem exists_eta : ∃ η : M, 0 < η ∧ |D.vv η| < 1 := by
  have h2 : (2 : M) ∈ D.K := ofNat_mem D.K 2
  have hv := D.vv_π 2 h2 two_ne_zero
  have hπ0 : D.π 2 ≠ 0 := D.toSignedValuedData.π_ne_zero h2 two_ne_zero
  have hπpos : 0 < D.π 2 := by
    rcases lt_or_gt_of_ne hπ0 with h | h
    · have := D.toSignedValuedData.vv_neg_of_neg h
      rw [hv] at this
      norm_num at this
    · exact h
  refine ⟨(D.π 2)⁻¹, inv_pos.mpr hπpos, ?_⟩
  rw [D.toSignedValuedData.vv_inv hπ0, hv]
  norm_num

/-- Every open disc has a subdisc avoiding a given point. -/
theorem exists_subDisc_avoid {d r : M} (hr : r ≠ 0) (c : M) :
    ∃ d' r', D.SubDisc d' r' d r ∧ ¬ D.InDisc c d' r' := by
  by_cases hc : D.InDisc c d r
  · obtain ⟨η, hη, hvη⟩ := D.exists_eta
    have hη0 : η ≠ 0 := hη.ne'
    refine ⟨c + r * η, r * η, ⟨mul_ne_zero hr hη0, ?_, ?_⟩, ?_⟩
    · unfold InDisc at *
      have e : (c + r * η - d) / r = (c - d) / r + η := by
        field_simp
        ring
      rw [e]
      exact lt_of_le_of_lt (D.toSignedValuedData.abs_vv_add_le _ _) (max_lt hc hvη)
    · rw [D.vv_mul, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hvη.le
    · unfold InDisc
      have e : (c - (c + r * η)) / (r * η) = -1 := by
        field_simp
        ring
      rw [e, D.toSignedValuedData.vv_neg, D.toSignedValuedData.vv_one, abs_neg, abs_one]
      exact lt_irrefl 1
  · exact ⟨d, r, D.subDisc_refl hr, hc⟩

/-- Every open disc has a subdisc on which `rv ∘ g` is constant, if `g` is continuous on a
subinterval of every interval: `rv` is locally constant away from `0`. -/
theorem exists_subDisc_rv {d r : M} (hr : r ≠ 0) (g : M → M)
    (hg : ∀ a b, a < b → ∃ a' b', a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ ContOnIoo g a' b') :
    ∃ d' r', D.SubDisc d' r' d r ∧ ∀ y, D.InDisc y d' r' → D.RVEq (g d') (g y) := by
  obtain ⟨η, hη, hvη⟩ := D.exists_eta
  set ε₀ := |r| * η with hε₀
  have hε₀pos : 0 < ε₀ := mul_pos (abs_pos.mpr hr) hη
  obtain ⟨a', b', ha', hab', hb', hcont⟩ := hg (d - ε₀) (d + ε₀) (by linarith)
  have hin : ∀ y, a' < y → y < b' → D.InDisc y d r := by
    intro y h1 h2
    have hy : |(y - d) / r| ≤ |η| := by
      rw [abs_div, abs_of_pos hη, div_le_iff₀ (abs_pos.mpr hr), abs_le]
      constructor <;> linarith
    exact lt_of_le_of_lt (D.abs_vv_le_of_abs_le hy) hvη
  have hrad : ∀ δ, 0 < δ → δ ≤ ε₀ → |D.vv δ| ≤ |D.vv r| := by
    intro δ hδ hδε
    have h1 : |δ| ≤ |r * η| := by
      rw [abs_of_pos hδ, abs_mul, abs_of_pos hη]
      exact hδε
    calc |D.vv δ| ≤ |D.vv (r * η)| := D.abs_vv_le_of_abs_le h1
      _ = |D.vv r| * |D.vv η| := by rw [D.vv_mul, abs_mul]
      _ ≤ |D.vv r| := mul_le_of_le_one_right (abs_nonneg _) hvη.le
  have hball : ∀ y y₁ δ, 0 < δ → D.InDisc y y₁ δ → |y - y₁| < δ := by
    intro y y₁ δ hδ h
    have := D.toSignedValuedData.abs_lt_one_of_abs_vv_lt_one h
    rwa [abs_div, abs_of_pos hδ, div_lt_one hδ] at this
  by_cases hz : ∃ y₁, a' < y₁ ∧ y₁ < b' ∧ g y₁ ≠ 0
  · obtain ⟨y₁, h1, h2, hg1⟩ := hz
    obtain ⟨δ, hδ, hδc⟩ := hcont y₁ h1 h2 (|g y₁| * η) (mul_pos (abs_pos.mpr hg1) hη)
    set δ' := min δ (min (y₁ - a') (min (b' - y₁) ε₀))
    have hδ'pos : 0 < δ' := lt_min hδ (lt_min (by linarith) (lt_min (by linarith) hε₀pos))
    refine ⟨y₁, δ', ⟨hδ'pos.ne', hin y₁ h1 h2, hrad δ' hδ'pos ?_⟩, fun y hy => Or.inr ⟨hg1, ?_⟩⟩
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    · have hyy := hball y y₁ δ' hδ'pos hy
      have hlt := hδc y (lt_of_lt_of_le hyy (min_le_left _ _))
      have h3 : |(g y - g y₁) / g y₁| ≤ |η| := by
        rw [abs_div, abs_of_pos hη, div_le_iff₀ (abs_pos.mpr hg1)]
        linarith
      exact lt_of_le_of_lt (D.abs_vv_le_of_abs_le h3) hvη
  · push Not at hz
    have h1 : a' < (a' + b') / 2 := by linarith
    have h2 : (a' + b') / 2 < b' := by linarith
    set δ' := min ((b' - a') / 2) ε₀
    have hδ'pos : 0 < δ' := lt_min (by linarith) hε₀pos
    refine ⟨(a' + b') / 2, δ', ⟨hδ'pos.ne', hin _ h1 h2, hrad δ' hδ'pos (min_le_right _ _)⟩,
      fun y hy => Or.inl ⟨hz _ h1 h2, ?_⟩⟩
    have hyy := lt_of_lt_of_le (hball y _ δ' hδ'pos hy) (min_le_left _ _)
    rw [abs_lt] at hyy
    exact hz y (by linarith) (by linarith)

/-- The requirements on a subdisc: avoid a point (`inl`), or make `rv ∘ g` constant (`inr`). -/
@[expose] def ReqSat (q : M ⊕ (M → M)) (d r : M) : Prop :=
  match q with
  | .inl c => ¬ D.InDisc c d r
  | .inr g => ∀ y, D.InDisc y d r → D.RVEq (g d) (g y)

theorem ReqSat.mono {q : M ⊕ (M → M)} {d₁ r₁ d₂ r₂ : M} (h : D.ReqSat q d₁ r₁)
    (hs : D.SubDisc d₂ r₂ d₁ r₁) : D.ReqSat q d₂ r₂ := by
  cases q with
  | inl c => exact fun hc => h (hs.inDisc hc)
  | inr g =>
    intro y hy
    exact D.rvEq_of_rvEq_of_rvEq (h d₂ hs.2.1) (h y (hs.inDisc hy))

/-- Finitely many requirements are met on one subdisc. -/
theorem exists_subDisc_reqs (l : List (M ⊕ (M → M)))
    (hl : ∀ g, Sum.inr g ∈ l → ∀ a b, a < b → ∃ a' b', a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ ContOnIoo g a' b')
    {d r : M} (hr : r ≠ 0) : ∃ d' r', D.SubDisc d' r' d r ∧ ∀ q ∈ l, D.ReqSat q d' r' := by
  induction l with
  | nil => exact ⟨d, r, D.subDisc_refl hr, fun q hq => absurd hq List.not_mem_nil⟩
  | cons q l ih =>
    obtain ⟨d₁, r₁, h₁, hl₁⟩ := ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))
    have hq : ∃ d₂ r₂, D.SubDisc d₂ r₂ d₁ r₁ ∧ D.ReqSat q d₂ r₂ := by
      cases q with
      | inl c => exact D.exists_subDisc_avoid h₁.1 c
      | inr g => exact D.exists_subDisc_rv h₁.1 g (hl g List.mem_cons_self)
    obtain ⟨d₂, r₂, h₂, hq₂⟩ := hq
    refine ⟨d₂, r₂, h₂.trans h₁, fun q' hq' => ?_⟩
    rcases List.mem_cons.mp hq' with rfl | hq'
    · exact hq₂
    · exact (hl₁ q' hq').mono D h₂

end TKVFModel

/-! ### Formulas for discs and `rv` -/

section DiscFormulas

variable (F : OrderedFieldTerms L) {V : Type*}

/-- `y ∈ b(d, r)`: `|vv((y - d) r⁻¹)| < 1`. -/
@[expose] def inDiscF (y d r : (LTK L).Term V) : (LTK L).Formula V :=
  absLtOneF F (appT TKFunctions.vv (mulT F (subT F y d) (invT F r)))

/-- `|vv(r' r⁻¹)| < 1`. -/
@[expose] def smallerF (r' r : (LTK L).Term V) : (LTK L).Formula V :=
  absLtOneF F (appT TKFunctions.vv (mulT F r' (invT F r)))

/-- `rv(u) = rv(u')`. -/
@[expose] def rvSameF (u u' : (LTK L).Term V) : (LTK L).Formula V :=
  (Term.equal u (zeroT F) ⊓ Term.equal u' (zeroT F)) ⊔
    (neZeroF F u ⊓ absLtOneF F (appT TKFunctions.vv (mulT F (subT F u' u) (invT F u))))

/-- An `L_T`-term with its variables replaced by `L_TK`-terms. -/
@[expose] def liftTerm {β : Type*} (t : L.Term β) (σ : β → (LTK L).Term V) : (LTK L).Term V :=
  ((LHom.sumInl : L →ᴸ LTK L).onTerm t).subst σ

/-- A formula in the variables `α ⊕ Fin n` as a formula over `α` in `n` bound variables. -/
@[expose] noncomputable def nVar {α : Type*} {n : ℕ} (φ : (LTK L).Formula (α ⊕ Fin n)) :
    (LTK L).BoundedFormula α n :=
  BoundedFormula.relabel id φ

end DiscFormulas

theorem realize_nVar {α : Type*} {n : ℕ} {N : Type*} [(LTK L).Structure N]
    (φ : (LTK L).Formula (α ⊕ Fin n)) (v : α → N) (xs : Fin n → N) :
    (nVar φ).Realize v xs ↔ φ.Realize (Sum.elim v xs) := by
  rw [nVar, BoundedFormula.realize_relabel, Formula.Realize]
  refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) ?_ (Subsingleton.elim _ _))
  funext z
  cases z <;> rfl

namespace TKVFModel

variable (D : TKVFModel hT hexp M) {V : Type*}

theorem realize_inDiscF (y d r : (LTK L).Term V) (w : V → M) :
    letI := D.toLTKStructure
    (inDiscF hT.terms y d r).Realize w ↔ D.InDisc (y.realize w) (d.realize w) (r.realize w) := by
  letI := D.toLTKStructure
  rw [inDiscF, realize_absLtOneF D.interprets_terms, realize_appT, realize_mulT D.interprets_terms,
    realize_subT D.interprets_terms, realize_invT D.interprets_terms, InDisc, div_eq_mul_inv]
  rfl

theorem realize_smallerF (r' r : (LTK L).Term V) (w : V → M) :
    letI := D.toLTKStructure
    (smallerF hT.terms r' r).Realize w ↔ |D.vv (r'.realize w / r.realize w)| < 1 := by
  letI := D.toLTKStructure
  rw [smallerF, realize_absLtOneF D.interprets_terms, realize_appT, realize_mulT D.interprets_terms,
    realize_invT D.interprets_terms, div_eq_mul_inv]
  rfl

theorem realize_rvSameF (u u' : (LTK L).Term V) (w : V → M) :
    letI := D.toLTKStructure
    (rvSameF hT.terms u u').Realize w ↔ D.RVEq (u.realize w) (u'.realize w) := by
  letI := D.toLTKStructure
  rw [rvSameF, Formula.realize_sup, Formula.realize_inf, Formula.realize_inf, Formula.realize_equal,
    Formula.realize_equal, realize_zeroT D.interprets_terms, realize_neZeroF D.interprets_terms,
    realize_absLtOneF D.interprets_terms, realize_appT, realize_mulT D.interprets_terms,
    realize_subT D.interprets_terms, realize_invT D.interprets_terms, RVEq, div_eq_mul_inv]
  rfl

theorem realize_liftTerm {β : Type*} (t : L.Term β) (σ : β → (LTK L).Term V) (w : V → M) :
    letI := D.toLTKStructure
    (liftTerm t σ).realize w = t.realize (fun b => (σ b).realize w) := by
  letI := D.toLTKStructure
  rw [liftTerm, Term.realize_subst, LHom.realize_onTerm]

end TKVFModel

/-! ### The cited monotonicity theorem -/

/-- **Cited hypothesis** (van den Dries 1998, *Tame topology and o-minimal structures*, Chapter 3,
(1.2), the monotonicity theorem, used through a direct consequence): in a model of `T`, a function
of one variable given by an `L_T`-term with parameters is continuous on some open subinterval of
every nonempty open interval. The monotonicity theorem gives finitely many points splitting the
interval into open intervals on each of which the function is constant or strictly monotone and
continuous. -/
@[expose] def TermContinuity (hT : Hypogenous T E) : Prop :=
  ∀ (A : Type u) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A], A ⊨ T →
    InterpretsOrderedFieldTerms (A := A) hT.terms →
    ∀ {β : Type u} (t : L.Term (Option β)) (m : β → A) (a b : A), a < b →
      ∃ a' b', a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧
        ∀ y, a' < y → y < b' → ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ y', |y' - y| < δ →
          |t.realize (fun o => o.elim y' m) - t.realize (fun o => o.elim y m)| < ε

/-! ### Reading a model of `TKVF` as a `TKVFModel` -/

theorem structure_ext {L' : Language} {X : Type*} (S₁ S₂ : L'.Structure X)
    (hf : ∀ {n} (f : L'.Functions n) (xs : Fin n → X), @funMap L' X S₁ n f xs = @funMap L' X S₂ n f xs)
    (hr : ∀ {n} (r : L'.Relations n) (xs : Fin n → X), @RelMap L' X S₁ n r xs ↔ @RelMap L' X S₂ n r xs) :
    S₁ = S₂ := by
  cases S₁
  cases S₂
  congr
  · funext n f xs
    exact hf f xs
  · funext n r xs
    exact propext (hr r xs)

theorem fin1_eq_vec {X : Type*} (xs : Fin 1 → X) : xs = ![xs 0] := by
  funext i
  fin_cases i
  rfl

/-- The `L_TK`-structure of a `TKVFModel` whose data are those of a given structure is that
structure. -/
theorem TKVFModel.toLTKStructure_eq {X : Type u} [Field X] [LinearOrder X] [IsStrictOrderedRing X]
    [TopologicalSpace X] [OrderTopology X] [S : (LTK L).Structure X] [L.Structure X]
    [(LHom.sumInl : L →ᴸ LTK L).IsExpansionOn X] (D : TKVFModel hT hexp X) (hD : D.Matches) :
    D.toLTKStructure = S := by
  refine structure_ext _ _ (fun {n} f xs => ?_) (fun {n} r xs => ?_)
  · rcases f with f | s
    · exact (LHom.map_onFunction (LHom.sumInl : L →ᴸ LTK L) f xs).symm
    · cases s <;>
      first
      | (show D.vv (xs 0) = _; rw [hD.vv_eq, tkFun, ← fin1_eq_vec]; rfl)
      | (show D.ac (xs 0) = _; rw [hD.ac_eq, tkFun, ← fin1_eq_vec]; rfl)
      | (show D.π (xs 0) = _; rw [hD.π_eq, tkFun, ← fin1_eq_vec]; rfl)
      | (show D.exp (xs 0) = _; rw [hD.exp_eq, tkFun, ← fin1_eq_vec]; rfl)
      | (show D.log (xs 0) = _; rw [hD.log_eq, tkFun, ← fin1_eq_vec]; rfl)
  · rcases r with r | k
    · exact iff_of_eq (LHom.map_onRelation (LHom.sumInl : L →ᴸ LTK L) r xs).symm
    · cases k
      show xs 0 ∈ D.K ↔ _
      rw [hD.K_iff, tkK, ← fin1_eq_vec]
      rfl

/-- Every model of `TKVF` carries a `TKVFModel` whose `L_TK`-structure is the given one. -/
theorem exists_tkvfModel {X : Type u} [S : (LTK L).Structure X] (hX : X ⊨ TKVF hT Texp) :
    ∃ (_ : L.Structure X) (_ : Field X) (_ : LinearOrder X) (_ : IsStrictOrderedRing X)
      (_ : TopologicalSpace X) (_ : OrderTopology X) (DX : TKVFModel hT hexp X),
      DX.toLTKStructure = S := by
  let _ : L.Structure X := (LHom.sumInl : L →ᴸ LTK L).reduct X
  obtain ⟨_, _, _, hF⟩ := hasOrderedFieldStructure_of_models_TKVF hT hX
  let _ : TopologicalSpace X := Preorder.topology X
  have : OrderTopology X := ⟨rfl⟩
  have hP := (models_TKVF_iff_props hT Texp hF).mp hX
  let DX := TKVFModel.ofProps hT hexp hF hP
  exact ⟨_, _, _, _, _, this, DX, DX.toLTKStructure_eq (TKVFModel.ofProps_matches hT hexp hF hP)⟩


/-! ### The type of the next disc -/

/-- `t(z, v)`: an `L_T`-term in the variable `none` with parameters `some a ↦ v a`. -/
@[expose] def evalOpt {X : Type*} [L.Structure X] {α : Type*} (t : L.Term (Option α)) (z : X)
    (v : α → X) : X :=
  t.realize (fun o => o.elim z v)

section StageFormulas

variable (F : OrderedFieldTerms L) {α : Type u}

/-- The `L_TK`-term `t(z, p)`. -/
@[expose] def optTerm {V : Type*} (t : L.Term (Option α)) (z : (LTK L).Term V)
    (p : α → (LTK L).Term V) : (LTK L).Term V :=
  liftTerm t (fun o => o.elim z p)

/-- The formulas of the type of the next disc `b(d', r')` (the bound variables `0`, `1`) over a
disc `b(d, r)` with parameters in `α`: `none`, the new disc lies in `b(d, r)` with a smaller
radius; `some (inl c)`, it avoids `c`; `some (inr t)`, `rv ∘ t(·, params)` is constant on it. -/
@[expose] noncomputable def stageF (d r : α) :
    Option (α ⊕ L.Term (Option α)) → (LTK L).BoundedFormula α 2
  | none => nVar (neZeroF F (Term.var (Sum.inr 1)) ⊓
      inDiscF F (Term.var (Sum.inr 0)) (Term.var (Sum.inl d)) (Term.var (Sum.inl r)) ⊓
      smallerF F (Term.var (Sum.inr 1)) (Term.var (Sum.inl r)))
  | some (.inl c) => nVar
      (inDiscF F (Term.var (Sum.inl c)) (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))).not
  | some (.inr t) => nVar (Formula.iAlls (Fin 1)
      ((inDiscF F (Term.var (Sum.inr 0)) (Term.var (Sum.inl (Sum.inr 0)))
        (Term.var (Sum.inl (Sum.inr 1)))).imp
      (rvSameF F (optTerm t (Term.var (Sum.inl (Sum.inr 0))) (fun a => Term.var (Sum.inl (Sum.inl a))))
        (optTerm t (Term.var (Sum.inr 0)) (fun a => Term.var (Sum.inl (Sum.inl a)))))))

end StageFormulas

namespace TKVFModel

variable (D : TKVFModel hT hexp M) {α : Type u}

theorem realize_optTerm {V : Type*} (t : L.Term (Option α)) (z : (LTK L).Term V)
    (p : α → (LTK L).Term V) (w : V → M) :
    letI := D.toLTKStructure
    (optTerm t z p).realize w = evalOpt t (z.realize w) (fun a => (p a).realize w) := by
  letI := D.toLTKStructure
  rw [optTerm, realize_liftTerm, evalOpt]
  congr 1
  funext o
  cases o <;> rfl

theorem realize_stageF_none (d r : α) (v : α → M) (xs : Fin 2 → M) :
    letI := D.toLTKStructure
    (stageF hT.terms d r none).Realize v xs ↔
      xs 1 ≠ 0 ∧ D.InDisc (xs 0) (v d) (v r) ∧ |D.vv (xs 1 / v r)| < 1 := by
  letI := D.toLTKStructure
  rw [stageF, realize_nVar, Formula.realize_inf, Formula.realize_inf,
    realize_neZeroF D.interprets_terms, realize_inDiscF, realize_smallerF]
  simp only [Term.realize_var, Sum.elim_inl, Sum.elim_inr, and_assoc]

theorem realize_stageF_inl (d r c : α) (v : α → M) (xs : Fin 2 → M) :
    letI := D.toLTKStructure
    (stageF hT.terms d r (some (.inl c))).Realize v xs ↔ ¬ D.InDisc (v c) (xs 0) (xs 1) := by
  letI := D.toLTKStructure
  rw [stageF, realize_nVar, Formula.realize_not, realize_inDiscF]
  simp only [Term.realize_var, Sum.elim_inl, Sum.elim_inr]

theorem realize_stageF_inr (d r : α) (t : L.Term (Option α)) (v : α → M) (xs : Fin 2 → M) :
    letI := D.toLTKStructure
    (stageF hT.terms d r (some (.inr t))).Realize v xs ↔
      ∀ y, D.InDisc y (xs 0) (xs 1) → D.RVEq (evalOpt t (xs 0) v) (evalOpt t y v) := by
  letI := D.toLTKStructure
  rw [stageF, realize_nVar, Formula.realize_iAlls]
  constructor
  · intro h y hy
    have h' := h ![y]
    rw [Formula.realize_imp, realize_inDiscF, realize_rvSameF, realize_optTerm, realize_optTerm]
      at h'
    simp only [Term.realize_var, Sum.elim_inl, Sum.elim_inr] at h'
    exact h' hy
  · intro h i
    rw [Formula.realize_imp, realize_inDiscF, realize_rvSameF, realize_optTerm, realize_optTerm]
    simp only [Term.realize_var, Sum.elim_inl, Sum.elim_inr]
    exact h (i 0)

end TKVFModel

/-- A stage of the construction: a model of `TKVF` with an open disc `b(d, r)`, `r ≠ 0`. -/
structure Stage (hT : Hypogenous T E) (Texp : (Lexp L).Theory) : Type (u + 1) where
  obj : SaturatedExtension.EObj (LTK L)
  model : obj.carrier ⊨ TKVF hT Texp
  d : obj.carrier
  r : obj.carrier
  hr : (neZeroF hT.terms (Term.var (0 : Fin 1))).Realize ![r]

include hexp in
/-- The next stage: an `|𝕄ₙ|⁺`-saturated elementary extension with a disc realizing the type
`stageF`. Its finite satisfiability is `exists_subDisc_reqs`. -/
theorem exists_next (hcont : TermContinuity hT) (s : Stage hT Texp) :
    ∃ (s' : Stage hT Texp) (e : s.obj.carrier ↪ₑ[LTK L] s'.obj.carrier),
      ∀ i, (stageF hT.terms s.d s.r i).Realize e ![s'.d, s'.r] := by
  classical
  obtain ⟨V, SV, eV, hsat, -⟩ := SaturatedExtension.exists_saturated_homogeneous_extension
    (L := LTK L) s.obj.carrier (Order.succ (max ℵ₀ (Cardinal.mk s.obj.carrier)))
    (Cardinal.isRegular_succ (le_max_left _ _))
  have hV : V ⊨ TKVF hT Texp := (eV.theory_model_iff _).mp s.model
  haveI : Nonempty V := ⟨eV (Classical.arbitrary _)⟩
  obtain ⟨_, _, _, _, _, _, DV, hEq⟩ := exists_tkvfModel (hexp := hexp) hV
  have hR : ∀ {n : ℕ} (φ : (LTK L).BoundedFormula s.obj.carrier n) (w : s.obj.carrier → V)
      (xs : Fin n → V), @BoundedFormula.Realize _ V DV.toLTKStructure _ _ φ w xs ↔
        @BoundedFormula.Realize _ V SV _ _ φ w xs := by
    intro n φ w xs
    rw [hEq]
  let v : s.obj.carrier → V := fun a => eV a
  have hr0 : v s.r ≠ 0 := by
    have h := (eV.map_formula _ ![s.r]).mpr s.hr
    have h' : @Formula.Realize _ V DV.toLTKStructure _ (neZeroF hT.terms (Term.var (0 : Fin 1)))
        (eV ∘ ![s.r]) := by rw [hEq]; exact h
    letI := DV.toLTKStructure
    rw [realize_neZeroF DV.interprets_terms] at h'
    exact h'
  let p := Set.range (stageF hT.terms s.d s.r)
  have hfin : SaturatedExtension.FinSat (L := LTK L) v p := by
    intro l hl
    choose idx hidx using hl
    let toReq : Option (s.obj.carrier ⊕ L.Term (Option s.obj.carrier)) → List (V ⊕ (V → V))
      | none => []
      | some (.inl c) => [Sum.inl (v c)]
      | some (.inr t) => [Sum.inr (fun y => evalOpt t y v)]
    let reqs := (l.attach.map (fun φ => toReq (idx φ.1 φ.2))).flatten
    obtain ⟨η, hη, hvη⟩ := DV.exists_eta
    have hr1 : v s.r * η ≠ 0 := mul_ne_zero hr0 hη.ne'
    have hcontR : ∀ g, Sum.inr g ∈ reqs → ∀ a b, a < b →
        ∃ a' b', a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ ContOnIoo g a' b' := by
      intro g hg a b hab
      simp only [reqs, List.mem_flatten, List.mem_map] at hg
      obtain ⟨_, ⟨⟨φ, hφ⟩, -, rfl⟩, hg⟩ := hg
      generalize idx φ hφ = i at hg
      rcases i with _ | c | t
      · simp [toReq] at hg
      · simp [toReq] at hg
      · simp only [toReq, List.mem_singleton, Sum.inr.injEq] at hg
        subst hg
        exact hcont V DV.models_T DV.interprets_terms t v a b hab
    obtain ⟨d', r', hsub, hreq⟩ := DV.exists_subDisc_reqs reqs hcontR hr1 (d := v s.d)
    have hsub0 : DV.SubDisc (v s.d) (v s.r * η) (v s.d) (v s.r) := by
      refine ⟨hr1, DV.inDisc_self _ _, ?_⟩
      rw [DV.vv_mul, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hvη.le
    refine ⟨![d', r'], fun φ hφ => ?_⟩
    have hmem : ∀ q ∈ toReq (idx φ hφ), q ∈ reqs := fun q hq =>
      List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨⟨φ, hφ⟩, List.mem_attach _ _, rfl⟩, hq⟩
    rw [← hidx φ hφ, ← hR]
    generalize idx φ hφ = i at hmem
    letI := DV.toLTKStructure
    rcases i with _ | c | t
    · rw [DV.realize_stageF_none]
      refine ⟨hsub.1, (hsub.trans hsub0).2.1, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [DV.toSignedValuedData.vv_div hr0, abs_div,
        div_lt_one (abs_pos.mpr (DV.vv_ne_zero _ hr0))]
      calc |DV.vv r'| ≤ |DV.vv (v s.r * η)| := hsub.2.2
        _ = |DV.vv (v s.r)| * |DV.vv η| := by rw [DV.vv_mul, abs_mul]
        _ < |DV.vv (v s.r)| := mul_lt_of_lt_one_right (abs_pos.mpr (DV.vv_ne_zero _ hr0)) hvη
    · rw [DV.realize_stageF_inl]
      exact hreq _ (hmem _ (List.mem_singleton_self _))
    · rw [DV.realize_stageF_inr]
      exact hreq _ (hmem _ (List.mem_singleton_self _))
  obtain ⟨xs, hxs⟩ := hsat s.obj.carrier v (Order.lt_succ_of_le (le_max_right _ _)) p hfin
  have hxs' : ∀ i, (stageF hT.terms s.d s.r i).Realize v xs := fun i => hxs _ ⟨i, rfl⟩
  have hne : xs 1 ≠ 0 := by
    have h := (hR _ _ _).mpr (hxs' none)
    letI := DV.toLTKStructure
    exact ((DV.realize_stageF_none _ _ _ _).mp h).1
  refine ⟨⟨⟨V⟩, hV, xs 0, xs 1, ?_⟩, eV, fun i => ?_⟩
  · have h : @Formula.Realize _ V DV.toLTKStructure _ (neZeroF hT.terms (Term.var (0 : Fin 1)))
        ![xs 1] := by
      letI := DV.toLTKStructure
      rw [realize_neZeroF DV.interprets_terms]
      exact hne
    rw [hEq] at h
    exact h
  · have e : (![xs 0, xs 1] : Fin 2 → V) = xs := by
      funext j
      fin_cases j <;> rfl
    show (stageF hT.terms s.d s.r i).Realize v ![xs 0, xs 1]
    rw [e]
    exact hxs' i


/-! ### The construction -/

/-- An elementary embedding into a structure equal to another one. -/
theorem transportCod {L' : Language} {A B : Type*} [L'.Structure A] (S₁ S₂ : L'.Structure B)
    (h : S₁ = S₂) (e : @ElementaryEmbedding L' A B _ S₂) :
    ∃ e' : @ElementaryEmbedding L' A B _ S₁, ∀ a, e' a = e a := by
  subst h
  exact ⟨e, fun _ => rfl⟩

namespace TKVFModel

variable (D : TKVFModel hT hexp M)

/-- The first stage: `M` with the disc `b(0, 1) = 𝔪`. -/
@[expose] noncomputable def stage0 : Stage hT Texp where
  obj := @SaturatedExtension.EObj.mk (LTK L) M D.toLTKStructure ⟨0⟩
  model := D.models_TKVF
  d := 0
  r := 1
  hr := by
    letI := D.toLTKStructure
    show (neZeroF hT.terms (Term.var (0 : Fin 1))).Realize ![(1 : M)]
    rw [realize_neZeroF D.interprets_terms]
    exact one_ne_zero

/-- **The extension in the proof of (*)**: every model of `TKVF` has an elementary extension with
a point of `𝔪` outside `dcl_T(K ∪ Δ ∪ M)`. Assumes the cited hypotheses of Theorem 2.13 (for the
elementarity of the immediate extension) and the cited monotonicity theorem `TermContinuity`. -/
theorem hasNewPointExtension {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp) (hcont : TermContinuity hT) :
    D.HasNewPointExtension := by
  classical
  choose nxt emb hspec using exists_next (hexp := hexp) hcont
  -- the chain `𝕄₀ ≼ 𝕄₁ ≼ ⋯` and its union `𝕄_ω`
  let stg : ℕ → Stage hT Texp := fun n => Nat.rec D.stage0 (fun _ s => nxt s) n
  let f₀ : ∀ n, (stg n).obj ⟶ (stg (n + 1)).obj := fun n => SaturatedExtension.ofE (emb (stg n))
  let Fs : CategoryTheory.Functor (ULift.{u} ℕ) (SaturatedExtension.EObj (LTK L)) :=
    { obj := fun n => (stg n.down).obj
      map := fun {i j} h => CategoryTheory.Functor.OfSequence.map f₀ i.down j.down
        (ULift.down_le.mpr (CategoryTheory.leOfHom h))
      map_id := fun i => CategoryTheory.Functor.OfSequence.map_id f₀ i.down
      map_comp := fun {i j k} a b =>
        CategoryTheory.Functor.OfSequence.map_comp f₀ i.down j.down k.down _ _ }
  let M1 := SaturatedExtension.Lim Fs
  let ι : ∀ n, (stg n).obj.carrier ↪ₑ[LTK L] M1 := fun n => SaturatedExtension.limOfE Fs ⟨n⟩
  have hιa : ∀ n (w : (stg n).obj.carrier), ι n w = SaturatedExtension.limOf Fs ⟨n⟩ w :=
    fun n w => SaturatedExtension.limOfE_apply Fs ⟨n⟩ w
  have hι : ∀ n (w : (stg n).obj.carrier), ι (n + 1) (emb (stg n) w) = ι n w := by
    intro n w
    rw [hιa, hιa, ← SaturatedExtension.limOf_f Fs (show (⟨n⟩ : ULift.{u} ℕ) ≤ ⟨n + 1⟩ from
      ULift.down_le.mp (Nat.le_succ n)) w, SaturatedExtension.sysF_apply]
    congr 1
    show emb (stg n) w = SaturatedExtension.toE (CategoryTheory.Functor.OfSequence.map f₀ n (n + 1) _) w
    rw [CategoryTheory.Functor.OfSequence.map_le_succ f₀ n, SaturatedExtension.toE_ofE]
  have hM1 : M1 ⊨ TKVF hT Texp := ((ι 0).theory_model_iff _).mp (stg 0).model
  -- a saturated elementary extension `𝕍` of `𝕄_ω`, read as a `TKVFModel`
  obtain ⟨V, SV, eV, hsatV, -⟩ := SaturatedExtension.exists_saturated_homogeneous_extension
    (L := LTK L) M1 (Order.succ (max ℵ₀ (Cardinal.mk M1)))
    (Cardinal.isRegular_succ (le_max_left _ _))
  have hV : V ⊨ TKVF hT Texp := (eV.theory_model_iff _).mp hM1
  haveI : Nonempty V := ⟨eV (Classical.arbitrary M1)⟩
  obtain ⟨LV, _, _, _, _, _, DV, hEq⟩ := exists_tkvfModel (hexp := hexp) hV
  obtain ⟨eV', -⟩ := transportCod DV.toLTKStructure SV hEq eV
  have hsat : @SaturatedExtension.IsSat (LTK L) V DV.toLTKStructure
      (Order.succ (max ℵ₀ (Cardinal.mk M1))) := by
    rw [hEq]
    exact hsatV
  clear hsatV hV hEq eV SV
  letI : (LTK L).Structure V := DV.toLTKStructure
  let E : ∀ n, (stg n).obj.carrier ↪ₑ[LTK L] V := fun n => eV'.comp (ι n)
  have hE : ∀ n w, E (n + 1) (emb (stg n) w) = E n w := fun n w => by
    simp only [E, ElementaryEmbedding.comp_apply, hι]
  let P : ℕ → V := fun n => E n (stg n).d
  let Q : ℕ → V := fun n => E n (stg n).r
  have hQ : ∀ n, Q n ≠ 0 := by
    intro n
    have h := ((E n).map_formula _ ![(stg n).r]).mpr (stg n).hr
    rw [realize_neZeroF DV.interprets_terms] at h
    simpa using h
  -- the discs, read in `𝕍`
  have htr : ∀ n i, (stageF hT.terms (stg n).d (stg n).r i).Realize (E n)
      ![P (n + 1), Q (n + 1)] := by
    intro n i
    have h := ((E (n + 1)).map_boundedFormula _ _ _).mpr (hspec (stg n) i)
    have e1 : (⇑(E (n + 1)) ∘ ⇑(emb (stg n))) = ⇑(E n) := funext fun w => hE n w
    have e2 : (⇑(E (n + 1)) ∘ ![(nxt (stg n)).d, (nxt (stg n)).r]) = ![P (n + 1), Q (n + 1)] := by
      funext j
      fin_cases j <;> rfl
    rwa [e1, e2] at h
  have hsub : ∀ n, DV.SubDisc (P (n + 1)) (Q (n + 1)) (P n) (Q n) := by
    intro n
    obtain ⟨h1, h2, h3⟩ := (DV.realize_stageF_none _ _ _ _).mp (htr n none)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h3
    refine ⟨h1, h2, ?_⟩
    rw [DV.toSignedValuedData.vv_div (hQ n), abs_div,
      div_lt_one (abs_pos.mpr (DV.vv_ne_zero _ (hQ n)))] at h3
    exact h3.le
  have havoid : ∀ n (c : (stg n).obj.carrier), ¬ DV.InDisc (E n c) (P (n + 1)) (Q (n + 1)) :=
    fun n c => (DV.realize_stageF_inl _ _ _ _ _).mp (htr n (some (.inl c)))
  have hrv : ∀ n (t : L.Term (Option (stg n).obj.carrier)) y, DV.InDisc y (P (n + 1)) (Q (n + 1)) →
      DV.RVEq (evalOpt t (P (n + 1)) (E n)) (evalOpt t y (E n)) :=
    fun n t => (DV.realize_stageF_inr _ _ _ _ _).mp (htr n (some (.inr t)))
  have hnest : ∀ n m, n ≤ m → DV.SubDisc (P m) (Q m) (P n) (Q n) := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact DV.subDisc_refl (hQ n)
    | succ m _ ih => exact (hsub m).trans ih
  -- the common point `x`
  let φx : ℕ → (LTK L).BoundedFormula M1 1 := fun n =>
    nVar (inDiscF hT.terms (Term.var (Sum.inr 0)) (Term.var (Sum.inl (ι n (stg n).d)))
      (Term.var (Sum.inl (ι n (stg n).r))))
  have hpx : ∀ n (xs : Fin 1 → V), (φx n).Realize eV' xs ↔ DV.InDisc (xs 0) (P n) (Q n) := by
    intro n xs
    rw [realize_nVar, DV.realize_inDiscF]
    rfl
  have hfinx : SaturatedExtension.FinSat (L := LTK L) eV' (Set.range φx) := by
    intro l hl
    choose idx hidx using hl
    let N := (l.attach.map fun φ => idx φ.1 φ.2).sum
    refine ⟨![P N], fun φ hφ => ?_⟩
    rw [← hidx φ hφ, hpx]
    exact (hnest _ _ (List.le_sum_of_mem (List.mem_map.mpr ⟨⟨φ, hφ⟩, List.mem_attach _ _, rfl⟩))).2.1
  obtain ⟨xs₁, hxs₁⟩ := hsat M1 eV' (Order.lt_succ_of_le (le_max_right _ _)) (Set.range φx) hfinx
  have hx : ∀ n, DV.InDisc (xs₁ 0) (P n) (Q n) := fun n => (hpx n xs₁).mp (hxs₁ _ ⟨n, rfl⟩)
  generalize xs₁ 0 = x at hx
  have hP0 : P 0 = 0 := by
    have h : @Formula.Realize (LTK L) M D.toLTKStructure _
        (Term.equal (Term.var (0 : Fin 1)) (zeroT hT.terms)) ![(0 : M)] := by
      letI := D.toLTKStructure
      rw [Formula.realize_equal, realize_zeroT D.interprets_terms]
      rfl
    have h' := ((E 0).map_formula _ _).mpr h
    rw [Formula.realize_equal, realize_zeroT DV.interprets_terms] at h'
    exact h'
  have hQ0 : Q 0 = 1 := by
    have h : @Formula.Realize (LTK L) M D.toLTKStructure _
        (Term.equal (Term.var (0 : Fin 1)) (oneT hT.terms)) ![(1 : M)] := by
      letI := D.toLTKStructure
      rw [Formula.realize_equal, realize_oneT D.interprets_terms]
      rfl
    have h' := ((E 0).map_formula _ _).mpr h
    rw [Formula.realize_equal, realize_oneT DV.interprets_terms] at h'
    exact h'
  have hxm : |DV.vv x| < 1 := by
    have h := hx 0
    rw [InDisc, hP0, hQ0, sub_zero, div_one] at h
    exact h
  have hxnot : ∀ z, eV' z ≠ x := by
    intro z hz
    obtain ⟨⟨k⟩, w, rfl⟩ := SaturatedExtension.lim_exists Fs z
    apply havoid k w
    have hkw : E k w = x := by
      rw [show E k w = eV' (ι k w) from rfl, hιa]
      exact hz
    rw [hkw]
    exact hx (k + 1)
  -- the `L_T`-closure of `𝕄_ω ∪ {x}`
  let Cn : ℕ → L.Substructure V := fun n => Substructure.closure L (Set.range (E n) ∪ {x})
  have hmono : Monotone Cn := by
    refine monotone_nat_of_le_succ fun n => Substructure.closure_mono
      (Set.union_subset_union_left _ ?_)
    rintro _ ⟨w, rfl⟩
    exact ⟨emb (stg n) w, hE n w⟩
  let CL : L.Substructure V := ⨆ n, Cn n
  have hmemCL : ∀ y, y ∈ CL ↔ ∃ n, y ∈ Cn n := fun y =>
    Substructure.mem_iSup_of_directed hmono.directed_le
  have hrangeCL : ∀ z, eV' z ∈ CL := by
    intro z
    obtain ⟨⟨k⟩, w, rfl⟩ := SaturatedExtension.lim_exists Fs z
    refine (hmemCL _).mpr ⟨k, Substructure.subset_closure (Or.inl ⟨w, ?_⟩)⟩
    rw [show E k w = eV' (ι k w) from rfl, hιa]
  have hxCL : x ∈ CL := (hmemCL _).mpr ⟨0, Substructure.subset_closure (Or.inr rfl)⟩
  have hterm : ∀ n y, y ∈ Cn n → ∃ t : L.Term (Option (stg n).obj.carrier), y = evalOpt t x (E n) := by
    intro n y hy
    obtain ⟨t₀, rfl⟩ := (Substructure.mem_closure_iff_exists_term).mp hy
    let g : (Set.range (E n) ∪ {x} : Set V) → Option (stg n).obj.carrier := fun z =>
      if h : z.1 = x then none else some (Classical.choose (z.2.resolve_right h))
    refine ⟨t₀.relabel g, ?_⟩
    rw [evalOpt, Term.realize_relabel]
    congr 1
    funext z
    simp only [Function.comp_apply, g]
    split_ifs with h
    · exact h
    · exact (Classical.choose_spec (z.2.resolve_right h)).symm
  -- immediacy
  have himm : ∀ y ∈ CL, ∃ z : M1, DV.RVEq (eV' z) y := by
    intro y hy
    obtain ⟨n, hn⟩ := (hmemCL y).mp hy
    obtain ⟨t, rfl⟩ := hterm n y hn
    let w₀ : Option (stg n).obj.carrier → (stg (n + 1)).obj.carrier :=
      fun o => o.elim (stg (n + 1)).d (emb (stg n))
    refine ⟨ι (n + 1) ((liftTerm t Term.var).realize w₀), ?_⟩
    have hu : eV' (ι (n + 1) ((liftTerm t Term.var).realize w₀)) = evalOpt t (P (n + 1)) (E n) := by
      have h1 := HomClass.realize_term (E (n + 1)) (t := liftTerm t Term.var) (v := w₀)
      rw [show eV' (ι (n + 1) ((liftTerm t Term.var).realize w₀)) =
        E (n + 1) ((liftTerm t Term.var).realize w₀) from rfl, ← h1, DV.realize_liftTerm, evalOpt]
      congr 1
      funext o
      cases o with
      | none => rfl
      | some w => exact hE n w
    rw [hu]
    exact hrv n t x (hx (n + 1))
  have hmapfun : ∀ (s : TKFunctions 1) (z : M1), tkFun L s (eV' z) = eV' (tkFun L s z) := by
    intro s z
    simp only [tkFun]
    rw [HomClass.map_fun eV' (tkSym L s) ![z] ]
    congr 1
    funext i
    fin_cases i
    rfl
  have hvvCL : ∀ y ∈ CL, DV.vv y ∈ Set.range eV' ∧ DV.ac y ∈ Set.range eV' := by
    intro y hy
    obtain ⟨z, hz⟩ := himm y hy
    obtain ⟨h1, h2⟩ := hz.vv_ac
    exact ⟨⟨tkFun L .vv z, by rw [h1]; exact (hmapfun .vv z).symm⟩,
      ⟨tkFun L .ac z, by rw [h2]; exact (hmapfun .ac z).symm⟩⟩
  have hKCL : ∀ y ∈ CL, y ∈ DV.K → y ∈ Set.range eV' := by
    intro y hy hK
    rw [DV.toSignedValuedData.mem_K_iff_ac_eq] at hK
    rw [← hK]
    exact (hvvCL y hy).2
  have h0 : (0 : V) ∈ CL := by
    have hC : LClosed L (CL : Set V) := fun f xs hxs => CL.fun_mem f xs hxs
    exact hC.zero_mem DV.interprets_terms
  have hextra : ∀ (s : TKFunctions 1) y, y ∈ CL → tkFun L s y ∈ CL := by
    intro s y hy
    cases s with
    | vv =>
      obtain ⟨z, hz⟩ := (hvvCL y hy).1
      show DV.vv y ∈ CL
      rw [← hz]
      exact hrangeCL z
    | ac =>
      obtain ⟨z, hz⟩ := (hvvCL y hy).2
      show DV.ac y ∈ CL
      rw [← hz]
      exact hrangeCL z
    | π =>
      by_cases hK : y ∈ DV.K
      · obtain ⟨z, rfl⟩ := hKCL y hy hK
        rw [hmapfun]
        exact hrangeCL _
      · show DV.π y ∈ CL
        rw [DV.π_of_not_mem y hK]
        exact h0
    | exp =>
      by_cases hK : y ∈ DV.K
      · obtain ⟨z, rfl⟩ := hKCL y hy hK
        rw [hmapfun]
        exact hrangeCL _
      · show DV.exp y ∈ CL
        rw [DV.exp_of_not_mem y hK]
        exact h0
    | log =>
      by_cases hK : y ∈ DV.K
      · obtain ⟨z, rfl⟩ := hKCL y hy hK
        rw [hmapfun]
        exact hrangeCL _
      · show DV.log y ∈ CL
        rw [DV.log_of_not_mem y hK]
        exact h0
  let C : (LTK L).Substructure V :=
    { carrier := CL
      fun_mem := by
        intro n f xs hxs
        rcases f with f | s
        · exact CL.fun_mem f xs hxs
        · cases s
          · exact hextra .vv (xs 0) (hxs 0)
          · exact hextra .ac (xs 0) (hxs 0)
          · exact hextra .π (xs 0) (hxs 0)
          · exact hextra .exp (xs 0) (hxs 0)
          · exact hextra .log (xs 0) (hxs 0) }
  -- `C` is a model of `TKVF`, and an elementary extension of `𝕄_ω`
  have hNm : C ⊨ TKVF hT Texp := TKVF.substructure_models hT (hexp := hexp) DV.models_TKVF C
  haveI : Nonempty C := ⟨⟨x, hxCL⟩⟩
  haveI : M1 ⊨ TKVF hT Texp := hM1
  haveI : C ⊨ TKVF hT Texp := hNm
  haveI : V ⊨ TKVF hT Texp := DV.models_TKVF
  have hqe := eliminatesQuantifiers_TKVF hT hexp hTc hres hval
  let g : M1 ↪[LTK L] C := Embedding.codRestrict C eV'.toEmbedding hrangeCL
  let ge := elementaryEmbeddingOfQE hqe g
  letI : (LTK L).Structure M := D.toLTKStructure
  let f : M ↪ₑ[LTK L] C := ge.comp (ι 0)
  have hsubV : ∀ y : C, (elementaryEmbeddingOfQE hqe C.subtype) y = (y : V) := fun _ => rfl
  obtain ⟨LN, _, _, _, _, _, D', hEqN⟩ := exists_tkvfModel (hexp := hexp) hNm
  -- `x` lies outside `dcl_T(K(C) ∪ Δ(C) ∪ M)`, which lies in `𝕄_ω`
  obtain ⟨ge', hge'⟩ := transportCod D'.toLTKStructure _ hEqN ge
  have hge'v : ∀ z, ((ge' z : C) : V) = eV' z := fun z => by rw [hge']; rfl
  have hRg : LClosed L (Set.range ge' : Set C) := by
    intro n fn zs hzs
    choose w hw using hzs
    refine ⟨funMap ((LHom.sumInl : L →ᴸ LTK L).onFunction fn) w, ?_⟩
    rw [HomClass.map_fun ge', show (⇑ge' ∘ w) = zs from funext hw]
    letI := D'.toLTKStructure
    exact LHom.map_onFunction _ fn zs
  have hKN : ∀ y : C, y ∈ D'.K → y ∈ Set.range ge' := by
    intro y hy
    have h1 : @RelMap (LTK L) C D'.toLTKStructure 1 (Sum.inr TKRelations.K) ![y] := hy
    rw [hEqN] at h1
    have h2 : (y : V) ∈ DV.K := h1
    obtain ⟨z, hz⟩ := hKCL y y.2 h2
    exact ⟨z, Subtype.ext ((hge'v z).trans hz)⟩
  have hxout : (⟨x, hxCL⟩ : C) ∉ D'.dclKΔ (Set.range f) := by
    intro hmem
    have hle : D'.dclKΔ (Set.range f) ≤ hRg.toSub := by
      refine Substructure.closure_le.mpr ?_
      rintro y ((hy | ⟨k, hk, rfl⟩) | ⟨w, rfl⟩)
      · exact hKN y hy
      · obtain ⟨z, rfl⟩ := hKN k hk
        refine ⟨tkFun L .π z, ?_⟩
        show ge' (funMap (tkSym L .π) ![z]) = D'.π (ge' z)
        rw [HomClass.map_fun ge']
        show D'.π ((⇑ge' ∘ ![z]) 0) = D'.π (ge' z)
        rfl
      · exact ⟨ι 0 w, hge' _⟩
    obtain ⟨z, hz⟩ := hle hmem
    exact hxnot z ((hge'v z).symm.trans (congrArg Subtype.val hz))
  let φ : (LTK L).Formula (Fin 1) := absLtOneF hT.terms (appT TKFunctions.vv (Term.var 0))
  have hV1 : φ.Realize ![x] := by
    rw [realize_absLtOneF DV.interprets_terms, realize_appT]
    exact hxm
  have hN1 : φ.Realize (![⟨x, hxCL⟩] : Fin 1 → C) := by
    rw [← (elementaryEmbeddingOfQE hqe C.subtype).map_formula]
    convert hV1 using 2
    funext i
    fin_cases i
    rfl
  have hN1' : @Formula.Realize _ C D'.toLTKStructure _ φ ![⟨x, hxCL⟩] := by
    rw [hEqN]
    exact hN1
  obtain ⟨f', hf'⟩ := transportCod D'.toLTKStructure _ hEqN f
  refine ⟨C, _, _, _, _, _, LN, D', f', ⟨x, hxCL⟩, ?_, ?_⟩
  · letI := D'.toLTKStructure
    rw [realize_absLtOneF D'.interprets_terms, realize_appT] at hN1'
    exact hN1'
  · have e : Set.range f' = Set.range f := by
      ext y
      simp only [Set.mem_range, hf']
    rw [e]
    exact hxout


/-! ### Statement (*), Lemma 2.20 and Remark 2.21 (a) in saturated models -/

/-- **Statement (*)** in an `ω`-saturated model of `TKVF`: for every finite `S ⊆ VF`, the maximal
ideal is not contained in `dcl_T(K ∪ Δ ∪ S)`. Assumes the cited hypotheses of Theorem 2.13 and the
cited monotonicity theorem. -/
theorem maxIdealNotInDcl_saturated
    (hsat : letI := D.toLTKStructure; SaturatedExtension.IsSat (L := LTK L) M Cardinal.aleph0)
    {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp) (hcont : TermContinuity hT) :
    D.MaxIdealNotInDcl :=
  D.maxIdealNotInDcl_of_isSat hsat (D.hasNewPointExtension hTc hres hval hcont)

/-- The claim about `K ∪ Δ` in an `ω`-saturated model of `TKVF`. -/
theorem genericPointKΔ_saturated
    (hsat : letI := D.toLTKStructure; SaturatedExtension.IsSat (L := LTK L) M Cardinal.aleph0)
    {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp) (hcont : TermContinuity hT)
    (hrank : D.VFDimRankBound) : D.GenericPointKΔ :=
  D.genericPointKΔ_of_maxIdealNotInDcl (D.maxIdealNotInDcl_saturated hsat hTc hres hval hcont)
    hrank

variable {D} {n : ℕ} {A : Set (Fin n → M)}

/-- **Lemma 2.20** in an `ω`-saturated model of `TKVF`: two `K`-partitions of `A` have the same
dimension. Assumes only cited hypotheses: those of Theorem 2.13 (`TConvexQE`, `ResidualStep`,
`ValuationalStep`), the monotonicity theorem (`TermContinuity`) and the rank characterization of
`dim_VF` (`VFDimRankBound`). -/
theorem lemma_2_20_saturated
    (hsat : letI := D.toLTKStructure; SaturatedExtension.IsSat (L := LTK L) M Cardinal.aleph0)
    {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp) (hcont : TermContinuity hT)
    (hrank : D.VFDimRankBound) (P Q : D.KPartition A) : P.dim = Q.dim :=
  lemma_2_20 (D.genericPointKΔ_saturated hsat hTc hres hval hcont hrank) P Q

/-- **Remark 2.21 (a)** in an `ω`-saturated model of `TKVF`: `dim(A)` is the dimension of any
`K`-partition of `A`, and `A` has one if it is definable (Lemma 2.18). Same cited hypotheses as
`lemma_2_20_saturated`. -/
theorem remark_2_21_a_saturated
    (hsat : letI := D.toLTKStructure; SaturatedExtension.IsSat (L := LTK L) M Cardinal.aleph0)
    {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp) (hcont : TermContinuity hT)
    (hrank : D.VFDimRankBound) (P : D.KPartition A) : D.dimDef A = P.dim :=
  remark_2_21_a (D.genericPointKΔ_saturated hsat hTc hres hval hcont hrank) P

end TKVFModel

end PseudoExp.Section2
