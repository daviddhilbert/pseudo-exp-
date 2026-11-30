module

public import PseudoExpSection1.RestrictedExp
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.RingTheory.Henselian
public import PseudoExpSection2.ResidueBridge
import all PseudoExpSection2.KResidue

/-!
# P2: the maximal ideal, the residue field, real closedness and henselianity of `ℝ((t^ℝ))`

* **P2.3.** The maximal ideal of `𝒪` is `{x | x = 0 ∨ min supp x > 0}` (`mem_hahnMaxIdeal_iff`).
* **P2.4.** The residue map restricted to `K` is a ring isomorphism (Section 2's
  `SignedValuedData.resK`); its inverse is the section of the residue field onto `K`. With
  `ℝ ≅ K`, the residue field is isomorphic to `ℝ` (`hahnResidueEquiv`); the residue of `x ∈ 𝒪` is
  its constant coefficient (`hahnResidueEquiv_residue`).
* **P2.4 and P6, as `T`-models.** `ℝ_an^D ≅ K` (`hahnKEquiv`) and, with the cited residue
  structure, `ℝ_an^D ≅ 𝕜` through `res` (`exists_hahn_residue_LEquiv`).
* **P4.3.** `res ∘ ac` is a reduced angular component map: multiplicative, nonzero on `𝕄^×`, and
  equal to `res` on the units of `𝒪` (`hahnResAc_mul`, `hahnResAc_of_isUnit`).
* **P2.5.** `ℝ((t^ℝ))` is real closed (`isRealClosed_hahn`), from the cited expansion
  (`HahnExpansion`) and no other citation: every nonnegative element is a square through the root
  symbol, and every odd-degree polynomial has a root, a first-order sentence for each degree true
  in `ℝ` by the intermediate value theorem (`rootSentence`). `𝒪` is henselian
  (`henselian_hahnRing`), from the cited `ConvexHenselian` (Engler–Prestel, Thm. 4.3.7).

The residue field corresponds to generalized Euler's `ℚ`-version in section 2, `HahnExample.lean`
(`hahnConstantCoefficient`, `hahnResidueEquiv`); here it goes through Section 2's `resK`.
-/

@[expose] public section

noncomputable section

namespace PseudoExp.Section1

open FirstOrder FirstOrder.Language GeneralizedEuler.Section2 PseudoExp.Section2 Polynomial Filter

/-! ### P2.3 and P2.4: the maximal ideal and the residue field -/

/-- **P2.3.** The maximal ideal of `𝒪` is `{x = 0} ∪ {min supp x > 0}`. -/
theorem mem_hahnMaxIdeal_iff (x : hahnRing) :
    x ∈ IsLocalRing.maximalIdeal hahnRing ↔ (x : RealHahn) = 0 ∨ 0 < ord x := by
  rw [hahnSignedValuedData.mem_maximalIdeal_iff]
  exact abs_hvv_lt_one_iff _

theorem mem_hahnRing_iff (x : RealHahn) : x ∈ hahnRing ↔ x = 0 ∨ 0 ≤ ord x := by
  rw [hahn_valuationSubring_iff, exists_hC_le_le_iff]

theorem hC_mem_hahnRing (r : ℝ) : hC r ∈ hahnRing :=
  (hahn_valuationSubring_iff _).mpr ⟨r, r, le_rfl, le_rfl⟩

/-- An element of `𝒪` minus its constant coefficient is in `𝔪`. -/
theorem sub_hC_cst {x : RealHahn} (hx : x = 0 ∨ 0 ≤ ord x) :
    x - hC (cst x) = 0 ∨ 0 < ord (x - hC (cst x)) := by
  by_cases hz : x - hC (cst x) = 0
  · exact Or.inl hz
  refine Or.inr (ord_pos_of_co hz fun i hi => ?_)
  rcases hi.lt_or_eq with hi | rfl
  · have hxi : co x i = 0 := by
      rcases hx with rfl | hx
      · rfl
      · by_cases hx0 : x = 0
        · rw [hx0]; rfl
        · exact co_eq_zero_of_lt_ord hx0 (hi.trans_le hx)
    rw [co_sub, hxi, co_hC, ite_eq_right hi.ne]; ring
  · rw [co_sub, co_hC, ite_eq_left rfl]
    change cst x - cst x = 0
    ring

/-- **P2.4.** The residue field of `ℝ((t^ℝ))` is isomorphic to `ℝ`: the inverse of the residue map
on `K` (the section onto `K`), followed by `K ≅ ℝ`. Its type is
`IsLocalRing.ResidueField hahnRing ≃+* ℝ`. -/
def hahnResidueEquiv :=
  hahnSignedValuedData.resK.symm.trans hC.rangeRestrictFieldEquiv.symm

private theorem resK_hahn_apply (k : hahnSignedValuedData.K) :
    hahnSignedValuedData.resK k =
      IsLocalRing.residue hahnRing ⟨k, hahnSignedValuedData.K_le_valuationSubring k.2⟩ :=
  rfl

/-- **P2.4.** The residue of `x ∈ 𝒪` is its constant coefficient. -/
theorem hahnResidueEquiv_residue (x : hahnRing) :
    hahnResidueEquiv (IsLocalRing.residue hahnRing x) = cst x := by
  have hc : (⟨hC (cst x), hC_mem_hahnRing _⟩ : hahnRing) - x ∈
      IsLocalRing.maximalIdeal hahnRing := by
    rw [mem_hahnMaxIdeal_iff]
    have := sub_hC_cst ((mem_hahnRing_iff x).mp x.2)
    rcases this with h | h
    · left
      change hC (cst x) - (x : RealHahn) = 0
      rw [← neg_sub, h, neg_zero]
    · right
      change 0 < ord (hC (cst x) - (x : RealHahn))
      rw [← neg_sub]
      exact (show ord (-((x : RealHahn) - hC (cst x))) = ord ((x : RealHahn) - hC (cst x)) from
        HahnSeries.order_neg) ▸ h
  have hres : IsLocalRing.residue hahnRing x =
      hahnSignedValuedData.resK ⟨hC (cst x), hC_mem_hK _⟩ := by
    rw [resK_hahn_apply, eq_comm, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact hc
  rw [hres]
  have h1 : hahnResidueEquiv (hahnSignedValuedData.resK ⟨hC (cst x), hC_mem_hK _⟩) =
      hC.rangeRestrictFieldEquiv.symm ⟨hC (cst x), hC_mem_hK _⟩ :=
    congrArg hC.rangeRestrictFieldEquiv.symm (hahnSignedValuedData.resK.symm_apply_apply _)
  rw [h1]
  exact hC.rangeRestrictFieldEquiv.symm_apply_eq.mpr (Subtype.ext rfl)

/-! ### P2.4 and P6: `ℝ_an^D ≅ K ≅ 𝕜` as `T`-models -/

section TModels

variable (h : DMMFacts) [LanD.Structure RealHahn] (e : ℝ ↪ₑ[LanD] RealHahn) (he : ∀ r, e r = hC r)
  (hF : InterpretsOrderedFieldTerms (A := RealHahn) termsD) (hull : VdDL27)

/-- **P6.** `a ↦ a t^0` is an isomorphism of `L_an^D`-structures from `ℝ_an^D` onto `K`, with the
structure induced from the expansion `e`. -/
def hahnKEquiv : ℝ ≃[LanD] (hahnD h e he hF hull).kSubstructure where
  toFun r := ⟨hC r, hC_mem_hK r⟩
  invFun k := cst k.1
  left_inv r := cst_hC r
  right_inv k := by
    obtain ⟨r, hr⟩ := mem_hK.mp k.2
    apply Subtype.ext
    change hC (cst k.1) = k.1
    rw [← hr, cst_hC]
  map_fun' := fun {n} f x => Subtype.ext (by
    have hex : (e ∘ x) = fun i => hC (x i) := funext fun i => he (x i)
    have := e.map_fun f x
    rw [he, hex] at this
    exact this)
  map_rel' := fun {n} r x => by
    have hex : (e ∘ x) = fun i => hC (x i) := funext fun i => he (x i)
    have := e.map_rel r x
    rw [hex] at this
    exact this

theorem hahnKEquiv_apply (r : ℝ) : (hahnKEquiv h e he hF hull r : RealHahn) = hC r := rfl

/-- **P2.4 and P6, as `T`-models.** With the residue structure of a `T`-convex residue model
(cited in Section 2, van den Dries–Lewenberg 1995, Theorem 2.12 and Remark 2.16), `r ↦ res(r t^0)` is an
isomorphism of `L_an^D`-structures `ℝ_an^D ≅ 𝕜`. It is `hahnKEquiv : ℝ ≅ K` followed by Section 2's
`exists_resK_equiv : K ≅ 𝕜`. In the `TKVF` form `Γ₀` is read in `K`, so this is the isomorphism of
`T`-models `Γ₀ ≅ K ≅ 𝕜`. -/
theorem exists_hahn_residue_LEquiv
    (R : TConvexResidueModel TanD (hypogenous_TanD h).terms
      (hahnD h e he hF hull).valuationSubring
      (hahnD h e he hF hull).toSignedValuedData.ordConnected_valuationSubring) :
    letI := R.structureOn
    ∃ φ : ℝ ≃[LanD] Residue (hahnD h e he hF hull).valuationSubring,
      ∀ r : ℝ, φ r = IsLocalRing.residue _ ⟨hC r, hC_mem_hahnRing r⟩ := by
  let _ := R.structureOn
  obtain ⟨ψ, hψ⟩ := TKVFModel.exists_resK_equiv (hahnD h e he hF hull) R
  refine ⟨ψ.comp (hahnKEquiv h e he hF hull), fun r => ?_⟩
  exact hψ (hahnKEquiv h e he hF hull r)

end TModels

/-! ### P4.3: `res ∘ ac` is a reduced angular component map -/

/-- `res ∘ ac : 𝕄 → 𝒪/𝔪`, the residue of the leading coefficient. -/
def hahnResAc (x : RealHahn) : IsLocalRing.ResidueField hahnRing :=
  IsLocalRing.residue hahnRing ⟨hac x, hC_mem_hahnRing _⟩

theorem hahnResidueEquiv_resAc (x : RealHahn) : hahnResidueEquiv (hahnResAc x) = lc x := by
  rw [hahnResAc, hahnResidueEquiv_residue]
  exact cst_hC _

/-- **P4.3.** `res ∘ ac` is multiplicative. -/
theorem hahnResAc_mul (x y : RealHahn) : hahnResAc (x * y) = hahnResAc x * hahnResAc y := by
  apply hahnResidueEquiv.injective
  rw [map_mul, hahnResidueEquiv_resAc, hahnResidueEquiv_resAc, hahnResidueEquiv_resAc, lc_mul]

theorem hahnResAc_ne_zero {x : RealHahn} (hx : x ≠ 0) : hahnResAc x ≠ 0 := by
  intro h
  have := congrArg hahnResidueEquiv h
  rw [hahnResidueEquiv_resAc, map_zero] at this
  exact lc_ne_zero hx this

/-- **P4.3.** On the units of `𝒪`, `res ∘ ac` is the residue map: `res ∘ ac` is a reduced angular
component map. -/
theorem hahnResAc_of_isUnit {u : hahnRing} (hu : IsUnit u) :
    hahnResAc u = IsLocalRing.residue hahnRing u := by
  apply hahnResidueEquiv.injective
  rw [hahnResidueEquiv_resAc, hahnResidueEquiv_residue]
  rw [hahnSignedValuedData.isUnit_iff] at hu
  obtain ⟨-, hord⟩ := (abs_hvv_eq_one_iff _).mp hu
  rw [lc_eq_co_ord, hord]
  rfl

/-! ### Odd-degree polynomials over `ℝ` -/

/-- Every odd-degree polynomial over `ℝ` has a root (intermediate value theorem). -/
theorem real_exists_isRoot_of_odd {f : ℝ[X]} (hf : Odd f.natDegree) : ∃ x, f.IsRoot x := by
  have hdeg : 0 < f.degree := natDegree_pos_iff_degree_pos.mp hf.pos
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  wlog hlc : 0 < f.leadingCoeff generalizing f
  · have hne := leadingCoeff_ne_zero.mpr hf0
    have h' : 0 < (-f).leadingCoeff := by
      rw [Polynomial.leadingCoeff_neg]
      exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hlc) hne)
    obtain ⟨x, hx⟩ := this (by rwa [natDegree_neg]) (by rwa [degree_neg])
      (neg_ne_zero.mpr hf0) h'
    exact ⟨x, by simpa [IsRoot] using hx⟩
  have htop := tendsto_atTop_of_leadingCoeff_nonneg f hdeg hlc.le
  set g := f.comp (-X) with hg
  have hnX : (-X : ℝ[X]).natDegree = 1 := by rw [natDegree_neg, natDegree_X]
  have hgdeg : g.natDegree = f.natDegree := by rw [hg, natDegree_comp, hnX, mul_one]
  have hglc : g.leadingCoeff = -f.leadingCoeff := by
    rw [hg, leadingCoeff_comp (by rw [hnX]; exact one_ne_zero), Polynomial.leadingCoeff_neg,
      leadingCoeff_X,
      hf.neg_one_pow]
    ring
  have hgdeg' : 0 < g.degree := natDegree_pos_iff_degree_pos.mp (by rw [hgdeg]; exact hf.pos)
  have hbot' := tendsto_atBot_of_leadingCoeff_nonpos g hgdeg' (by rw [hglc]; linarith)
  have hbot : Tendsto (fun x => f.eval x) atBot atBot := by
    refine (hbot'.comp tendsto_neg_atBot_atTop).congr fun x => ?_
    simp [hg, eval_comp]
  obtain ⟨x, hx⟩ := f.continuous.surjective htop hbot 0
  exact ⟨x, hx⟩

theorem real_exists_root_monic {n : ℕ} (hn : Odd n) (a : Fin n → ℝ) :
    ∃ x : ℝ, x ^ n + ∑ i, a i * x ^ (i : ℕ) = 0 := by
  set f : ℝ[X] := X ^ n + ∑ i : Fin n, Polynomial.C (a i) * X ^ (i : ℕ) with hf
  have hlow : (∑ i : Fin n, Polynomial.C (a i) * X ^ (i : ℕ)).degree <
      (X ^ n : ℝ[X]).degree := by
    rw [degree_X_pow]
    exact degree_sum_fin_lt a
  have hdeg : f.natDegree = n := by
    rw [hf, natDegree_add_eq_left_of_degree_lt hlow, natDegree_X_pow]
  obtain ⟨x, hx⟩ := real_exists_isRoot_of_odd (f := f) (by rwa [hdeg])
  refine ⟨x, ?_⟩
  simpa [f, IsRoot, eval_finsetSum] using hx

/-! ### The sentence "every monic polynomial of degree `n` has a root" -/

section Sentence

/-- The term `Σ_{i < k} f i`. -/
def psum {β : Type*} : (k : ℕ) → (Fin k → LanD.Term β) → LanD.Term β
  | 0, _ => tZero
  | k + 1, f => tAdd (psum k fun i => f i.castSucc) (f (Fin.last k))

/-- The term `x^n + Σ_{i<n} a_i x^i`, with the coefficients `a_i` and then `x` as variables. -/
def monicTerm (n : ℕ) : LanD.Term ((Empty ⊕ Fin n) ⊕ Unit) :=
  tAdd (tPow (Term.var (Sum.inr ())) n)
    (psum n fun i => tMul (Term.var (Sum.inl (Sum.inr i))) (tPow (Term.var (Sum.inr ())) i))

/-- `∀ a_0 … a_{n-1}, ∃ x, x^n + Σ_{i<n} a_i x^i = 0`. -/
def rootSentence (n : ℕ) : LanD.Sentence :=
  Formula.iAlls (Fin n) (Formula.iExs Unit (Term.equal (monicTerm n) tZero))

variable {N : Type*} [Field N] [LinearOrder N] [IsStrictOrderedRing N] [LanD.Structure N]
  [N ⊨ TanD] (hF : InterpretsOrderedFieldTerms (A := N) termsD)
include hF

omit [IsStrictOrderedRing N] in
theorem realize_psum {β : Type*} (v : β → N) :
    ∀ (k : ℕ) (f : Fin k → LanD.Term β), (psum k f).realize v = ∑ i, (f i).realize v
  | 0, f => by simp [psum, funMap_zero_eq hF]
  | k + 1, f => by
    rw [psum, realize_tAdd, funMap_add_eq hF, realize_psum v k, Fin.sum_univ_castSucc]

omit [IsStrictOrderedRing N] in
theorem realize_rootSentence (n : ℕ) (v : Empty → N) :
    Formula.Realize (rootSentence n) v ↔ ∀ a : Fin n → N, ∃ x : N, x ^ n + ∑ i, a i * x ^ (i : ℕ) = 0 := by
  rw [rootSentence, Formula.realize_iAlls]
  refine forall_congr' fun a => ?_
  rw [Formula.realize_iExs]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x (), ?_⟩
    rw [Formula.realize_equal, monicTerm, realize_tAdd, funMap_add_eq hF, realize_tPow_model hF,
      realize_psum hF, realize_tZero, funMap_zero_eq hF] at hx
    simpa [realize_tPow_model hF, funMap_mul_eq hF] using hx
  · rintro ⟨x, hx⟩
    refine ⟨fun _ => x, ?_⟩
    rw [Formula.realize_equal, monicTerm, realize_tAdd, funMap_add_eq hF, realize_tPow_model hF,
      realize_psum hF, realize_tZero, funMap_zero_eq hF]
    simpa [realize_tPow_model hF, funMap_mul_eq hF] using hx

end Sentence

/-! ### P2.5: real closedness and henselianity -/

/-- **P2.5.** `ℝ((t^ℝ))` is real closed, given the cited expansion `e` (`HahnExpansion`). -/
theorem isRealClosed_hahn [LanD.Structure RealHahn] (e : ℝ ↪ₑ[LanD] RealHahn)
    (hF : InterpretsOrderedFieldTerms (A := RealHahn) termsD) : IsRealClosed RealHahn := by
  have : RealHahn ⊨ TanD := models_TanD_hahn e
  have : ℝ ⊨ TanD := model_univTheory LanD ℝ
  refine IsRealClosed.of_linearOrderedField (fun {x} hx => ?_) (fun {f} hf => ?_)
  · rcases hx.lt_or_eq with hx | rfl
    · obtain ⟨y, -, hy⟩ := exists_pos_root hF 2 x two_pos hx
      exact ⟨y, by rw [← hy, sq]⟩
    · exact ⟨0, by simp⟩
  · set n := f.natDegree
    have hf0 : f ≠ 0 := by rintro rfl; simp [n] at hf
    have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
    have hR : Formula.Realize (rootSentence n) (Empty.elim : Empty → ℝ) :=
      (realize_rootSentence interprets_termsD_real n _).mpr (real_exists_root_monic hf)
    have hH : Formula.Realize (rootSentence n) (e ∘ (Empty.elim : Empty → ℝ)) :=
      (e.map_formula (rootSentence n) _).mpr hR
    obtain ⟨x, hx⟩ := (realize_rootSentence hF n _).mp hH fun i => f.coeff i / f.leadingCoeff
    refine ⟨x, ?_⟩
    rw [IsRoot, eval_eq_sum_range, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range
      (fun i => f.coeff i * x ^ i)]
    have hsum : ∑ i : Fin n, f.coeff i * x ^ (i : ℕ) =
        f.leadingCoeff * ∑ i : Fin n, f.coeff i / f.leadingCoeff * x ^ (i : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    rw [hsum, show f.coeff f.natDegree = f.leadingCoeff from rfl, ← mul_add, add_comm, hx,
      mul_zero]

/-- **Cited** (Engler–Prestel, *Valued Fields*, Thm. 4.3.7): a convex valuation ring of a real
closed ordered field is henselian. -/
def ConvexHenselian : Prop :=
  ∀ (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (O : ValuationSubring R), IsOrderConvex O → HenselianLocalRing O

/-- **P2.5.** `(ℝ((t^ℝ)), 𝒪)` is henselian, given the cited expansion and `ConvexHenselian`. -/
theorem henselian_hahnRing [LanD.Structure RealHahn] (e : ℝ ↪ₑ[LanD] RealHahn)
    (hF : InterpretsOrderedFieldTerms (A := RealHahn) termsD) (hEP : ConvexHenselian) :
    HenselianLocalRing hahnRing :=
  haveI := isRealClosed_hahn e hF
  hEP RealHahn hahnRing hahnRing_isOrderConvex

end PseudoExp.Section1
