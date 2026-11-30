module

public import PseudoExpSection1.HahnField
public import PseudoExpSection1.Hypogenous
public import PseudoExpSection2.PrimeModel
public import PseudoExpSection2.PowerRemarks
public import PseudoExpSection2.FlatModels
public import Section2.HahnCanonicalExample

/-!
# M3, M4: a model of `TKVF` on the Hahn field, and the satisfiability of `TKVF`

On `𝕄 = ℝ((t^ℝ))` (`RealHahn`), Section 1 of the paper defines:

* `K = {a t^0 | a ∈ ℝ}` (`hK`), the image of `hC`;
* `vv(x) = sgn(a_q) e^{-q}`, for `x` with leading term `a_q t^q` (`hvv`, read in `K`), and
  `vv(0) = 0`;
* `ac(x) = a_q` (`hac`);
* the diagonal cross-section `π(c) = c t^{-log|c|}` for `c ∈ K^×` (`hπ`), and `π = 0` off `K^×`;
* `exp`, `log` on `K` the real ones (`log x = 0` for `x ≤ 0`), and `0` off `K`.

`hahnSignedValuedData` checks the axioms (Ax. 2)–(Ax. 4) of Definition 2.11 (Section 2's
`SignedValuedData`), with no cited input.

`hahnTKVFModel` is the model of `TKVF` (Section 2's `TKVFModel`) for any `T` with
`Hypogenous T ℚ`, given an `L_T`-structure on `𝕄` that expands its ordered field and is an
elementary extension of the `T`-model `ℝ` through `hC`. `T`-convexity of `𝒪` is van den
Dries–Lewenberg (2.7), through generalized Euler's `ConvexHullOfElementarySubstructureIsTConvex`;
the power scheme is Section 2's `power_scheme_of_rat`, since `E = ℚ`.

For the intended theories, the expansion of `𝕄` is the cited `HahnExpansion` (van den
Dries–Speissegger 2000, Cor. 10.3; for `T_an`, DMM94, Cor. 2.11). With it, `TKVF` is satisfiable
(`isSatisfiable_TKVF_an`).
-/

@[expose] public section

noncomputable section

set_option linter.style.haveILetI false

namespace PseudoExp.Section1

open FirstOrder FirstOrder.Language GeneralizedEuler.Section2 PseudoExp.Section2 HahnSeries

/-! ### The predicate `K` -/

/-- `K = {a t^0 | a ∈ ℝ}`. -/
def hK : Subfield RealHahn := hC.fieldRange

theorem mem_hK {x : RealHahn} : x ∈ hK ↔ ∃ r, hC r = x := RingHom.mem_fieldRange

theorem hC_mem_hK (r : ℝ) : hC r ∈ hK := mem_hK.mpr ⟨r, rfl⟩

theorem eq_hC_cst_of_mem {x : RealHahn} (hx : x ∈ hK) : x = hC (cst x) := by
  obtain ⟨r, rfl⟩ := mem_hK.mp hx
  rw [cst_hC]

/-! ### The signed valuation, the angular component and the diagonal cross-section -/

/-- The signed valuation `vv(x) = sgn(a_q) e^{-q}`, read in `K`. -/
def hvv (x : RealHahn) : RealHahn := hC (lc x / |lc x| * Real.exp (-ord x))

/-- The angular component `ac(x) = a_q`, read in `K`. -/
def hac (x : RealHahn) : RealHahn := hC (lc x)

open Classical in
/-- The diagonal cross-section `π(c) = c t^{-log|c|}` on `K^×`, and `0` elsewhere. -/
def hπ (x : RealHahn) : RealHahn :=
  if x ∈ hK ∧ x ≠ 0 then toLex (single (-Real.log |cst x|) (cst x)) else 0

open Classical in
/-- `exp` on `K`, the real exponential; `0` off `K`. -/
def hexpK (x : RealHahn) : RealHahn := if x ∈ hK then hC (Real.exp (cst x)) else 0

open Classical in
/-- `log` on `K`, the real logarithm with `log x = 0` for `x ≤ 0`; `0` off `K`. -/
def hlogK (x : RealHahn) : RealHahn := if x ∈ hK then hC (realLog (cst x)) else 0

theorem sign_lc_pos {x : RealHahn} (hx : 0 < x) : lc x / |lc x| = 1 := by
  have h := (pos_iff_lc_pos x).mp hx
  rw [abs_of_pos h, div_self h.ne']

theorem sign_lc_neg {x : RealHahn} (hx : x < 0) : lc x / |lc x| = -1 := by
  have h : lc x < 0 := by
    have := (pos_iff_lc_pos (-x)).mp (neg_pos.mpr hx)
    rw [lc_neg] at this; linarith
  rw [abs_of_neg h, div_neg, div_self h.ne]

theorem abs_sign_lc {x : RealHahn} (hx : x ≠ 0) : abs (lc x / abs (lc x)) = 1 := by
  rw [abs_div, abs_abs, div_self (abs_ne_zero.mpr (lc_ne_zero hx))]

@[simp] theorem hvv_zero : hvv 0 = 0 := by simp [hvv]

theorem hvv_ne_zero {x : RealHahn} (hx : x ≠ 0) : hvv x ≠ 0 := by
  rw [hvv, Ne, map_eq_zero_iff hC hC_injective]
  have h1 : lc x / |lc x| ≠ 0 :=
    div_ne_zero (lc_ne_zero hx) (abs_ne_zero.mpr (lc_ne_zero hx))
  exact mul_ne_zero h1 (Real.exp_pos _).ne'

theorem hvv_of_pos {x : RealHahn} (hx : 0 < x) : hvv x = hC (Real.exp (-ord x)) := by
  rw [hvv, sign_lc_pos hx, one_mul]

theorem hvv_pos {x : RealHahn} (hx : 0 < x) : 0 < hvv x := by
  rw [hvv_of_pos hx, hC_pos_iff]; exact Real.exp_pos _

theorem hvv_neg_of_neg {x : RealHahn} (hx : x < 0) : hvv x < 0 := by
  rw [hvv, sign_lc_neg hx, ← neg_pos, ← map_neg, hC_pos_iff]
  have := Real.exp_pos (-ord x)
  linarith

theorem hvv_neg (x : RealHahn) : hvv (-x) = -hvv x := by
  rw [hvv, hvv, lc_neg, ord_neg, abs_neg, ← map_neg]
  congr 1; ring

theorem hvv_mul (x y : RealHahn) : hvv (x * y) = hvv x * hvv y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [hvv, hvv, hvv, ← map_mul, lc_mul, ord_mul hx hy, abs_mul, neg_add, Real.exp_add]
  congr 1
  have h1 := abs_ne_zero.mpr (lc_ne_zero hx)
  have h2 := abs_ne_zero.mpr (lc_ne_zero hy)
  field_simp

theorem hvv_le_of_pos_le {x y : RealHahn} (hx : 0 < x) (hxy : x ≤ y) : hvv x ≤ hvv y := by
  rw [hvv_of_pos hx, hvv_of_pos (hx.trans_le hxy), hC_le_hC, Real.exp_le_exp, neg_le_neg_iff]
  exact ord_le_ord_of_le hx hxy

theorem hvv_mono : Monotone hvv := by
  intro x y hxy
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · have := hvv_le_of_pos_le (neg_pos.mpr hy) (neg_le_neg hxy)
      rw [hvv_neg, hvv_neg] at this
      linarith
    · rw [hvv_zero]; exact (hvv_neg_of_neg hx).le
    · exact ((hvv_neg_of_neg hx).trans (hvv_pos hy)).le
  · rw [hvv_zero]
    rcases hxy.lt_or_eq with h | rfl
    · exact (hvv_pos h).le
    · rw [hvv_zero]
  · exact hvv_le_of_pos_le hx hxy

theorem abs_hvv {x : RealHahn} (hx : x ≠ 0) : |hvv x| = hC (Real.exp (-ord x)) := by
  rw [hvv, abs_hC, abs_mul, abs_sign_lc hx, one_mul, abs_of_pos (Real.exp_pos _)]

theorem abs_hvv_le_one_iff (x : RealHahn) : |hvv x| ≤ 1 ↔ x = 0 ∨ 0 ≤ ord x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [abs_hvv hx, ← map_one hC, hC_le_hC, Real.exp_le_one_iff, neg_nonpos]
  simp [hx]

theorem abs_hvv_lt_one_iff (x : RealHahn) : |hvv x| < 1 ↔ x = 0 ∨ 0 < ord x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [abs_hvv hx, ← map_one hC, hC_lt_hC, Real.exp_lt_one_iff, neg_neg_iff_pos]
  simp [hx]

theorem abs_hvv_eq_one_iff (x : RealHahn) : |hvv x| = 1 ↔ x ≠ 0 ∧ ord x = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [abs_hvv hx, ← map_one hC, (hC_injective).eq_iff, Real.exp_eq_one_iff, neg_eq_zero]
  simp [hx]

theorem hac_ne_zero {x : RealHahn} (hx : x ≠ 0) : hac x ≠ 0 := by
  rw [hac, Ne, map_eq_zero_iff hC hC_injective]
  exact lc_ne_zero hx

theorem hπ_of_mem {x : RealHahn} (hx : x ∈ hK) (hx0 : x ≠ 0) :
    hπ x = toLex (single (-Real.log |cst x|) (cst x)) := by
  rw [hπ, ite_eq_left ⟨hx, hx0⟩]

theorem cst_ne_zero_of_mem {x : RealHahn} (hx : x ∈ hK) (hx0 : x ≠ 0) : cst x ≠ 0 := by
  intro h
  apply hx0
  rw [eq_hC_cst_of_mem hx, h, map_zero]

theorem lc_single (a c : ℝ) : lc (toLex (single a c)) = c := leadingCoeff_of_single

theorem ord_single (a : ℝ) {c : ℝ} (hc : c ≠ 0) : ord (toLex (single a c)) = a := order_single hc

/-- **(Ax. 2)–(Ax. 4) of Definition 2.11 on `ℝ((t^ℝ))`.** -/
def hahnSignedValuedData : SignedValuedData RealHahn where
  K := hK
  vv := hvv
  ac := hac
  π := hπ
  vv_zero := hvv_zero
  vv_mem x _ := hC_mem_hK _
  vv_ne_zero _ hx := hvv_ne_zero hx
  vv_mul := hvv_mul
  vv_mono := hvv_mono
  abs_vv_le_one_of_mem x hx := by
    rw [abs_hvv_le_one_iff]
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      rw [eq_hC_cst_of_mem hx, ord_hC (cst_ne_zero_of_mem hx hx0)]
  ac_zero := by simp [hac]
  ac_mem x _ := hC_mem_hK _
  ac_ne_zero _ hx := hac_ne_zero hx
  ac_mul x y := by rw [hac, hac, hac, lc_mul, map_mul]
  ac_res a ha := by
    rw [abs_hvv_eq_one_iff] at ha
    obtain ⟨ha0, hord⟩ := ha
    rw [abs_hvv_lt_one_iff]
    by_cases hz : hac a - a = 0
    · exact Or.inl hz
    · right
      refine ord_pos_of_co hz (fun i hi => ?_)
      rw [hac, co_sub, co_hC]
      rcases hi.lt_or_eq with hi | rfl
      · rw [ite_eq_right hi.ne, co_eq_zero_of_lt_ord ha0 (hord ▸ hi)]; ring
      · rw [ite_eq_left rfl, lc_eq_co_ord, hord]; ring
  ac_of_mem a ha _ := by
    rw [hac, eq_hC_cst_of_mem ha, lc_hC]
  ac_congr a b ha hb hab := by
    rw [abs_hvv_eq_one_iff] at ha hb
    rw [abs_hvv_lt_one_iff] at hab
    have h0 : co a 0 = co b 0 := by
      rcases hab with h | h
      · rw [sub_eq_zero.mp h]
      · have hne : a - b ≠ 0 := by
          intro h'
          rw [h', ord_zero] at h
          exact lt_irrefl _ h
        have := co_eq_zero_of_lt_ord hne h
        rw [co_sub] at this; linarith
    rw [hac, hac, lc_eq_co_ord, lc_eq_co_ord, ha.2, hb.2, h0]
  π_of_not_mem x hx := by rw [hπ, ite_eq_right (fun h => hx h.1)]
  π_zero := by rw [hπ, ite_eq_right (fun h => h.2 rfl)]
  π_mul x hx y hy hx0 hy0 := by
    have hxy : x * y ∈ hK := mul_mem hx hy
    have hxy0 : x * y ≠ 0 := mul_ne_zero hx0 hy0
    have hc : cst (x * y) = cst x * cst y := by
      rw [eq_hC_cst_of_mem hx, eq_hC_cst_of_mem hy, ← map_mul, cst_hC, cst_hC, cst_hC]
    rw [hπ_of_mem hxy hxy0, hπ_of_mem hx hx0, hπ_of_mem hy hy0, hc]
    have h1 : |cst x| ≠ 0 := abs_ne_zero.mpr (cst_ne_zero_of_mem hx hx0)
    have h2 : |cst y| ≠ 0 := abs_ne_zero.mpr (cst_ne_zero_of_mem hy hy0)
    show _ = toLex (single (-Real.log |cst x|) (cst x) * single (-Real.log |cst y|) (cst y))
    rw [single_mul_single, abs_mul, Real.log_mul h1 h2, neg_add]
  vv_π x hx hx0 := by
    rw [hπ_of_mem hx hx0, hvv, lc_single, ord_single _ (cst_ne_zero_of_mem hx hx0), neg_neg,
      Real.exp_log (abs_pos.mpr (cst_ne_zero_of_mem hx hx0)),
      div_mul_cancel₀ _ (abs_ne_zero.mpr (cst_ne_zero_of_mem hx hx0)), ← eq_hC_cst_of_mem hx]
  ac_π x hx hx0 := by
    rw [hπ_of_mem hx hx0, hac, lc_single, ← eq_hC_cst_of_mem hx]

theorem hahn_valuationSubring_iff (x : RealHahn) :
    x ∈ hahnSignedValuedData.valuationSubring ↔ ∃ a b : ℝ, hC a ≤ x ∧ x ≤ hC b := by
  rw [SignedValuedData.mem_valuationSubring_iff]
  change |hvv x| ≤ 1 ↔ _
  rw [abs_hvv_le_one_iff, exists_hC_le_le_iff]

/-! ### The model of `TKVF` -/

section Model

variable {L : Language.{0, 0}} {T : L.Theory} (hT : Hypogenous T ℚ) {Texp : (Lexp L).Theory}
  (hexp : Epigenous.{0, 0, 0} T Texp hT.terms) [L.Structure ℝ] [L.Structure RealHahn]
  (e : ℝ ↪ₑ[L] RealHahn) (he : ∀ r, e r = hC r)

include he in
theorem hK_closed {n : ℕ} (f : L.Functions n) (x : Fin n → RealHahn) (hx : ∀ i, x i ∈ hK) :
    Structure.funMap f x ∈ hK := by
  have hx' : x = e ∘ (fun i => cst (x i)) := by
    funext i; rw [Function.comp_apply, he, ← eq_hC_cst_of_mem (hx i)]
  rw [hx', ← e.map_fun, he]
  exact hC_mem_hK _

theorem hexpK_mem (x : RealHahn) (_ : x ∈ hK) : hexpK x ∈ hK := by
  unfold hexpK; split_ifs
  exact hC_mem_hK _

theorem hlogK_mem (x : RealHahn) (_ : x ∈ hK) : hlogK x ∈ hK := by
  unfold hlogK; split_ifs
  exact hC_mem_hK _

/-- `K`, with the induced `L_T`-structure and `exp`, `log`, is isomorphic to `(ℝ, exp, log)`. -/
def hKEquiv :
    letI : (Lexp L).Structure ℝ := Language.sumStructure L expLogLanguage ℝ
    letI : (Lexp L).Structure (hK : Set RealHahn) :=
      expStructureOn (hK : Set RealHahn) (hK_closed e he) hexpK hlogK hexpK_mem hlogK_mem
    (Lexp L).Equiv ℝ (hK : Set RealHahn) := by
  letI : (Lexp L).Structure ℝ := Language.sumStructure L expLogLanguage ℝ
  letI : (Lexp L).Structure (hK : Set RealHahn) :=
    expStructureOn (hK : Set RealHahn) (hK_closed e he) hexpK hlogK hexpK_mem hlogK_mem
  refine
    { toEquiv :=
        { toFun := fun r => ⟨hC r, hC_mem_hK r⟩
          invFun := fun x => cst x
          left_inv := fun r => cst_hC r
          right_inv := fun x => Subtype.ext (eq_hC_cst_of_mem x.2).symm }
      map_fun' := ?_
      map_rel' := ?_ }
  · intro n f x
    rcases f with g | g
    · apply Subtype.ext
      change hC (Structure.funMap (L := L) g x) = Structure.funMap (L := L) g (fun i => hC (x i))
      rw [← he, e.map_fun]
      congr 1
      funext i
      exact he _
    · cases g with
      | exp =>
        apply Subtype.ext
        change hC (Real.exp (x 0)) = hexpK (hC (x 0))
        rw [hexpK, ite_eq_left (hC_mem_hK _), cst_hC]
      | log =>
        apply Subtype.ext
        change hC (realLog (x 0)) = hlogK (hC (x 0))
        rw [hlogK, ite_eq_left (hC_mem_hK _), cst_hC]
  · intro n r x
    rcases r with r | r
    · change Structure.RelMap (L := L) r (fun i => hC (x i)) ↔ Structure.RelMap (L := L) r x
      rw [← e.map_rel]
      have : (fun i => hC (x i)) = e ∘ x := by funext i; exact (he _).symm
      rw [this]
    · exact r.elim

variable (hF : InterpretsOrderedFieldTerms (A := RealHahn) hT.terms)
  (hTR : ℝ ⊨ T)
  (hRexp : @Theory.Model (Lexp L) ℝ (Language.sumStructure L expLogLanguage ℝ) Texp)
  (hull : ConvexHullOfElementarySubstructureIsTConvex (L.completeTheory ℝ) hT.terms)

omit [L.Structure ℝ] [L.Structure RealHahn] in
theorem hahn_models_T [L.Structure ℝ] [L.Structure RealHahn] (e : ℝ ↪ₑ[L] RealHahn) (hTR : ℝ ⊨ T) :
    RealHahn ⊨ T :=
  ⟨fun φ hφ => (e.map_sentence φ).mp (hTR.realize_of_mem φ hφ)⟩

include hF hTR hRexp hull in
/-- **M3. A model of `TKVF` on `ℝ((t^ℝ))`**, for any `T` with `Hypogenous T ℚ`, given an
`L_T`-structure on `𝕄` that expands its ordered field and is an elementary extension of the
`T`-model `ℝ` through `hC`, and van den Dries–Lewenberg (2.7). -/
def hahnTKVFModel : TKVFModel hT hexp RealHahn :=
  haveI : RealHahn ⊨ T := hahn_models_T e hTR
  { toSignedValuedData := hahnSignedValuedData
    models_T := hahn_models_T e hTR
    interprets_terms := hF
    K_closed := hK_closed e he
    exp := hexpK
    log := hlogK
    exp_of_not_mem := fun _ hx => ite_eq_right hx
    log_of_not_mem := fun _ hx => ite_eq_right hx
    exp_mem := hexpK_mem
    log_mem := hlogK_mem
    K_models :=
      @StrongHomClass.theory_model (Lexp L) ℝ _ (Language.sumStructure L expLogLanguage ℝ)
        (expStructureOn (hK : Set RealHahn) (hK_closed e he) hexpK hlogK hexpK_mem hlogK_mem)
        Texp _ _ _ (hKEquiv e he) hRexp
    tconvex := by
      have hM : RealHahn ⊨ L.completeTheory ℝ :=
        ⟨fun φ hφ => (e.map_sentence φ).mp hφ⟩
      refine hull RealHahn ℝ hF hM e hahnSignedValuedData.valuationSubring (fun x => ?_)
      rw [hahn_valuationSubring_iff]
      simp only [he]
    power_scheme := by
      obtain ⟨g⟩ := hT.powers RealHahn hF
      exact power_scheme_of_rat hT
        (fun q => ⟨q.num, q.den, q.den_pos, by rw [mul_comm]; exact_mod_cast Rat.mul_den_eq_num q⟩)
        hahnSignedValuedData (hK_closed e he) g }

end Model

/-! ### The intended theories -/

/-- **Cited (van den Dries–Speissegger 2000, Cor. 10.3; for `T_an`, DMM94, Cor. 2.11).**
`ℝ((t^ℝ))` expands to an `L_an^D`-structure that is an elementary extension of `ℝ_an^D` through
the constant series and interprets the ordered-field terms as the operations and the order of the
Hahn field. -/
def HahnExpansion : Prop :=
  ∃ (_ : LanD.Structure RealHahn) (e : ℝ ↪ₑ[LanD] RealHahn), (∀ r, e r = hC r) ∧
    InterpretsOrderedFieldTerms (A := RealHahn) termsD

/-- **Cited (van den Dries–Lewenberg 1995, (2.7)).** In a model of `Th(ℝ_an^D)`, the convex hull of
an elementary substructure is a `T`-convex subring; generalized Euler's statement of it. -/
def VdDL27 : Prop := ConvexHullOfElementarySubstructureIsTConvex (LanD.completeTheory ℝ) termsD

/-- **M3 for the intended theories.** The Hahn field `ℝ((t^ℝ))`, with an `L_an^D`-expansion as in
`HahnExpansion`, carries a model of `TKVF` for `T = T_an^D` and `T_exp = T_an,exp`. -/
theorem exists_hahnTKVFModel_an (h : DMMFacts) (X : HahnExpansion) (hull : VdDL27) :
    ∃ _ : LanD.Structure RealHahn,
      Nonempty (TKVFModel (hypogenous_TanD h) (epigenous_TexpD h) RealHahn) := by
  obtain ⟨_, e, he, hF⟩ := X
  exact ⟨_, ⟨hahnTKVFModel (hypogenous_TanD h) (epigenous_TexpD h) e he hF model_TanD_real
    model_TexpD_real hull⟩⟩

/-- **The Hahn model of `TKVF`** for the intended theories, given the expansion `e` of `ℝ((t^ℝ))`
(the data of `HahnExpansion`): `vv`, `ac`, `π`, `K`, `exp`, `log` as in M3. -/
abbrev hahnD (h : DMMFacts) [LanD.Structure RealHahn] (e : ℝ ↪ₑ[LanD] RealHahn)
    (he : ∀ r, e r = hC r) (hF : InterpretsOrderedFieldTerms (A := RealHahn) termsD)
    (hull : VdDL27) : TKVFModel (hypogenous_TanD h) (epigenous_TexpD h) RealHahn :=
  hahnTKVFModel (hypogenous_TanD h) (epigenous_TexpD h) e he hF model_TanD_real model_TexpD_real hull

/-- **M4. `TKVF` is satisfiable** for the intended theories `T = T_an^D`, `T_exp = T_an,exp`, from
the cited `DMMFacts`, `HahnExpansion` and `VdDL27`. -/
theorem isSatisfiable_TKVF_an (h : DMMFacts) (X : HahnExpansion) (hull : VdDL27) :
    (TKVF (hypogenous_TanD h) TexpD).IsSatisfiable := by
  obtain ⟨_, ⟨D⟩⟩ := exists_hahnTKVFModel_an h X hull
  exact D.isSatisfiable

/-- **Consequences of M4** (Theorem 2.13): `TKVF` is complete, and has a prime model, for the
intended theories. Assumes, besides the inputs of `isSatisfiable_TKVF_an`, Section 2's cited
hypotheses of Theorem 2.13 for `T_an^D`. -/
theorem isComplete_TKVF_an (h : DMMFacts) (X : HahnExpansion) (hull : VdDL27)
    {Tconvex : (convexLanguage LanD).Theory} (hTc : TConvexQE (hypogenous_TanD h) Tconvex)
    (hres : ResidualStep (hypogenous_TanD h) (epigenous_TexpD h))
    (hval : ValuationalStep (hypogenous_TanD h) (epigenous_TexpD h)) :
    (TKVF (hypogenous_TanD h) TexpD).IsComplete :=
  isComplete_TKVF _ _ hTc hres hval (isSatisfiable_TKVF_an h X hull)

theorem exists_prime_model_TKVF_an (h : DMMFacts) (X : HahnExpansion) (hull : VdDL27)
    {Tconvex : (convexLanguage LanD).Theory} (hTc : TConvexQE (hypogenous_TanD h) Tconvex)
    (hres : ResidualStep (hypogenous_TanD h) (epigenous_TexpD h))
    (hval : ValuationalStep (hypogenous_TanD h) (epigenous_TexpD h)) :
    ∃ P : Theory.ModelType.{0, 0, 0} (TKVF (hypogenous_TanD h) TexpD),
      ∀ (N : Type) [(LTK LanD).Structure N] [Nonempty N], N ⊨ TKVF (hypogenous_TanD h) TexpD →
        Nonempty (P ↪ₑ[LTK LanD] N) :=
  exists_prime_model_TKVF _ _ hTc hres hval (isSatisfiable_TKVF_an h X hull)

/-- **M5. `TCVF^♭` has a model** for the intended theories: the two-sorted structure `M^♭` of the
Hahn model, with `Γ = K` and `acπ = id`. -/
theorem exists_model_TCVFflat_an (h : DMMFacts) (X : HahnExpansion) (hull : VdDL27) :
    ∃ (V G : Type) (_ : LanD.Structure V) (_ : LanD.Structure G) (S : FlatData V G),
      S.ModelsTheory (TCVFflat (hypogenous_TanD h) TexpD) := by
  obtain ⟨_, ⟨D⟩⟩ := exists_hahnTKVFModel_an h X hull
  exact ⟨_, _, _, _, D.flat, D.flat_modelsTheory⟩

end PseudoExp.Section1
