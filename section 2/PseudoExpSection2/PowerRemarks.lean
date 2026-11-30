module

public import PseudoExpSection2.StarPrelim
public import PseudoExpSection2.FinitenessClaim
public import PseudoExpSection2.KTraces
import all Section2.ConvexLanguage
import all Section2.FieldCellTransfer
import all PseudoExpSection2.FinitenessClaim

/-!
# The paragraph after Definition 2.2: the power scheme, `vv` and `ac` of powers

The paragraph after Definition 2.2 makes two claims about the power scheme
`π(γ ^ r) = π(γ) ^ r` of (Ax♭. 3). Both are stated here in a model of `TKVF`, where `Γ` is `K`
(through `vv`, with `acπ` the identity), so that the power of `Γ` is the power of the `T`-model
`K`, the restriction of the power of `VF`.

* `power_scheme_of_rat`: when `ℰ = ℚ`, that is, every exponent is a quotient of integers, the
  scheme follows from the other axioms: `π` is a homomorphism on `K^×` and positive roots are
  unique.
* `TKVFModel.vv_pw` and `TKVFModel.ac_pw`: `vv(x ^ r) = vv(x) ^ r` and `ac(x ^ r) = ac(x) ^ r` for
  `x ∈ VF⁺` and `r ∈ ℰ`. As in the paper, write `x = π(vv x) · u` with `u` a positive unit and
  use the scheme for `π(vv x)`. For the unit, `res(u ^ r) = res(u) ^ r` comes from
  `abs_vv_pw_sub_one_lt`: powers map `1 + 𝔪` into `1 + 𝔪`.

That last fact uses the o-minimality of `T` (part of decision D1), through
`pw_strictMonoOn_or_strictAntiOn`: each named power with `r ≠ 0` is strictly monotone on `VF⁺`.
The proof uses only the cell form of o-minimality. A multiplicatively closed definable subset of
`(1, ∞)` that contains an interval `(1, ε)` is all of `(1, ∞)` (`Ioi_one_subset_of_mul_closed`).
So the set where `x ^ r > 1`, or the set where `x ^ r < 1`, is all of `(1, ∞)`. No cited input
is needed.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E]

/-! ### Integer powers -/

section IntPowers

variable {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [L.Structure M]
  {graph : E → L.Formula (Fin 2)}

theorem pw_zero (g : NamedFieldPowers M graph) {x : M} (hx : 0 < x) : pw g 0 x = 1 := by
  rw [pw_mk g 0 hx, g.zero]
  rfl

theorem pw_at_one (g : NamedFieldPowers M graph) (e : E) : pw g e 1 = 1 := by
  rw [pw_mk g e one_pos]
  have h : (⟨1, one_pos⟩ : PositiveField M) = 1 := rfl
  rw [h, map_one]
  rfl

theorem pw_natCast (g : NamedFieldPowers M graph) (n : ℕ) {x : M} (hx : 0 < x) :
    pw g (n : E) x = x ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, pw_zero g hx, pow_zero]
  | succ n ih =>
    have h := congrArg Subtype.val (g.add (n : E) 1 ⟨x, hx⟩)
    rw [Nat.cast_succ, pw_mk g _ hx, h]
    change (g.pow (n : E) ⟨x, hx⟩ : M) * (g.pow 1 ⟨x, hx⟩ : M) = _
    rw [← pw_mk g _ hx, ← pw_mk g _ hx, ih, pw_one g hx, pow_succ]

theorem pw_neg (g : NamedFieldPowers M graph) (e : E) {x : M} (hx : 0 < x) :
    pw g (-e) x = (pw g e x)⁻¹ := by
  have h := congrArg Subtype.val (g.add e (-e) ⟨x, hx⟩)
  rw [add_neg_cancel, g.zero] at h
  change (1 : M) = (g.pow e ⟨x, hx⟩ : M) * (g.pow (-e) ⟨x, hx⟩ : M) at h
  rw [pw_mk g _ hx, pw_mk g _ hx]
  exact eq_inv_of_mul_eq_one_right h.symm

theorem pw_intCast (g : NamedFieldPowers M graph) (a : ℤ) {x : M} (hx : 0 < x) :
    pw g (a : E) x = x ^ a := by
  cases a with
  | ofNat n => rw [Int.ofNat_eq_natCast, Int.cast_natCast, pw_natCast g n hx, zpow_natCast]
  | negSucc n => rw [Int.cast_negSucc, pw_neg g _ hx, pw_natCast g _ hx, zpow_negSucc]

end IntPowers

/-! ### The cross-section on integer powers -/

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] (D : SignedValuedData M)

theorem π_pos_of_mem {c : M} (hc : c ∈ D.K) (hc0 : 0 < c) : 0 < D.π c := by
  have h := D.vv_π c hc hc0.ne'
  rcases lt_trichotomy (D.π c) 0 with h' | h' | h'
  · have := D.vv_neg_of_neg h'; rw [h] at this; linarith
  · rw [h', D.vv_zero] at h; exact absurd h hc0.ne
  · exact h'

theorem π_pow {c : M} (hc : c ∈ D.K) (hc0 : c ≠ 0) (n : ℕ) : D.π (c ^ n) = D.π c ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, D.π_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, D.π_mul _ (D.K.pow_mem hc n) _ hc (pow_ne_zero n hc0) hc0, ih]

theorem π_inv {c : M} (hc : c ∈ D.K) (hc0 : c ≠ 0) : D.π c⁻¹ = (D.π c)⁻¹ := by
  have h := D.π_mul c hc c⁻¹ (D.K.inv_mem hc) hc0 (inv_ne_zero hc0)
  rw [mul_inv_cancel₀ hc0, D.π_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem π_zpow {c : M} (hc : c ∈ D.K) (hc0 : c ≠ 0) (a : ℤ) : D.π (c ^ a) = D.π c ^ a := by
  cases a with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, D.π_pow hc hc0]
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, D.π_inv (D.K.pow_mem hc _) (pow_ne_zero _ hc0),
      D.π_pow hc hc0]

/-- Conversely to `abs_lt_of_abs_vv_lt_one`, an element smaller than every positive element of
`K` is in `𝔪`. -/
theorem abs_vv_lt_one_of_forall {m : M} (h : ∀ k ∈ D.K, 0 < k → |m| < k) : |D.vv m| < 1 := by
  by_contra hge
  push Not at hge
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [D.vv_zero, abs_zero] at hge
    linarith
  have hle : |D.vv m| ≤ 1 := by
    have := D.vv_mono (h 1 D.K.one_mem one_pos).le
    rwa [D.vv_abs, D.vv_one] at this
  have heq : |D.vv m| = 1 := le_antisymm hle hge
  have hk : D.ac m ∈ D.K := D.ac_mem m hm0
  have hk0 : D.ac m ≠ 0 := D.ac_ne_zero m hm0
  have habs : |D.ac m| ∈ D.K := by
    rcases abs_choice (D.ac m) with h' | h' <;> rw [h']
    · exact hk
    · exact D.K.neg_mem hk
  have h2 : (2 : M) ∈ D.K := by norm_num
  have hpos : 0 < |D.ac m| / 2 := by positivity
  have hK2 : |D.ac m| / 2 ∈ D.K := D.K.div_mem habs h2
  have h1 := h _ hK2 hpos
  have h3 := D.abs_lt_of_abs_vv_lt_one (D.ac_res m heq) hK2 hpos
  have h4 : |D.ac m| < |D.ac m| / 2 + |D.ac m| / 2 := by
    rw [abs_lt] at h1 h3 ⊢
    constructor <;> linarith
  linarith

end SignedValuedData

/-! ### (a) When `ℰ = ℚ`, the power scheme follows from the other axioms -/

/-- The paragraph after Definition 2.2, first claim: when every exponent is a quotient of integers
(`ℰ = ℚ`), the power scheme `π(c ^ r) = π(c) ^ r` holds for any cross-section `π` that is a
homomorphism on `K^×` with `vv ∘ π = id`, once `K` is closed under the function symbols of `L_T`.
The hypotheses are those of `SignedValuedData` (Ax. 2–4 without the scheme) and (Ax. 1). -/
theorem power_scheme_of_rat (hT : Hypogenous T E)
    (hrat : ∀ e : E, ∃ (a : ℤ) (b : ℕ), 0 < b ∧ (b : E) * e = a)
    {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [L.Structure M] [M ⊨ T]
    (D : SignedValuedData M)
    (hK : ∀ {n} (f : L.Functions n) (x : Fin n → M), (∀ i, x i ∈ D.K) → funMap f x ∈ D.K)
    (g : NamedFieldPowers M hT.graph) :
    ∀ (e : E) (c y z : M), c ∈ D.K → 0 < c → (hT.graph e).Realize ![c, y] →
      (hT.graph e).Realize ![D.π c, z] → D.π y = z := by
  intro e c y z hc hc0 hy hz
  rw [realize_graph_iff g] at hy hz
  subst hy hz
  obtain ⟨a, b, hb, hab⟩ := hrat e
  have hπc := D.π_pos_of_mem hc hc0
  have hy0 := pw_pos g e hc0
  have hyK : pw g e c ∈ D.K := pw_mem_of_closed hT g _ hK e hc
  have hπy := D.π_pos_of_mem hyK hy0
  have key : ∀ x : M, 0 < x → pw g e x ^ b = x ^ a := fun x hx => by
    rw [← pw_natCast g b (pw_pos g e hx), pw_comp g _ _ hx, hab, pw_intCast g a hx]
  apply (pow_left_inj₀ hπy.le (pw_pos g e hπc).le hb.ne').mp
  rw [key _ hπc, ← D.π_pow hyK hy0.ne', key _ hc0, D.π_zpow hc hc0.ne']

/-! ### Monotonicity of the named powers -/

section Monotone

variable {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M]

/-- A multiplicatively closed subset `S` of `(1, ∞)` that contains an interval `(1, ε)`, and whose
complement in `(1, ∞)` has a good lower end (as for a definable set in an o-minimal structure),
is all of `(1, ∞)`. -/
theorem Ioi_one_subset_of_mul_closed {S : Set M} (hS : S ⊆ Set.Ioi 1)
    (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) {ε : M} (hε : 1 < ε) (hεS : Set.Ioo 1 ε ⊆ S)
    (hgood : LowerGood (Set.Ioi 1 \ S)) : Set.Ioi 1 ⊆ S := by
  have _ := hS
  rcases hgood with h | ⟨b, hb⟩ | ⟨α, hα, -⟩
  · intro x hx
    by_contra hxS
    have hx' : x ∈ Set.Ioi (1 : M) \ S := ⟨hx, hxS⟩
    rw [h] at hx'
    exact hx'
  · exfalso
    have h1 := (hb (show min b 1 - 1 < b by linarith [min_le_left b 1])).1
    have h2 : (1 : M) < min b 1 - 1 := h1
    linarith [min_le_right b 1]
  · exfalso
    have below : ∀ x, 1 < x → x < α → x ∈ S := fun x h1 h2 => by
      by_contra hxS
      exact absurd (hα.1 ⟨h1, hxS⟩) (not_le.mpr h2)
    have hεα : ε ≤ α := hα.2 fun d hd => by
      by_contra h
      exact hd.2 (hεS ⟨hd.1, not_le.mp h⟩)
    have h1 : 1 < (1 + α) / 2 := by linarith
    have h2 : (1 + α) / 2 < α := by linarith
    have hsq : α < (1 + α) / 2 * ((1 + α) / 2) := by nlinarith
    have hlb : (1 + α) / 2 * ((1 + α) / 2) ∈ lowerBounds (Set.Ioi 1 \ S) := fun d hd => by
      by_contra hlt
      push Not at hlt
      have hd1 : 1 < d := hd.1
      by_cases hdα : d < α
      · exact hd.2 (below d hd1 hdα)
      · push Not at hdα
        have hhpos : 0 < (1 + α) / 2 := by linarith
        have hq1 : 1 < d / ((1 + α) / 2) := by rw [lt_div_iff₀ hhpos]; linarith
        have hq2 : d / ((1 + α) / 2) < α := by
          have : d / ((1 + α) / 2) < (1 + α) / 2 := by rw [div_lt_iff₀ hhpos]; exact hlt
          linarith
        have := hmul _ (below _ h1 h2) _ (below _ hq1 hq2)
        rw [mul_div_cancel₀ d hhpos.ne'] at this
        exact hd.2 this
    exact absurd (hα.2 hlb) (not_le.mpr hsq)

omit [IsStrictOrderedRing M] in
theorem definable₁_Ioi_of_interprets [L.Structure M] {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := M) F) (c : M) :
    (Set.univ : Set M).Definable₁ L (Set.Ioi c) := by
  show (Set.univ : Set M).Definable L {x : Fin 1 → M | x 0 ∈ Set.Ioi c}
  rw [Set.definable_iff_exists_formula_sum]
  refine ⟨∼(Relations.formula₂ F.le (Term.var (Sum.inr 0))
    (Term.var (Sum.inl ⟨c, Set.mem_univ c⟩))), ?_⟩
  ext x
  simp only [Set.mem_Ioi, Set.mem_ofPred_eq, Formula.realize_not, Formula.realize_rel₂,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl]
  rw [hF.le]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, not_le]

omit [IsStrictOrderedRing M] in
theorem definable₁_Iio_of_interprets [L.Structure M] {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := M) F) (c : M) :
    (Set.univ : Set M).Definable₁ L (Set.Iio c) := by
  show (Set.univ : Set M).Definable L {x : Fin 1 → M | x 0 ∈ Set.Iio c}
  rw [Set.definable_iff_exists_formula_sum]
  refine ⟨∼(Relations.formula₂ F.le (Term.var (Sum.inl ⟨c, Set.mem_univ c⟩))
    (Term.var (Sum.inr 0))), ?_⟩
  ext x
  simp only [Set.mem_Iio, Set.mem_ofPred_eq, Formula.realize_not, Formula.realize_rel₂,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl]
  rw [hF.le]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, not_le]

/-- The points `x > 1` whose power lies in a definable set form a definable set. -/
theorem definable₁_pw_preimage (hT : Hypogenous T E) [L.Structure M]
    (hF : InterpretsOrderedFieldTerms (A := M) hT.terms) (g : NamedFieldPowers M hT.graph)
    (e : E) {B : Set M} (hB : (Set.univ : Set M).Definable₁ L B) :
    (Set.univ : Set M).Definable₁ L {x | 1 < x ∧ pw g e x ∈ B} := by
  have hG : (Set.univ : Set M).Definable L {v : Fin 2 → M | (hT.graph e).Realize v} := by
    rw [Set.definable_iff_exists_formula_sum]
    refine ⟨(hT.graph e).relabel Sum.inr, ?_⟩
    ext v
    simp only [Set.mem_ofPred_eq, Formula.realize_relabel, Sum.elim_comp_inr]
  let σ : Fin 2 → Fin 1 ⊕ Fin 1 := ![Sum.inl 0, Sum.inr 0]
  let S : Set ((Fin 1 ⊕ Fin 1) → M) :=
    ((fun w => w ∘ σ) ⁻¹' {v | (hT.graph e).Realize v}) ∩
    ((fun w => w ∘ fun _ : Fin 1 => Sum.inl 0) ⁻¹' {x : Fin 1 → M | x 0 ∈ Set.Ioi 1}) ∩
    ((fun w => w ∘ fun _ : Fin 1 => Sum.inr 0) ⁻¹' {x : Fin 1 → M | x 0 ∈ B})
  have hS : (Set.univ : Set M).Definable L S :=
    ((hG.preimage_comp σ).inter ((definable₁_Ioi_of_interprets hF 1).preimage_comp _)).inter
      (hB.preimage_comp _)
  have hcomp : ∀ x u : Fin 1 → M, (Sum.elim x u ∘ σ) = ![x 0, u 0] := fun x u => by
    funext i
    fin_cases i <;> rfl
  have heq : {x : Fin 1 → M | x 0 ∈ {y : M | 1 < y ∧ pw g e y ∈ B}} =
      {v : Fin 1 → M | ∃ u : Fin 1 → M, Sum.elim v u ∈ S} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun _ => pw g e (x 0), ⟨⟨?_, h1⟩, h2⟩⟩
      show (hT.graph e).Realize (Sum.elim x (fun _ => pw g e (x 0)) ∘ σ)
      rw [hcomp, realize_graph_iff g]
    · rintro ⟨u, ⟨hg, h1⟩, h2⟩
      have hg' : (hT.graph e).Realize (Sum.elim x u ∘ σ) := hg
      rw [hcomp, realize_graph_iff g] at hg'
      refine ⟨h1, ?_⟩
      rw [hg']
      exact h2
  show (Set.univ : Set M).Definable L {x : Fin 1 → M | x 0 ∈ {y : M | 1 < y ∧ pw g e y ∈ B}}
  rw [heq]
  exact hS.exists_of_finite

/-- In a model of the o-minimal theory `T`, each named power with a nonzero exponent is strictly
monotone on the positive elements. -/
theorem pw_strictMonoOn_or_strictAntiOn (hT : Hypogenous T E) [L.Structure M] [M ⊨ T]
    (hF : InterpretsOrderedFieldTerms (A := M) hT.terms) (g : NamedFieldPowers M hT.graph)
    {e : E} (he : e ≠ 0) :
    StrictMonoOn (pw g e) (Set.Ioi 0) ∨ StrictAntiOn (pw g e) (Set.Ioi 0) := by
  have hom : IsOMinimal (K := M) L := hT.ominimal M hF
  have hSpd := definable₁_pw_preimage hT hF g e (definable₁_Ioi_of_interprets hF 1)
  have hSnd := definable₁_pw_preimage hT hF g e (definable₁_Iio_of_interprets hF 1)
  have hgood : ∀ S : Set M, (Set.univ : Set M).Definable₁ L S → LowerGood (Set.Ioi 1 \ S) :=
    fun S hS => lowerGood_of_cells (hom _ ((definable₁_Ioi_of_interprets hF 1).sdiff hS))
  have hne : ∀ x : M, 1 < x → pw g e x ≠ 1 := by
    intro x hx h
    have := pw_inv_pw g he (by linarith : (0 : M) < x)
    rw [h, pw_at_one] at this
    linarith
  have hsplit : ∀ x : M, 1 < x →
      x ∈ {x : M | 1 < x ∧ pw g e x ∈ Set.Ioi 1} ∨ x ∈ {x : M | 1 < x ∧ pw g e x ∈ Set.Iio 1} :=
    fun x hx => (lt_or_gt_of_ne (hne x hx)).elim (fun h => Or.inr ⟨hx, h⟩)
      (fun h => Or.inl ⟨hx, h⟩)
  have hSp_mul : ∀ x ∈ {x : M | 1 < x ∧ pw g e x ∈ Set.Ioi 1},
      ∀ y ∈ {x : M | 1 < x ∧ pw g e x ∈ Set.Ioi 1},
      x * y ∈ {x : M | 1 < x ∧ pw g e x ∈ Set.Ioi 1} := by
    rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩
    have hx2' : 1 < pw g e x := hx2
    have hy2' : 1 < pw g e y := hy2
    refine ⟨by nlinarith, ?_⟩
    show 1 < pw g e (x * y)
    rw [pw_mul g e (by linarith) (by linarith)]
    nlinarith
  have hSn_mul : ∀ x ∈ {x : M | 1 < x ∧ pw g e x ∈ Set.Iio 1},
      ∀ y ∈ {x : M | 1 < x ∧ pw g e x ∈ Set.Iio 1},
      x * y ∈ {x : M | 1 < x ∧ pw g e x ∈ Set.Iio 1} := by
    rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩
    have hx2' : pw g e x < 1 := hx2
    have hy2' : pw g e y < 1 := hy2
    have hx0 := pw_pos g e (by linarith : (0 : M) < x)
    have hy0 := pw_pos g e (by linarith : (0 : M) < y)
    refine ⟨by nlinarith, ?_⟩
    show pw g e (x * y) < 1
    rw [pw_mul g e (by linarith) (by linarith)]
    nlinarith
  have mono_of : Set.Ioi 1 ⊆ {x : M | 1 < x ∧ pw g e x ∈ Set.Ioi 1} →
      StrictMonoOn (pw g e) (Set.Ioi 0) := by
    intro h x hx y _ hxy
    have hx0 : (0 : M) < x := hx
    have hq : 1 < y / x := by rw [one_lt_div hx0]; exact hxy
    have h1 : 1 < pw g e (y / x) := (h hq).2
    have hy_eq : y = x * (y / x) := by field_simp
    rw [hy_eq, pw_mul g e hx0 (by linarith)]
    have := pw_pos g e hx0
    nlinarith
  have anti_of : Set.Ioi 1 ⊆ {x : M | 1 < x ∧ pw g e x ∈ Set.Iio 1} →
      StrictAntiOn (pw g e) (Set.Ioi 0) := by
    intro h x hx y _ hxy
    have hx0 : (0 : M) < x := hx
    have hq : 1 < y / x := by rw [one_lt_div hx0]; exact hxy
    have h1 : pw g e (y / x) < 1 := (h hq).2
    have hy_eq : y = x * (y / x) := by field_simp
    rw [hy_eq, pw_mul g e hx0 (by linarith)]
    have := pw_pos g e hx0
    nlinarith
  rcases lowerGood_of_cells (hom _ hSpd) with h | ⟨b, hb⟩ | ⟨α, hα, hα'⟩
  · right
    apply anti_of
    intro x hx
    rcases hsplit x hx with h' | h'
    · rw [h] at h'
      exact absurd h' (Set.notMem_empty _)
    · exact h'
  · exfalso
    have h1 := (hb (show min b 1 - 1 < b by linarith [min_le_left b 1])).1
    linarith [min_le_right b 1]
  · have h1α : 1 ≤ α := hα.2 fun x hx => hx.1.le
    rcases h1α.lt_or_eq with h1α | h1α
    · right
      apply anti_of
      refine Ioi_one_subset_of_mul_closed (fun x hx => hx.1) hSn_mul h1α ?_ (hgood _ hSnd)
      rintro x ⟨hx1, hxα⟩
      rcases hsplit x hx1 with h' | h'
      · exact absurd (hα.1 h') (not_le.mpr hxα)
      · exact h'
    · left
      apply mono_of
      subst h1α
      rcases hα' with hmem | ⟨ε, hε, hεS⟩
      · exact absurd hmem.1 (lt_irrefl _)
      · exact Ioi_one_subset_of_mul_closed (fun x hx => hx.1) hSp_mul hε hεS (hgood _ hSpd)

end Monotone

/-! ### (b) `vv` and `ac` of powers -/

namespace TKVFModel

variable {hT : Hypogenous T E} {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M]
  [TopologicalSpace M] [OrderTopology M] [L.Structure M] (D : TKVFModel hT hexp M)

/-- The powers map `1 + 𝔪` into `1 + 𝔪`. -/
theorem abs_vv_pw_sub_one_lt (g : NamedFieldPowers M hT.graph) (e : E) {w : M} (hw : 0 < w)
    (hw1 : |D.vv (w - 1)| < 1) : |D.vv (pw g e w - 1)| < 1 := by
  by_cases he : e = 0
  · subst he
    rw [pw_zero g hw, sub_self, D.vv_zero, abs_zero]
    exact one_pos
  have : M ⊨ T := D.models_T
  have hmono := pw_strictMonoOn_or_strictAntiOn hT D.interprets_terms g he
  have hf1 : pw g e 1 = 1 := pw_at_one g e
  have key : ∀ k ∈ D.K, 0 < k → k < 1 → |pw g e w - 1| < k := by
    intro k hk hk0 hk1
    have hp0 : (0 : M) < 1 + k := by linarith
    have hm0 : (0 : M) < 1 - k := by linarith
    have ha0 : 0 < pw g e⁻¹ (1 + k) := pw_pos g _ hp0
    have ha'0 : 0 < pw g e⁻¹ (1 - k) := pw_pos g _ hm0
    have haK : pw g e⁻¹ (1 + k) ∈ D.K := D.pw_mem_K g _ (D.K.add_mem D.K.one_mem hk)
    have ha'K : pw g e⁻¹ (1 - k) ∈ D.K := D.pw_mem_K g _ (D.K.sub_mem D.K.one_mem hk)
    have hfa : pw g e (pw g e⁻¹ (1 + k)) = 1 + k := by
      rw [pw_comp g _ _ hp0, mul_inv_cancel₀ he, pw_one g hp0]
    have hfa' : pw g e (pw g e⁻¹ (1 - k)) = 1 - k := by
      rw [pw_comp g _ _ hm0, mul_inv_cancel₀ he, pw_one g hm0]
    have hw' : w ∈ Set.Ioi (0 : M) := hw
    rcases hmono with hm | hm
    · have ha1 : 1 < pw g e⁻¹ (1 + k) := by
        by_contra h
        push Not at h
        have := hm.monotoneOn ha0 (Set.mem_Ioi.mpr one_pos) h
        rw [hfa, hf1] at this
        linarith
      have ha'1 : pw g e⁻¹ (1 - k) < 1 := by
        by_contra h
        push Not at h
        have := hm.monotoneOn (Set.mem_Ioi.mpr one_pos) ha'0 h
        rw [hfa', hf1] at this
        linarith
      have hminK : min (pw g e⁻¹ (1 + k) - 1) (1 - pw g e⁻¹ (1 - k)) ∈ D.K := by
        rcases min_choice (pw g e⁻¹ (1 + k) - 1) (1 - pw g e⁻¹ (1 - k)) with h | h <;> rw [h]
        · exact D.K.sub_mem haK D.K.one_mem
        · exact D.K.sub_mem D.K.one_mem ha'K
      have hδ := D.abs_lt_of_abs_vv_lt_one hw1 hminK (lt_min (by linarith) (by linarith))
      rw [abs_lt] at hδ
      have hlt1 : w < pw g e⁻¹ (1 + k) := by
        linarith [min_le_left (pw g e⁻¹ (1 + k) - 1) (1 - pw g e⁻¹ (1 - k))]
      have hlt2 : pw g e⁻¹ (1 - k) < w := by
        linarith [min_le_right (pw g e⁻¹ (1 + k) - 1) (1 - pw g e⁻¹ (1 - k))]
      have h1 := hm hw' ha0 hlt1
      have h2 := hm ha'0 hw' hlt2
      rw [hfa] at h1
      rw [hfa'] at h2
      rw [abs_lt]
      constructor <;> linarith
    · have ha1 : pw g e⁻¹ (1 + k) < 1 := by
        by_contra h
        push Not at h
        have := hm.antitoneOn (Set.mem_Ioi.mpr one_pos) ha0 h
        rw [hfa, hf1] at this
        linarith
      have ha'1 : 1 < pw g e⁻¹ (1 - k) := by
        by_contra h
        push Not at h
        have := hm.antitoneOn ha'0 (Set.mem_Ioi.mpr one_pos) h
        rw [hfa', hf1] at this
        linarith
      have hminK : min (1 - pw g e⁻¹ (1 + k)) (pw g e⁻¹ (1 - k) - 1) ∈ D.K := by
        rcases min_choice (1 - pw g e⁻¹ (1 + k)) (pw g e⁻¹ (1 - k) - 1) with h | h <;> rw [h]
        · exact D.K.sub_mem D.K.one_mem haK
        · exact D.K.sub_mem ha'K D.K.one_mem
      have hδ := D.abs_lt_of_abs_vv_lt_one hw1 hminK (lt_min (by linarith) (by linarith))
      rw [abs_lt] at hδ
      have hlt1 : pw g e⁻¹ (1 + k) < w := by
        linarith [min_le_left (1 - pw g e⁻¹ (1 + k)) (pw g e⁻¹ (1 - k) - 1)]
      have hlt2 : w < pw g e⁻¹ (1 - k) := by
        linarith [min_le_right (1 - pw g e⁻¹ (1 + k)) (pw g e⁻¹ (1 - k) - 1)]
      have h1 := hm ha0 hw' hlt1
      have h2 := hm hw' ha'0 hlt2
      rw [hfa] at h1
      rw [hfa'] at h2
      rw [abs_lt]
      constructor <;> linarith
  apply D.abs_vv_lt_one_of_forall
  intro k hk hk0
  have h2 : (2 : M) ∈ D.K := by norm_num
  have hhalf : (1 / 2 : M) ∈ D.K := D.K.div_mem D.K.one_mem h2
  have hminK : min k (1 / 2) ∈ D.K := by
    rcases min_choice k (1 / 2 : M) with h | h <;> rw [h]
    · exact hk
    · exact hhalf
  have := key _ hminK (lt_min hk0 (by norm_num)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  exact lt_of_lt_of_le this (min_le_left _ _)

/-- On a positive unit `u`, the powers keep the value `1` and commute with `ac`. -/
theorem pw_unit (g : NamedFieldPowers M hT.graph) (e : E) {u : M} (hu : 0 < u)
    (hvu : D.vv u = 1) : D.vv (pw g e u) = 1 ∧ D.ac (pw g e u) = pw g e (D.ac u) := by
  have hk : D.ac u ∈ D.K := D.ac_mem u hu.ne'
  have hk0 : 0 < D.ac u := D.ac_pos_of_vv_eq_one hvu
  have hw : 0 < u / D.ac u := div_pos hu hk0
  have hvk : D.vv (D.ac u) = 1 := D.vv_of_mem_of_pos hk hk0
  have hvw : D.vv (u / D.ac u) = 1 := by rw [D.vv_div hk0.ne', hvu, hvk, div_one]
  have hacw : D.ac (u / D.ac u) = 1 := by
    rw [div_eq_mul_inv, D.ac_mul, D.ac_of_mem _ (D.K.inv_mem hk) (inv_ne_zero hk0.ne'),
      mul_inv_cancel₀ hk0.ne']
  have hw1 : |D.vv (u / D.ac u - 1)| < 1 := by
    have := D.ac_res (u / D.ac u) (by rw [hvw, abs_one])
    rwa [hacw, show (1 : M) - u / D.ac u = -(u / D.ac u - 1) by ring, D.vv_neg, abs_neg] at this
  have hδ := D.abs_vv_pw_sub_one_lt g e hw hw1
  have hpw_eq : pw g e (u / D.ac u) = 1 + (pw g e (u / D.ac u) - 1) := by ring
  have hvpw : D.vv (pw g e (u / D.ac u)) = 1 := by rw [hpw_eq]; exact D.vv_one_add hδ
  have hacpw : D.ac (pw g e (u / D.ac u)) = 1 := by rw [hpw_eq]; exact D.ac_one_add hδ
  have hpk : pw g e (D.ac u) ∈ D.K := D.pw_mem_K g e hk
  have hpk0 : 0 < pw g e (D.ac u) := pw_pos g e hk0
  have hsplit : pw g e u = pw g e (D.ac u) * pw g e (u / D.ac u) := by
    rw [← pw_mul g e hk0 hw]
    congr 1
    field_simp
  rw [hsplit]
  refine ⟨?_, ?_⟩
  · rw [D.vv_mul, D.vv_of_mem_of_pos hpk hpk0, hvpw, one_mul]
  · rw [D.ac_mul, D.ac_of_mem _ hpk hpk0.ne', hacpw, mul_one]

/-- `x ^ r = π(vv(x) ^ r) · u ^ r` with `u = x / π(vv x)` a positive unit. -/
theorem pw_eq_π_mul (g : NamedFieldPowers M hT.graph) (e : E) {x : M} (hx : 0 < x) :
    pw g e x = D.π (pw g e (D.vv x)) * pw g e (x / D.π (D.vv x)) := by
  have hvx : 0 < D.vv x := D.vv_pos hx
  have hvxK : D.vv x ∈ D.K := D.vv_mem x hx.ne'
  have hπ : 0 < D.π (D.vv x) := D.π_pos hvxK hvx
  have hu : 0 < x / D.π (D.vv x) := div_pos hx hπ
  rw [D.π_pw g e hvxK hvx, ← pw_mul g e hπ hu]
  congr 1
  field_simp

/-- The paragraph after Definition 2.2: `vv(x ^ r) = vv(x) ^ r` for `x ∈ VF⁺` and `r ∈ ℰ`. -/
theorem vv_pw (g : NamedFieldPowers M hT.graph) (e : E) {x : M} (hx : 0 < x) :
    D.vv (pw g e x) = pw g e (D.vv x) := by
  have hvx : 0 < D.vv x := D.vv_pos hx
  have hvxK : D.vv x ∈ D.K := D.vv_mem x hx.ne'
  have hπ : 0 < D.π (D.vv x) := D.π_pos hvxK hvx
  have hu : 0 < x / D.π (D.vv x) := div_pos hx hπ
  have hvu : D.vv (x / D.π (D.vv x)) = 1 := D.vv_div_π_vv hx.ne'
  have hpv : pw g e (D.vv x) ∈ D.K := D.pw_mem_K g e hvxK
  have hpv0 : 0 < pw g e (D.vv x) := pw_pos g e hvx
  rw [D.pw_eq_π_mul g e hx, D.vv_mul, D.vv_π _ hpv hpv0.ne', (D.pw_unit g e hu hvu).1, mul_one]

/-- The paragraph after Definition 2.2: `ac(x ^ r) = ac(x) ^ r` for `x ∈ VF⁺` and `r ∈ ℰ`. -/
theorem ac_pw (g : NamedFieldPowers M hT.graph) (e : E) {x : M} (hx : 0 < x) :
    D.ac (pw g e x) = pw g e (D.ac x) := by
  have hvx : 0 < D.vv x := D.vv_pos hx
  have hvxK : D.vv x ∈ D.K := D.vv_mem x hx.ne'
  have hπ : 0 < D.π (D.vv x) := D.π_pos hvxK hvx
  have hu : 0 < x / D.π (D.vv x) := div_pos hx hπ
  have hvu : D.vv (x / D.π (D.vv x)) = 1 := D.vv_div_π_vv hx.ne'
  have hpv : pw g e (D.vv x) ∈ D.K := D.pw_mem_K g e hvxK
  have hpv0 : 0 < pw g e (D.vv x) := pw_pos g e hvx
  rw [D.pw_eq_π_mul g e hx, D.ac_mul, D.ac_π _ hpv hpv0.ne', (D.pw_unit g e hu hvu).2,
    D.ac_div_π_vv hx.ne', ← pw_mul g e hvx (D.ac_div_vv_pos hx.ne')]
  congr 1
  field_simp

end TKVFModel

end PseudoExp.Section2
