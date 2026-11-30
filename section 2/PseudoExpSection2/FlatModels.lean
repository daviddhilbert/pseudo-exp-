module

public import PseudoExpSection2.FlatTheory
public import PseudoExpSection2.Prop29Flat
import all Section2.ConvexLanguage

/-!
# The models of `TCVF^♭` are those of `TKVF`

* `TKVFModel.flat`: the `TCVF^♭`-structure `M^♭` of a model `M` of `TKVF`, with sorts `VF = M` and
  `Γ = K`. It is a model of `TCVF^♭` (`TKVFModel.flat_modelsTheory`), and satisfaction in it is the
  reading of `L_TΓ^♭`-formulas used for Theorem 2.5 (`TKVFModel.sat_flat_iff`).
* Conversely, every model `S` of `TCVF^♭` is isomorphic to `M^♭` for a model `M` of `TKVF` on its
  `VF`-sort (`exists_flatIso_of_models`): `vv` of `M` is `acπ ∘ vv`, `π` of `M` is
  `π ∘ acπ⁻¹`, and the isomorphism is the identity on `VF` and `acπ` on `Γ`. This is the
  interpretation in the proof of Theorem 2.13.

Consequently Theorem 2.5, Corollary 2.6 and Proposition 2.9 hold for all models of `TCVF^♭`
(section `Transfer`: `theorem_2_5_flat`, `corollary_2_6_complete_flat`, `prop_2_9_flat`).
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}

/-! ### `M^♭` -/

section OfTKVF

variable {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

variable (D : TKVFModel hT hexp M)

theorem vv_mem_K' (x : M) : D.vv x ∈ D.K := by
  by_cases hx : x = 0
  · rw [hx, D.vv_zero]; exact D.K.zero_mem
  · exact D.vv_mem x hx

theorem k_coe_abs (x : D.kSubstructure) : ((|x| : D.kSubstructure) : M) = |(x : M)| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg ((D.k_le_iff 0 x).mp h)]
  · rw [abs_of_neg h, abs_of_neg ((D.k_lt_iff x 0).mp h)]
    rfl

theorem k_abs_le_one_iff (x : D.kSubstructure) : |x| ≤ 1 ↔ |(x : M)| ≤ 1 := by
  rw [D.k_le_iff, k_coe_abs]; rfl

theorem k_abs_lt_one_iff (x : D.kSubstructure) : |x| < 1 ↔ |(x : M)| < 1 := by
  rw [D.k_lt_iff, k_coe_abs]; rfl

theorem k_abs_eq_one_iff (x : D.kSubstructure) : |x| = 1 ↔ |(x : M)| = 1 := by
  rw [← k_coe_abs]
  exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩

/-- `M^♭`: the `TCVF^♭`-structure of a model of `TKVF`, with `Γ = K`, `acπ = id`. -/
noncomputable def flat : FlatData M D.kSubstructure where
  K := D.K
  vv x := ⟨D.vv x, D.vv_mem_K' x⟩
  ac := D.ac
  π γ := D.π γ
  expV := D.exp
  logV := D.log
  expG γ := ⟨D.exp γ, D.exp_mem _ γ.2⟩
  logG γ := ⟨D.log γ, D.log_mem _ γ.2⟩

/-- The value in `M` of an element of a sort of `M^♭`. -/
@[expose] def flatVal : (s : FSort) → FCar M D.kSubstructure s → M
  | .vf => id
  | .g => Subtype.val

theorem flatVal_injective (s : FSort) : Function.Injective (D.flatVal s) := by
  cases s
  · exact fun _ _ h => h
  · exact Subtype.val_injective

theorem realize_eq_flatVal {nv ng : ℕ} (xv : Fin nv → M) (xg : Fin ng → D.kSubstructure)
    {s : FSort} (t : FTerm L nv ng s) :
    (letI := D.toLTKStructure; t.realize xv (fun j => (xg j : M))) =
      D.flatVal s (t.eval D.flat xv xg) := by
  letI := D.toLTKStructure
  induction t with
  | varV i => rfl
  | varG j => rfl
  | funV f ts ih =>
    show funMap (L := LTK L) (Sum.inl f) (fun i => (ts i).realize _ _) =
      funMap (L := L) f (fun i => (ts i).eval D.flat xv xg)
    simp only [ih]
    rfl
  | funG f ts ih =>
    show funMap (L := LTK L) (Sum.inl f) (fun i => (ts i).realize _ _) =
      ((funMap (L := L) f (fun i => (ts i).eval D.flat xv xg) : D.kSubstructure) : M)
    simp only [ih]
    rfl
  | vv t ih | ac t ih | pi t ih | expV t ih | logV t ih | expG t ih | logG t ih =>
    show tkFun L _ (t.realize _ _) = _
    rw [ih]
    rfl

/-- Satisfaction in `M^♭` is the reading of `L_TΓ^♭`-formulas in `M` (`FForm.Realize`). -/
theorem sat_flat_iff : ∀ {nv ng : ℕ} (φ : FForm L nv ng) (xv : Fin nv → M)
    (xg : Fin ng → D.kSubstructure),
    φ.Sat D.flat xv xg ↔ (letI := D.toLTKStructure; φ.Realize xv (fun j => (xg j : M)))
  | _, _, .falsum, _, _ => Iff.rfl
  | _, _, .equal t t', xv, xg => by
    letI := D.toLTKStructure
    show _ ↔ t.realize _ _ = t'.realize _ _
    rw [realize_eq_flatVal, realize_eq_flatVal]
    exact (D.flatVal_injective _).eq_iff.symm
  | _, _, .relV R ts, xv, xg => by
    letI := D.toLTKStructure
    show _ ↔ RelMap (L := LTK L) (Sum.inl R) (fun i => (ts i).realize _ _)
    simp only [realize_eq_flatVal]
    rfl
  | _, _, .relG R ts, xv, xg => by
    letI := D.toLTKStructure
    show _ ↔ RelMap (L := LTK L) (Sum.inl R) (fun i => (ts i).realize _ _)
    simp only [realize_eq_flatVal]
    rfl
  | _, _, .K t, xv, xg => by
    letI := D.toLTKStructure
    show _ ↔ tkK L (t.realize _ _)
    rw [realize_eq_flatVal]
    rfl
  | _, _, .imp φ ψ, xv, xg => by
    show (_ → _) ↔ (_ → _)
    rw [sat_flat_iff φ, sat_flat_iff ψ]
  | _, _, .allV φ, xv, xg => by
    show (∀ x, _) ↔ (∀ x, _)
    exact forall_congr' fun x => sat_flat_iff φ _ _
  | n, m, .allG φ, xv, xg => by
    letI := D.toLTKStructure
    show (∀ x : D.kSubstructure, _) ↔ (∀ x : M, tkK L x → _)
    constructor
    · intro h x hx
      have := (sat_flat_iff φ xv (Fin.snoc xg ⟨x, hx⟩)).mp (h ⟨x, hx⟩)
      rwa [show (fun j => ((Fin.snoc xg ⟨x, hx⟩ : Fin (m + 1) → D.kSubstructure) j : M)) =
        Fin.snoc (fun j => (xg j : M)) x from (Fin.comp_snoc Subtype.val xg ⟨x, hx⟩)] at this
    · intro h x
      refine (sat_flat_iff φ xv (Fin.snoc xg x)).mpr ?_
      rw [show (fun j => ((Fin.snoc xg x : Fin (m + 1) → D.kSubstructure) j : M)) =
        Fin.snoc (fun j => (xg j : M)) (x : M) from (Fin.comp_snoc Subtype.val xg x)]
      exact h x x.2

theorem flat_singleProp (a : FlatAxiom) : flatSingleProp D.flat a := by
  have acπ : ∀ γ : D.kSubstructure, D.ac (D.π γ) = γ :=
    fun γ => D.toSignedValuedData.ac_π_of_mem γ.2
  cases a
  · exact Subtype.ext D.vv_zero
  · exact fun x hx h => D.vv_ne_zero x hx (congrArg Subtype.val h)
  · exact fun x y => Subtype.ext (D.vv_mul x y)
  · exact fun x y hxy => (D.k_le_iff _ _).mpr (D.vv_mono hxy)
  · exact fun x hx => (D.k_abs_le_one_iff _).mpr (D.abs_vv_le_one_of_mem x hx)
  · exact D.ac_zero
  · exact fun x hx => ⟨D.ac_mem x hx, D.ac_ne_zero x hx⟩
  · exact D.ac_mul
  · intro x hx
    exact (D.k_abs_lt_one_iff _).mpr (D.ac_res x ((D.k_abs_eq_one_iff (D.flat.vv x)).mp hx))
  · exact D.ac_of_mem
  · intro x y hx hy hxy
    exact D.ac_congr x y ((D.k_abs_eq_one_iff (D.flat.vv x)).mp hx)
      ((D.k_abs_eq_one_iff (D.flat.vv y)).mp hy) ((D.k_abs_lt_one_iff (D.flat.vv _)).mp hxy)
  · exact D.π_zero
  · intro γ δ hγ hδ
    exact D.π_mul γ γ.2 δ δ.2 (fun h => hγ (Subtype.ext h)) (fun h => hδ (Subtype.ext h))
  · intro γ
    apply Subtype.ext
    show D.vv (D.π γ) = γ
    by_cases h0 : (γ : M) = 0
    · rw [h0, D.π_zero, D.vv_zero]
    · exact D.vv_π γ γ.2 h0
  · exact D.exp_of_not_mem
  · exact D.log_of_not_mem
  · exact D.exp_mem
  · exact D.log_mem
  · intro γ δ h
    exact Subtype.ext ((acπ γ).symm.trans (h.trans (acπ δ)))
  · exact fun x hx => ⟨⟨x, hx⟩, D.toSignedValuedData.ac_π_of_mem hx⟩
  · intro γ
    show D.ac (D.π (D.exp γ)) = D.exp (D.ac (D.π γ))
    rw [acπ γ, D.toSignedValuedData.ac_π_of_mem (D.exp_mem _ γ.2)]
  · intro γ
    show D.ac (D.π (D.log γ)) = D.log (D.ac (D.π γ))
    rw [acπ γ, D.toSignedValuedData.ac_π_of_mem (D.log_mem _ γ.2)]

/-- `K` with its `L_exp`-structure, as a set and as the `Γ`-sort of `M^♭`. -/
noncomputable def kEquiv : @Language.Equiv (Lexp L) (D.K : Set M) D.kSubstructure
    (expStructureOn (D.K : Set M) D.K_closed D.exp D.log D.exp_mem D.log_mem)
    (lexpStr D.flat.expG D.flat.logG) :=
  letI := expStructureOn (D.K : Set M) D.K_closed D.exp D.log D.exp_mem D.log_mem
  letI := lexpStr (L := L) D.flat.expG D.flat.logG
  { toFun := fun x => ⟨x.1, x.2⟩
    invFun := fun x => ⟨x.1, x.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_fun' := by
      intro n f x
      rcases f with f | f
      · rfl
      · cases f <;> rfl
    map_rel' := by
      intro n r x
      rcases r with r | r
      · exact Iff.rfl
      · exact r.elim }

/-- `M^♭` satisfies the axioms of `TCVF^♭`. -/
theorem flatProps : FlatProps hT Texp D.flat where
  models_T := D.models_T
  models_Texp := by
    letI := expStructureOn (D.K : Set M) D.K_closed D.exp D.log D.exp_mem D.log_mem
    letI := lexpStr (L := L) D.flat.expG D.flat.logG
    have : (D.K : Set M) ⊨ Texp := D.K_models
    exact (D.kEquiv.toElementaryEmbedding.theory_model_iff Texp).mp this
  relTexp := by
    intro φ hφ
    letI := expStructureOn D.flat.K D.K_closed D.flat.expV D.flat.logV D.exp_mem D.log_mem
    have : D.flat.K ⊨ Texp := D.K_models
    exact (models_sentK D.flat D.K_closed D.exp_mem D.log_mem φ).mpr
      (Theory.realize_sentence_of_mem Texp hφ)
  closed := D.K_closed
  single := D.flat_singleProp
  tconvex := by
    intro φ htot hcont x y hx hxy
    have h := (isTConvex_iff _ D.ordConnected_valuationSubring).mp D.tconvex φ htot hcont x y
      ((D.k_abs_le_one_iff (D.flat.vv x)).mp hx) hxy
    exact (D.k_abs_le_one_iff (D.flat.vv y)).mpr h
  power := by
    intro e γ γ' z hγ h1 h2
    have h1' : (hT.graph e).Realize ![(γ : M), (γ' : M)] := by
      have := (D.kSubstructure_isElementary (hT.graph e) ![γ, γ']).mpr h1
      rwa [show ((↑) : D.kSubstructure → M) ∘ ![γ, γ'] = ![(γ : M), (γ' : M)] by
        funext i; fin_cases i <;> rfl] at this
    exact D.power_scheme e γ γ' z γ.2 ((D.k_lt_iff 0 γ).mp hγ) h1' h2
  acπFun := by
    intro n f γ
    show D.ac (D.π (funMap f γ : D.kSubstructure)) = funMap f (fun i => D.ac (D.π (γ i)))
    rw [D.toSignedValuedData.ac_π_of_mem (funMap f γ).2]
    simp only [fun i => D.toSignedValuedData.ac_π_of_mem (γ i).2]
    rfl
  acπRel := by
    intro n R γ
    show RelMap R (fun i => (γ i : M)) ↔ RelMap R (fun i => D.ac (D.π (γ i)))
    simp only [fun i => D.toSignedValuedData.ac_π_of_mem (γ i).2]

/-- `M^♭` is a model of `TCVF^♭`. -/
theorem flat_modelsTheory : D.flat.ModelsTheory (TCVFflat hT Texp) :=
  (modelsTheory_TCVFflat_iff D.flat D.interprets_terms D.interprets_terms_K).mpr D.flatProps

end TKVFModel

end OfTKVF

/-! ### Every model of `TCVF^♭` is some `M^♭` -/

section OfFlat

variable {V G : Type u} [Field V] [LinearOrder V] [IsStrictOrderedRing V] [TopologicalSpace V]
  [OrderTopology V] [L.Structure V] [Field G] [LinearOrder G] [IsStrictOrderedRing G]
  [L.Structure G] {S : FlatData V G}

namespace FlatProps

variable (hFV : InterpretsOrderedFieldTerms (A := V) hT.terms)
  (hFG : InterpretsOrderedFieldTerms (A := G) hT.terms) (hS : FlatProps hT Texp S)

include hS

theorem term_mem_K {α : Type*} (t : L.Term α) (w : α → V) (hw : ∀ a, w a ∈ S.K) :
    t.realize w ∈ S.K := by
  induction t with
  | var a => exact hw a
  | func f ts ih => exact hS.closed f _ ih

include hFV in
/-- `K` as a subfield. -/
@[expose] def kSub : Subfield V :=
  have hsub : ∀ x y : V, x ∈ S.K → y ∈ S.K → x - y ∈ S.K := by
    intro x y hx hy
    have := hS.term_mem_K hT.terms.sub ![x, y] (fun i => by fin_cases i <;> assumption)
    rwa [hFV.sub] at this
  have hzero : (0 : V) ∈ S.K := by
    have := hS.term_mem_K hT.terms.zero (Empty.elim : Empty → V) (fun e => e.elim)
    rwa [hFV.zero] at this
  have hone : (1 : V) ∈ S.K := by
    have := hS.term_mem_K hT.terms.one (Empty.elim : Empty → V) (fun e => e.elim)
    rwa [hFV.one] at this
  { carrier := S.K
    zero_mem' := hzero
    one_mem' := hone
    add_mem' := by
      intro x y hx hy
      have := hsub x (0 - y) hx (hsub 0 y hzero hy)
      rwa [zero_sub, sub_neg_eq_add] at this
    neg_mem' := by
      intro x hx
      have := hsub 0 x hzero hx
      rwa [zero_sub] at this
    mul_mem' := by
      intro x y hx hy
      have := hS.term_mem_K hT.terms.mul ![x, y] (fun i => by fin_cases i <;> assumption)
      rwa [hFV.mul] at this
    inv_mem' := by
      intro x hx
      have := hS.term_mem_K hT.terms.inv ![x] (fun i => by fin_cases i; assumption)
      rwa [hFV.inv] at this }

theorem zero_mem_K (hFV : InterpretsOrderedFieldTerms (A := V) hT.terms) : (0 : V) ∈ S.K :=
  (hS.kSub hFV).zero_mem

/-- `acπ = ac ∘ π`. -/
@[expose] def acπ (S : FlatData V G) (γ : G) : V := S.ac (S.π γ)

theorem π_ne_zero {γ : G} (hγ : γ ≠ 0) : S.π γ ≠ 0 := by
  intro h
  have := hS.single .vvπ γ
  rw [h, hS.single .vvZero] at this
  exact hγ this.symm

theorem acπ_zero : acπ S 0 = 0 := by
  rw [acπ, hS.single .πZero, hS.single .acZero]

theorem acπ_mem (hFV : InterpretsOrderedFieldTerms (A := V) hT.terms) (γ : G) : acπ S γ ∈ S.K := by
  by_cases hγ : γ = 0
  · rw [hγ, hS.acπ_zero]; exact hS.zero_mem_K hFV
  · exact (hS.single .acMem _ (hS.π_ne_zero hγ)).1

/-- `acπ` as an `L_T`-embedding. -/
@[expose] def acπEmb : G ↪[L] V where
  toFun := acπ S
  inj' := fun γ δ h => hS.single .acπInj γ δ h
  map_fun' := fun f x => hS.acπFun f x
  map_rel' := fun R x => (hS.acπRel R x).symm

theorem acπ_term {α : Type*} (t : L.Term α) (w : α → G) :
    acπ S (t.realize w) = t.realize (acπ S ∘ w) :=
  (HomClass.realize_term hS.acπEmb).symm

include hFV hFG

theorem acπ_mul (γ δ : G) : acπ S (γ * δ) = acπ S γ * acπ S δ := by
  have h := hS.acπ_term hT.terms.mul ![γ, δ]
  rw [hFG.mul, hFV.mul] at h
  exact h

theorem acπ_sub (γ δ : G) : acπ S (γ - δ) = acπ S γ - acπ S δ := by
  have h := hS.acπ_term hT.terms.sub ![γ, δ]
  rw [hFG.sub, hFV.sub] at h
  exact h

theorem acπ_one : acπ S 1 = 1 := by
  have h := hS.acπ_term hT.terms.one (Empty.elim : Empty → G)
  rw [hFG.one, show (acπ S ∘ (Empty.elim : Empty → G)) = Empty.elim from
    funext fun e => e.elim, hFV.one] at h
  exact h

theorem acπ_le_iff (γ δ : G) : acπ S γ ≤ acπ S δ ↔ γ ≤ δ := by
  have h := hS.acπRel hT.terms.le ![γ, δ]
  rw [hFG.le, hFV.le] at h
  exact h.symm

theorem acπ_lt_iff (γ δ : G) : acπ S γ < acπ S δ ↔ γ < δ := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hS.acπ_le_iff hFV hFG, hS.acπ_le_iff hFV hFG]

theorem acπ_neg (γ : G) : acπ S (-γ) = -acπ S γ := by
  rw [← zero_sub, hS.acπ_sub hFV hFG, hS.acπ_zero, zero_sub]

theorem acπ_abs (γ : G) : acπ S |γ| = |acπ S γ| := by
  rcases le_or_gt 0 γ with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by rw [← hS.acπ_zero]; exact (hS.acπ_le_iff hFV hFG _ _).mpr h)]
  · rw [abs_of_neg h, abs_of_neg (by rw [← hS.acπ_zero]; exact (hS.acπ_lt_iff hFV hFG _ _).mpr h),
      hS.acπ_neg hFV hFG]

theorem abs_acπ_le_one_iff (γ : G) : |acπ S γ| ≤ 1 ↔ |γ| ≤ 1 := by
  rw [← hS.acπ_abs hFV hFG, ← hS.acπ_one hFV hFG, hS.acπ_le_iff hFV hFG]

theorem abs_acπ_lt_one_iff (γ : G) : |acπ S γ| < 1 ↔ |γ| < 1 := by
  rw [← hS.acπ_abs hFV hFG, ← hS.acπ_one hFV hFG, hS.acπ_lt_iff hFV hFG]

theorem abs_acπ_eq_one_iff (γ : G) : |acπ S γ| = 1 ↔ |γ| = 1 := by
  rw [← hS.acπ_abs hFV hFG, ← hS.acπ_one hFV hFG]
  exact (hS.acπEmb).injective.eq_iff

omit hFV hFG

open scoped Classical in
/-- The element of `Γ` over a point of `K`. -/
@[expose] noncomputable def acπInv (x : V) : G :=
  if hx : x ∈ S.K then Classical.choose (hS.single .acπSurj x hx) else 0

theorem acπ_acπInv {x : V} (hx : x ∈ S.K) : acπ S (hS.acπInv x) = x := by
  classical
  rw [acπInv, dif_pos hx]
  exact Classical.choose_spec (hS.single .acπSurj x hx)

theorem acπInv_acπ (hFV : InterpretsOrderedFieldTerms (A := V) hT.terms) (γ : G) :
    hS.acπInv (acπ S γ) = γ :=
  hS.acπEmb.injective (hS.acπ_acπInv (hS.acπ_mem hFV γ))

include hFV hFG

open scoped Classical in
/-- The signed valued field of a model of `TCVF^♭`: `vv = acπ ∘ vv`, `π = π ∘ acπ⁻¹`. -/
@[expose] noncomputable def toSVD : SignedValuedData V where
  K := hS.kSub hFV
  vv x := acπ S (S.vv x)
  ac := S.ac
  π x := if x ∈ S.K then S.π (hS.acπInv x) else 0
  vv_zero := by show acπ S (S.vv 0) = 0; rw [hS.single .vvZero, hS.acπ_zero]
  vv_mem := fun x _ => hS.acπ_mem hFV _
  vv_ne_zero := by
    intro x hx h
    exact hS.single .vvNe x hx (hS.acπEmb.injective (h.trans hS.acπ_zero.symm))
  vv_mul := by
    intro x y
    show acπ S (S.vv (x * y)) = acπ S (S.vv x) * acπ S (S.vv y)
    rw [hS.single .vvMul, hS.acπ_mul hFV hFG]
  vv_mono := by
    intro x y hxy
    exact (hS.acπ_le_iff hFV hFG _ _).mpr (hS.single .vvMono x y hxy)
  abs_vv_le_one_of_mem := by
    intro x hx
    exact (hS.abs_acπ_le_one_iff hFV hFG _).mpr (hS.single .vvK x hx)
  ac_zero := hS.single .acZero
  ac_mem := fun x hx => (hS.single .acMem x hx).1
  ac_ne_zero := fun x hx => (hS.single .acMem x hx).2
  ac_mul := hS.single .acMul
  ac_res := by
    intro a ha
    exact (hS.abs_acπ_lt_one_iff hFV hFG _).mpr
      (hS.single .acRes a ((hS.abs_acπ_eq_one_iff hFV hFG _).mp ha))
  ac_of_mem := hS.single .acOfMem
  ac_congr := by
    intro a b ha hb hab
    exact hS.single .acCongr a b ((hS.abs_acπ_eq_one_iff hFV hFG _).mp ha)
      ((hS.abs_acπ_eq_one_iff hFV hFG _).mp hb) ((hS.abs_acπ_lt_one_iff hFV hFG _).mp hab)
  π_of_not_mem := fun x hx => if_neg hx
  π_zero := by
    show (if (0 : V) ∈ S.K then S.π (hS.acπInv 0) else 0) = 0
    have h0 : hS.acπInv (0 : V) = 0 := by
      have := hS.acπInv_acπ hFV 0
      rwa [hS.acπ_zero] at this
    rw [if_pos (hS.zero_mem_K hFV), h0, hS.single .πZero]
  π_mul := by
    intro x hx y hy hx0 hy0
    show (if x * y ∈ S.K then _ else 0) = (if x ∈ S.K then _ else 0) * (if y ∈ S.K then _ else 0)
    rw [if_pos (show x * y ∈ S.K from (hS.kSub hFV).mul_mem hx hy), if_pos (show x ∈ S.K from hx),
      if_pos (show y ∈ S.K from hy)]
    have e : hS.acπInv (x * y) = hS.acπInv x * hS.acπInv y := by
      apply hS.acπEmb.injective
      show acπ S _ = acπ S _
      rw [hS.acπ_mul hFV hFG, hS.acπ_acπInv hx, hS.acπ_acπInv hy,
        hS.acπ_acπInv ((hS.kSub hFV).mul_mem hx hy)]
    have nx : hS.acπInv x ≠ 0 := fun h => hx0 (by rw [← hS.acπ_acπInv hx, h, hS.acπ_zero])
    have ny : hS.acπInv y ≠ 0 := fun h => hy0 (by rw [← hS.acπ_acπInv hy, h, hS.acπ_zero])
    rw [e, hS.single .πMul _ _ nx ny]
  vv_π := by
    intro x hx _
    show acπ S (S.vv (if x ∈ S.K then _ else 0)) = x
    rw [if_pos (show x ∈ S.K from hx), hS.single .vvπ, hS.acπ_acπInv hx]
  ac_π := by
    intro x hx _
    show S.ac (if x ∈ S.K then _ else 0) = x
    rw [if_pos (show x ∈ S.K from hx)]
    exact hS.acπ_acπInv hx

theorem models_T_G (hexp : Epigenous T Texp hT.terms) : G ⊨ T := by
  letI := lexpStr (L := L) S.expG S.logG
  have h : G ⊨ Texp := hS.models_Texp
  have h' : G ⊨ (LHom.sumInl : L →ᴸ Lexp L).onTheory T := h.mono hexp.extends_T
  exact (LHom.onTheory_model _ _).mp h'

open scoped Classical in
/-- The model of `TKVF` on the sort `VF` of a model of `TCVF^♭`. -/
@[expose] noncomputable def toTKVF (hexp : Epigenous T Texp hT.terms) : TKVFModel hT hexp V where
  toSignedValuedData := hS.toSVD hFV hFG
  models_T := hS.models_T
  interprets_terms := hFV
  K_closed := hS.closed
  exp := S.expV
  log := S.logV
  exp_of_not_mem := hS.single .expOff
  log_of_not_mem := hS.single .logOff
  exp_mem := hS.single .expMem
  log_mem := hS.single .logMem
  K_models := by
    letI := expStructureOn ((hS.toSVD hFV hFG).K : Set V) hS.closed S.expV S.logV
      (hS.single .expMem) (hS.single .logMem)
    exact ⟨fun φ hφ => (models_sentK S hS.closed (hS.single .expMem) (hS.single .logMem) φ).mp
      (hS.relTexp φ hφ)⟩
  tconvex := by
    refine (isTConvex_iff _ (hS.toSVD hFV hFG).ordConnected_valuationSubring).mpr ?_
    intro φ htot hcont x y hx hxy
    exact (hS.abs_acπ_le_one_iff hFV hFG _).mpr (hS.tconvex φ htot hcont x y
      ((hS.abs_acπ_le_one_iff hFV hFG _).mp hx) hxy)
  power_scheme := by
    intro e c y z hc hc0 hy hz
    have : V ⊨ T := hS.models_T
    have : G ⊨ T := hS.models_T_G hFV hFG hexp
    have : Nonempty V := ⟨0⟩
    have : Nonempty G := ⟨0⟩
    let g : NamedFieldPowers V hT.graph := (hT.powers V hFV).some
    have hyK : y ∈ S.K := by
      rw [← (realize_graph_iff g e c y).mp hy]
      exact pw_mem_of_closed hT g S.K hS.closed e hc
    let γ := hS.acπInv c
    let γ' := hS.acπInv y
    have hγ : 0 < γ := by
      rw [← hS.acπ_lt_iff hFV hFG, hS.acπ_zero, hS.acπ_acπInv hc]
      exact hc0
    have hG : (hT.graph e).Realize ![γ, γ'] := by
      have h := (elementaryEmbeddingOfQE hT.qe hS.acπEmb).map_formula (hT.graph e) ![γ, γ']
      rw [show (⇑(elementaryEmbeddingOfQE hT.qe hS.acπEmb) ∘ ![γ, γ']) = ![c, y] by
        funext i; fin_cases i
        · exact hS.acπ_acπInv hc
        · exact hS.acπ_acπInv hyK] at h
      exact h.mp hy
    have hz' : (hT.graph e).Realize ![S.π γ, z] := by
      have : (hS.toSVD hFV hFG).π c = S.π γ := if_pos hc
      rw [← this]
      exact hz
    show (if y ∈ S.K then S.π (hS.acπInv y) else 0) = z
    rw [if_pos hyK]
    exact hS.power e γ γ' z hγ hG hz'

/-- The isomorphism of a model of `TCVF^♭` with `M^♭`, `M` the model of `TKVF` on its `VF`-sort:
the identity on `VF` and `acπ` on `Γ`. -/
noncomputable def flatIso (hexp : Epigenous T Texp hT.terms) :
    FlatIso L S (hS.toTKVF hFV hFG hexp).flat where
  eV := Equiv.refl V
  eG :=
    { toFun := fun γ => ⟨acπ S γ, hS.acπ_mem hFV γ⟩
      invFun := fun x => hS.acπInv x
      left_inv := fun γ => hS.acπInv_acπ hFV γ
      right_inv := fun x => Subtype.ext (hS.acπ_acπInv x.2) }
  funV := fun _ _ => rfl
  funG := fun f x => Subtype.ext (hS.acπFun f x)
  relV := fun _ _ => Iff.rfl
  relG := fun R x => (hS.acπRel R x).symm
  K := fun _ => Iff.rfl
  vv := fun _ => rfl
  ac := fun _ => rfl
  π := by
    intro γ
    classical
    show S.π γ = (if acπ S γ ∈ S.K then S.π (hS.acπInv (acπ S γ)) else 0)
    rw [if_pos (hS.acπ_mem hFV γ), hS.acπInv_acπ hFV]
  expV := fun _ => rfl
  logV := fun _ => rfl
  expG := fun γ => Subtype.ext (hS.single .acπExp γ)
  logG := fun γ => Subtype.ext (hS.single .acπLog γ)

end FlatProps

/-- **The models of `TCVF^♭` are those of `TKVF`**: every model of `TCVF^♭` is isomorphic, by the
identity on `VF` and `acπ` on `Γ`, to `M^♭` for the model `M` of `TKVF` on its `VF`-sort, which has
the same `K`, `exp`, `log` and `ac`. -/
theorem exists_flatIso_of_models (hFV : InterpretsOrderedFieldTerms (A := V) hT.terms)
    (hFG : InterpretsOrderedFieldTerms (A := G) hT.terms)
    (hS : S.ModelsTheory (TCVFflat hT Texp)) :
    ∃ D : TKVFModel hT hexp V, (D.K : Set V) = S.K ∧ D.exp = S.expV ∧ D.log = S.logV ∧
      D.ac = S.ac ∧ ∃ e : FlatIso L S D.flat, ∀ x, e.eV x = x := by
  have hP := (modelsTheory_TCVFflat_iff S hFV hFG).mp hS
  exact ⟨hP.toTKVF hFV hFG hexp, rfl, rfl, rfl, rfl, hP.flatIso hFV hFG hexp, fun _ => rfl⟩

end OfFlat

/-! ### Theorem 2.5, Corollary 2.6 and Proposition 2.9 for all models of `TCVF^♭` -/

section Transfer

variable {V G : Type u} [Field V] [LinearOrder V] [IsStrictOrderedRing V] [L.Structure V]
  [Field G] [LinearOrder G] [IsStrictOrderedRing G] [L.Structure G]

/-- **Theorem 2.5**: `TCVF^♭` eliminates quantifiers: every formula of `L_TΓ^♭` is equivalent, in
all models of `TCVF^♭`, to a quantifier-free one. Assumes the cited hypotheses of Theorem 2.13. -/
theorem theorem_2_5_flat (hexp : Epigenous T Texp hT.terms)
    {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp) {nv ng : ℕ}
    (φ : FForm L nv ng) :
    ∃ ψ : FForm L nv ng, ψ.IsQF ∧ ∀ (V G : Type u) [Field V] [LinearOrder V]
      [IsStrictOrderedRing V] [L.Structure V] [Field G] [LinearOrder G] [IsStrictOrderedRing G]
      [L.Structure G] (S : FlatData V G), InterpretsOrderedFieldTerms (A := V) hT.terms →
      InterpretsOrderedFieldTerms (A := G) hT.terms → S.ModelsTheory (TCVFflat hT Texp) →
      ∀ (xv : Fin nv → V) (xg : Fin ng → G), φ.Sat S xv xg ↔ ψ.Sat S xv xg := by
  obtain ⟨ψ, hψ, hequiv⟩ := theorem_2_5 hT hexp hTc hres hval φ
  refine ⟨ψ, hψ, fun V G _ _ _ _ _ _ _ _ S hFV hFG hS xv xg => ?_⟩
  let _ : TopologicalSpace V := Preorder.topology V
  have : OrderTopology V := ⟨rfl⟩
  obtain ⟨D, -, -, -, -, e, -⟩ := exists_flatIso_of_models (hexp := hexp) hFV hFG hS
  letI := D.toLTKStructure
  rw [← e.sat_iff φ, ← e.sat_iff ψ, D.sat_flat_iff, D.sat_flat_iff]
  exact hequiv V D.models_TKVF _ _ (fun j => (e.eG (xg j)).2)

/-- **Corollary 2.6**, completeness: any two models of `TCVF^♭` satisfy the same sentences of
`L_TΓ^♭`. Assumes the cited hypotheses of Theorem 2.13. -/
theorem corollary_2_6_complete_flat (hexp : Epigenous T Texp hT.terms)
    {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    {V' G' : Type u} [Field V'] [LinearOrder V'] [IsStrictOrderedRing V'] [L.Structure V']
    [Field G'] [LinearOrder G'] [IsStrictOrderedRing G'] [L.Structure G']
    (S : FlatData V G) (S' : FlatData V' G')
    (hFV : InterpretsOrderedFieldTerms (A := V) hT.terms)
    (hFG : InterpretsOrderedFieldTerms (A := G) hT.terms)
    (hFV' : InterpretsOrderedFieldTerms (A := V') hT.terms)
    (hFG' : InterpretsOrderedFieldTerms (A := G') hT.terms)
    (hS : S.ModelsTheory (TCVFflat hT Texp)) (hS' : S'.ModelsTheory (TCVFflat hT Texp))
    (φ : FForm L 0 0) : S.Models φ ↔ S'.Models φ := by
  let _ : TopologicalSpace V := Preorder.topology V
  have : OrderTopology V := ⟨rfl⟩
  let _ : TopologicalSpace V' := Preorder.topology V'
  have : OrderTopology V' := ⟨rfl⟩
  obtain ⟨D, -, -, -, -, e, -⟩ := exists_flatIso_of_models (hexp := hexp) hFV hFG hS
  obtain ⟨D', -, -, -, -, e', -⟩ := exists_flatIso_of_models (hexp := hexp) hFV' hFG' hS'
  have h1 : S.Models φ ↔ φ.Sat D.flat Fin.elim0 Fin.elim0 := by
    rw [FlatData.Models, ← e.sat_iff φ]
    exact iff_of_eq (congrArg₂ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  have h2 : S'.Models φ ↔ φ.Sat D'.flat Fin.elim0 Fin.elim0 := by
    rw [FlatData.Models, ← e'.sat_iff φ]
    exact iff_of_eq (congrArg₂ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  rw [h1, h2, D.sat_flat_iff, D'.sat_flat_iff,
    Subsingleton.elim (fun j => ((Fin.elim0 j : D.kSubstructure) : V)) Fin.elim0,
    Subsingleton.elim (fun j => ((Fin.elim0 j : D'.kSubstructure) : V')) Fin.elim0]
  letI := D.toLTKStructure
  letI := D'.toLTKStructure
  exact corollary_2_6_complete hT hexp hTc hres hval D.models_TKVF D'.models_TKVF φ

/-- **Proposition 2.9** in every model of `TCVF^♭`: a subset of `K^m` defined by a formula
`φ(X, a, c)` of `L_TΓ^♭`, with parameters `a` from `VF` and `c` from `Γ`, is `L_exp(K)`-definable
in `K`. Here `K` carries the `L_exp`-structure of the model of `TKVF` on the sort `VF`, which has
the `K`, `exp` and `log` of `S` and the `L_T`-structure of `VF`. Assumes the cited inputs of
Proposition 2.9. -/
theorem prop_2_9_flat (hexp : Epigenous T Texp hT.terms)
    (hMS : MarkerSteinhornTame.{u, u, u} T hT.terms) (hA : TheoremA hT hexp)
    (h58 : Prop58b hT hexp) (h328 : Lemma328 hT hexp) (hcell : CellCover T hT.terms)
    {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    [TopologicalSpace V] [OrderTopology V] (S : FlatData V G)
    (hFV : InterpretsOrderedFieldTerms (A := V) hT.terms)
    (hFG : InterpretsOrderedFieldTerms (A := G) hT.terms)
    (hS : S.ModelsTheory (TCVFflat hT Texp)) :
    ∃ D : TKVFModel hT hexp V, (D.K : Set V) = S.K ∧ D.exp = S.expV ∧ D.log = S.logV ∧
      ∀ {m pv pg : ℕ} (φ : FForm L (m + pv) pg) (a : Fin pv → V) (c : Fin pg → G),
        D.EDef {X : Fin m → D.kSubstructure | φ.Sat S (Fin.append (fun i => (X i : V)) a) c} := by
  obtain ⟨D, hK, hex, hlo, -, e, he⟩ := exists_flatIso_of_models (hexp := hexp) hFV hFG hS
  refine ⟨D, hK, hex, hlo, fun {m pv pg} φ a c => ?_⟩
  have hset : {X : Fin m → D.kSubstructure | φ.Sat S (Fin.append (fun i => (X i : V)) a) c} =
      {X : Fin m → D.kSubstructure | letI := D.toLTKStructure
        φ.Realize (Fin.append (fun i => (X i : V)) a) (fun j => (e.eG (c j) : V))} := by
    ext X
    simp only [Set.mem_ofPred_eq]
    rw [← e.sat_iff φ, D.sat_flat_iff]
    have : (e.eV ∘ Fin.append (fun i => (X i : V)) a) = Fin.append (fun i => (X i : V)) a :=
      funext fun z => he _
    rw [this]
    rfl
  rw [hset]
  exact D.prop_2_9 hMS hA h58 h328 hcell hTc hres hval φ a _ (fun j => (e.eG (c j)).2)

end Transfer

end PseudoExp.Section2
