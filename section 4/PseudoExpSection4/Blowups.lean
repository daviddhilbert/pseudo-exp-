module

public import PseudoExpSection4.KGroth
public import PseudoExpSection4.BlowupAlg

/-!
# `Λ`-categories, blowups and `isp` (Definitions 4.3, 4.7, 4.8, 4.11; Lemmas 4.9, 4.10;
Remark 4.12)

* `GObj S n`: an object `∐_{i ≤ n} U_i` of `Λ[≤ n]`, each `U_i` an object of `Def^C_K`
  (`Λ[i]` is a copy of `Def^C_K`). `GObj.Iso`: degreewise isomorphism.
* `Hyp4K.gcls U ∈ 𝒪[X]`: its class (the coefficient of `X^i` is `[U_i]`); `giso_iff`: two objects
  are isomorphic iff they have the same class (so `gsk Λ[≤ n]` is the set of polynomials of degree
  at most `n`, and `gsk Λ[*] = 𝒪[X]`).
* `Hyp4K.Q`: `Q = Q⁺ ∪ Q⁻ ⊆ Λ ⊆ K²`, of class `(2, 2)`; `Hyp4K.Q0`: `Q₀ = Q ∪ {0}`.
* `Hyp4K.IsBlowup U W`: `W` is (isomorphic to) the blowup of `U` at a locus `C` in degree `j ≥ 1`:
  `W_j ≅ (U_j ∖ C) ⊎ (C × Q)`, `W_{j−1} ≅ U_{j−1} ⊎ C`, the other parts unchanged (Definition 4.7,
  with `F` the identity of `C`). `BlowupStar`: finitely many blowups. `Isp`: isomorphic blowups
  (Definition 4.11).
* `Hyp4K.isp_iff`: `(U, V) ∈ isp` iff `U`, `V` have the same class in `𝒪 ⌞ 𝒪` (Remark 4.12).
* `Hyp4K.sig`, `Hyp4K.sig_eq_iff`: the signature `(dim_K U_i, χ(U_i))_i` (Definition 4.8), which
  determines `U` up to isomorphism.
* `Hyp4K.lemma_4_9`, `Hyp4K.lemma_4_9_sig`, `Hyp4K.lemma_4_10`.
-/

@[expose] public section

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

/-! ### Images and realization of loci -/

theorem KObj.iso_of_image (X Y : D.KObj S) (f : (Fin X.m → M) → (Fin Y.m → M))
    (hf : D.TKFunV S f) (hinj : Set.InjOn f X.carrier) (hY : Y.carrier = f '' X.carrier) :
    X.Iso Y :=
  ⟨f, hf, hY ▸ hinj.bijOn_image⟩

/-- **Realization of loci.** If `c + c' = [U]`, then `U` has an `S`-definable subset `C` of class
`c` whose complement has class `c'`. -/
theorem Hyp4K.exists_sub (H : D.Hyp4K S) (U : D.KObj S) (c c' : DimEuler)
    (h : c + c' = H.kcls U) :
    ∃ (C : Set (Fin U.m → M)) (hC : D.TKDef S C) (hCU : C ⊆ U.carrier),
      H.kcls (U.sub C hC hCU) = c ∧
        H.kcls (U.sub (U.carrier \ C) (U.tkDef.diff hC) Set.diff_subset) = c' := by
  obtain ⟨X, hX⟩ := H.kcls_surjective c
  obtain ⟨Y, hY⟩ := H.kcls_surjective c'
  have hW : H.kcls (H.sum X Y) = H.kcls U := by rw [H.kcls_sum, hX, hY, h]
  obtain ⟨f, hf, hbij⟩ := (H.iso_iff (H.sum X Y) U).mpr hW
  set C := f '' sumL X Y
  have hC : D.TKDef S C := by
    let _ := D.toLTKStructure
    exact FirstOrder.Language.Calc.DefFun.image hf (H.tkDef_sumL X Y)
  have hCU : C ⊆ U.carrier := Set.image_subset_iff.mpr fun w hw => hbij.mapsTo (Or.inl hw)
  have hcompl : U.carrier \ C = f '' sumR X Y := by
    ext y
    constructor
    · rintro ⟨hy, hyC⟩
      obtain ⟨w, hw, rfl⟩ := hbij.surjOn hy
      rcases hw with hw | hw
      · exact absurd ⟨w, hw, rfl⟩ hyC
      · exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨hbij.mapsTo (Or.inr hw), ?_⟩
      rintro ⟨w', hw', e⟩
      have := hbij.injOn (Or.inl hw') (Or.inr hw) e
      subst this
      exact Set.disjoint_left.mp (Hyp4K.disjoint_sumL_sumR X Y) hw' hw
  refine ⟨C, hC, hCU, ?_, ?_⟩
  · have hiso : (H.sumLObj X Y).Iso (U.sub C hC hCU) :=
      KObj.iso_of_image _ _ f hf (hbij.injOn.mono Set.subset_union_left) rfl
    rw [← H.kcls_eq_of_iso hiso, ← H.kcls_eq_of_iso (H.iso_sumLObj X Y), hX]
  · have hiso : (H.sumRObj X Y).Iso (U.sub (U.carrier \ C) (U.tkDef.diff hC) Set.diff_subset) :=
      KObj.iso_of_image _ _ f hf (hbij.injOn.mono Set.subset_union_right) hcompl
    rw [← H.kcls_eq_of_iso hiso, ← H.kcls_eq_of_iso (H.iso_sumRObj X Y), hY]

/-- The class of a subset and of its complement add up to the class of the object. -/
theorem Hyp4K.kcls_sub_add (H : D.Hyp4K S) (U : D.KObj S) (C : Set (Fin U.m → M))
    (hC : D.TKDef S C) (hCU : C ⊆ U.carrier) :
    H.kcls (U.sub C hC hCU) + H.kcls (U.sub (U.carrier \ C) (U.tkDef.diff hC) Set.diff_subset) =
      H.kcls U := by
  have := H.cls_union hC (U.tkDef.diff hC) Set.disjoint_sdiff_right
  rw [Set.union_diff_cancel hCU] at this
  exact this.symm

/-! ### The set `Q` -/

theorem tkDef_coord_K {P : Set M} {m : ℕ} (i : Fin m) :
    D.TKDef P {z : Fin m → M | z i ∈ D.K} :=
  (tkDef_eq (tkFun1_var i).ac (tkFun1_var i)).congr
    (by ext z; simp [D.toSignedValuedData.mem_K_iff_ac_eq])

/-- `Q⁺ = K⁺ × (0, 1)`. -/
def Hyp4K.Qplus (H : D.Hyp4K S) : D.KObj S where
  m := 2
  carrier := {z | z 0 ∈ D.K ∧ z 1 ∈ D.K ∧ 0 < z 0 ∧ 0 < z 1 ∧ z 1 < 1}
  tkDef := by
    have h0 := tkFun1_const (D := D) (α := Fin 2) H.zero_mem
    have h1 := tkFun1_const (D := D) (α := Fin 2) H.one_mem
    exact (tkDef_coord_K 0).inter ((tkDef_coord_K 1).inter ((tkDef_lt h0 (tkFun1_var 0)).inter
      ((tkDef_lt h0 (tkFun1_var 1)).inter (tkDef_lt (tkFun1_var 1) h1))))
  subK := fun z hz i => by
    fin_cases i
    · exact hz.1
    · exact hz.2.1

/-- `Q⁻ = K⁻ × (−1, 0)`. -/
def Hyp4K.Qminus (H : D.Hyp4K S) : D.KObj S where
  m := 2
  carrier := {z | z 0 ∈ D.K ∧ z 1 ∈ D.K ∧ z 0 < 0 ∧ -1 < z 1 ∧ z 1 < 0}
  tkDef := by
    have h0 := tkFun1_const (D := D) (α := Fin 2) H.zero_mem
    have h1 := tkFun1_const (D := D) (α := Fin 2) H.one_mem
    exact (tkDef_coord_K 0).inter ((tkDef_coord_K 1).inter ((tkDef_lt (tkFun1_var 0) h0).inter
      ((tkDef_lt h1.neg (tkFun1_var 1)).inter (tkDef_lt (tkFun1_var 1) h0))))
  subK := fun z hz i => by
    fin_cases i
    · exact hz.1
    · exact hz.2.1

/-- `Q = Q⁺ ∪ Q⁻ ⊆ Λ ⊆ K²`. -/
def Hyp4K.Q (H : D.Hyp4K S) : D.KObj S where
  m := 2
  carrier := H.Qplus.carrier ∪ H.Qminus.carrier
  tkDef := H.Qplus.tkDef.union H.Qminus.tkDef
  subK := by
    rintro z (hz | hz)
    · exact H.Qplus.subK z hz
    · exact H.Qminus.subK z hz

/-- `Q₀ = Q ∪ {0} ⊆ K²` (the notation before Definition 4.7; it is not used later in the
section). -/
def Hyp4K.Q0 (H : D.Hyp4K S) : D.KObj S where
  m := 2
  carrier := H.Q.carrier ∪ {0}
  tkDef := by
    have h0 := tkFun1_const (D := D) (α := Fin 2) H.zero_mem
    refine H.Q.tkDef.union
      (((tkDef_eq (tkFun1_var 0) h0).inter (tkDef_eq (tkFun1_var 1) h0)).congr ?_)
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨e0, e1⟩
      funext i
      fin_cases i
      · simpa using e0
      · simpa using e1
    · rintro rfl
      exact ⟨rfl, rfl⟩
  subK := by
    rintro z (hz | hz)
    · exact H.Q.subK z hz
    · rw [Set.mem_singleton_iff.mp hz]
      exact fun _ => D.K.zero_mem

/-- Invariance of the class under `S`-definable bijections, for sets with explicit arities. -/
theorem Hyp4K.cls_eq_of_bijOn (H : D.Hyp4K S) {m m' : ℕ} {A : Set (Fin m → M)}
    {B : Set (Fin m' → M)} (hA : D.TKDef S A) (hB : D.TKDef S B)
    (hAK : ∀ x ∈ A, ∀ i, x i ∈ D.K) (hBK : ∀ x ∈ B, ∀ i, x i ∈ D.K)
    (f : (Fin m → M) → (Fin m' → M)) (hf : D.TKFunV S f) (hbij : Set.BijOn f A B) :
    H.vdd.cls (D.toK A) = H.vdd.cls (D.toK B) :=
  H.kcls_eq_of_iso (U := ⟨m, A, hA, hAK⟩) (V := ⟨m', B, hB, hBK⟩) ⟨f, hf, hbij⟩

theorem Hyp4K.kcls_Qplus (H : D.Hyp4K S) : H.kcls H.Qplus = DimEuler.pos 1 1 := by
  show H.vdd.cls (D.toK (m := 2) {z | z 0 ∈ D.K ∧ z 1 ∈ D.K ∧ 0 < z 0 ∧ 0 < z 1 ∧ z 1 < 1}) = _
  refine (H.cls_eq_of_bijOn (m := 2) (m' := 1 + 1)
    (A := {z | z 0 ∈ D.K ∧ z 1 ∈ D.K ∧ 0 < z 0 ∧ 0 < z 1 ∧ z 1 < 1})
    (B := (H.interval.prod H.interval).carrier) H.Qplus.tkDef (H.interval.prod H.interval).tkDef
    H.Qplus.subK (H.interval.prod H.interval).subK
    (fun z : Fin 2 → M => (![z 0 / (1 + z 0), z 1] : Fin 2 → M)) ?_ ?_).trans ?_
  rotate_left 2
  · exact (H.kcls_prod H.interval H.interval).trans (by rw [H.kcls_interval]; rfl)
  · let _ := D.toLTKStructure
    refine FirstOrder.Language.Calc.defFun_of_coords fun i => ?_
    fin_cases i
    · exact (tkFun1_var 0).div ((tkFun1_const H.one_mem).add (tkFun1_var 0))
    · exact tkFun1_var 1
  · refine ⟨fun z hz => ?_, fun z hz z' hz' e => ?_, fun w hw => ?_⟩
    · obtain ⟨h0, h1, hp, hq, hq1⟩ := hz
      have hpos : 0 < 1 + z 0 := by linarith
      exact ⟨⟨D.K.div_mem h0 (D.K.add_mem D.K.one_mem h0), div_pos hp hpos,
        (div_lt_one hpos).mpr (by linarith)⟩, ⟨h1, hq, hq1⟩⟩
    · obtain ⟨h0, h1, hp, hq, hq1⟩ := hz
      obtain ⟨h0', h1', hp', hq', hq1'⟩ := hz'
      have e0 := congrFun e 0
      have e1 := congrFun e 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
      have hpos : 0 < 1 + z 0 := by linarith
      have hpos' : 0 < 1 + z' 0 := by linarith
      have : z 0 = z' 0 := by
        rw [div_eq_div_iff hpos.ne' hpos'.ne'] at e0; linarith
      funext i; fin_cases i
      · exact this
      · exact e1
    · obtain ⟨⟨hw0, hwp, hw1⟩, ⟨hw0', hwq, hwq1⟩⟩ := hw
      have hy0 : w 0 ∈ D.K := hw0
      have hyp : 0 < w 0 := hwp
      have hy1 : w 0 < 1 := hw1
      have hz1 : w 1 ∈ D.K := hw0'
      have hq : 0 < w 1 := hwq
      have hq1 : w 1 < 1 := hwq1
      have hd : 0 < 1 - w 0 := by linarith
      refine ⟨![w 0 / (1 - w 0), w 1], ⟨D.K.div_mem hy0 (D.K.sub_mem D.K.one_mem hy0), hz1,
        div_pos hyp hd, hq, hq1⟩, ?_⟩
      funext i; fin_cases i
      · show w 0 / (1 - w 0) / (1 + w 0 / (1 - w 0)) = w 0
        field_simp; ring
      · rfl

theorem Hyp4K.kcls_Q (H : D.Hyp4K S) : H.kcls H.Q = qcls := by
  have hdisj : Disjoint H.Qplus.carrier H.Qminus.carrier := by
    refine Set.disjoint_left.mpr fun z h1 h2 => ?_
    exact absurd h1.2.2.1 (not_lt.mpr h2.2.2.1.le)
  show H.vdd.cls (D.toK (m := 2) (H.Qplus.carrier ∪ H.Qminus.carrier)) = qcls
  rw [H.cls_union (m := 2) H.Qplus.tkDef H.Qminus.tkDef hdisj]
  -- `Q⁻ ≅ Q⁺` by `z ↦ −z`
  have hiso : H.vdd.cls (D.toK (m := 2) H.Qminus.carrier) =
      H.vdd.cls (D.toK (m := 2) H.Qplus.carrier) := by
    refine H.cls_eq_of_bijOn (m := 2) (m' := 2) H.Qminus.tkDef H.Qplus.tkDef H.Qminus.subK
      H.Qplus.subK (fun z => -z) ?_ ⟨fun z hz => ?_, fun z _ z' _ e => neg_injective e,
        fun w hw => ⟨-w, ?_, neg_neg w⟩⟩
    · let _ := D.toLTKStructure
      exact FirstOrder.Language.Calc.defFun_of_coords fun i => (tkFun1_var i).neg
    · obtain ⟨h0, h1, hp, hq, hq1⟩ := hz
      refine ⟨D.K.neg_mem h0, D.K.neg_mem h1, ?_, ?_, ?_⟩ <;> simp only [Pi.neg_apply] <;>
        linarith
    · obtain ⟨h0, h1, hp, hq, hq1⟩ := hw
      refine ⟨D.K.neg_mem h0, D.K.neg_mem h1, ?_, ?_, ?_⟩ <;> simp only [Pi.neg_apply] <;>
        linarith
  rw [hiso]
  exact (congrArg (fun x => x + x) H.kcls_Qplus).trans rfl

/-! ### Graded objects: `Λ[≤ n]` -/

variable (D S) in
/-- An object `∐_{i ≤ n} U_i` of `Λ[≤ n]` (Definition 4.3). -/
structure GObj (n : ℕ) where
  part : Fin (n + 1) → D.KObj S

/-- Isomorphism in `Λ[≤ n]`: degreewise. -/
@[expose] def GObj.Iso {n : ℕ} (U V : D.GObj S n) : Prop := ∀ i, (U.part i).Iso (V.part i)

/-- The class of the degree-`i` part (`0` above `n`). -/
noncomputable def Hyp4K.cvN (H : D.Hyp4K S) {n : ℕ} (U : D.GObj S n) (i : ℕ) : DimEuler :=
  if h : i < n + 1 then H.kcls (U.part ⟨i, h⟩) else 0

/-- The class of a graded object in `gsk Λ[*] = 𝒪[X]`. -/
noncomputable def Hyp4K.gcls (H : D.Hyp4K S) {n : ℕ} (U : D.GObj S n) : DimEuler[X] :=
  ∑ i ∈ Finset.range (n + 1), C (H.cvN U i) * X ^ i

theorem Hyp4K.coeff_gcls (H : D.Hyp4K S) {n : ℕ} (U : D.GObj S n) (i : ℕ) :
    (H.gcls U).coeff i = H.cvN U i := by
  simp only [Hyp4K.gcls, finset_sum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · simp only [Finset.mem_range] at h
    simp [Hyp4K.cvN, h]

theorem Hyp4K.cvN_of_lt (H : D.Hyp4K S) {n : ℕ} (U : D.GObj S n) (i : Fin (n + 1)) :
    H.cvN U i = H.kcls (U.part i) := by
  simp [Hyp4K.cvN, i.2]

theorem Hyp4K.natDegree_gcls_le (H : D.Hyp4K S) {n : ℕ} (U : D.GObj S n) :
    (H.gcls U).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [H.coeff_gcls]; simp [Hyp4K.cvN]; omega

/-- **`gsk Λ[≤ n]`**: two graded objects are isomorphic iff they have the same class. -/
theorem Hyp4K.giso_iff (H : D.Hyp4K S) {n : ℕ} (U V : D.GObj S n) :
    U.Iso V ↔ H.gcls U = H.gcls V := by
  constructor
  · intro h
    ext i
    rw [H.coeff_gcls, H.coeff_gcls]
    unfold Hyp4K.cvN
    split_ifs with hi
    · exact H.kcls_eq_of_iso (h ⟨i, hi⟩)
    · rfl
  · intro h i
    have := congrArg (fun p => p.coeff i) h
    simp only [H.coeff_gcls, H.cvN_of_lt] at this
    exact (H.iso_iff _ _).mpr this

theorem GObj.Iso.refl {n : ℕ} (U : D.GObj S n) : U.Iso U := fun i => KObj.Iso.refl _

/-! ### Blowups (Definition 4.7) -/

/-- `W` is a blowup of `U` at a locus `C` in degree `j ≥ 1` (up to isomorphism). -/
def Hyp4K.IsBlowup (H : D.Hyp4K S) {n : ℕ} (U W : D.GObj S n) : Prop :=
  ∃ (j : ℕ) (hj : 1 ≤ j) (hjn : j < n + 1) (C : Set (Fin (U.part ⟨j, hjn⟩).m → M))
    (hC : D.TKDef S C) (hCU : C ⊆ (U.part ⟨j, hjn⟩).carrier),
    (W.part ⟨j, hjn⟩).Iso (H.sum ((U.part ⟨j, hjn⟩).sub ((U.part ⟨j, hjn⟩).carrier \ C)
      ((U.part ⟨j, hjn⟩).tkDef.diff hC) Set.diff_subset)
      (((U.part ⟨j, hjn⟩).sub C hC hCU).prod H.Q)) ∧
    (W.part ⟨j - 1, by omega⟩).Iso (H.sum (U.part ⟨j - 1, by omega⟩)
      ((U.part ⟨j, hjn⟩).sub C hC hCU)) ∧
    ∀ i : Fin (n + 1), i.val ≠ j → i.val ≠ j - 1 → (W.part i).Iso (U.part i)

/-- A blowup of some length (Definition 4.7). -/
def Hyp4K.BlowupStar (H : D.Hyp4K S) {n : ℕ} : D.GObj S n → D.GObj S n → Prop :=
  Relation.ReflTransGen H.IsBlowup

/-- **Definition 4.11**: `(U, V) ∈ isp[n]` iff `U`, `V` have isomorphic blowups. -/
def Hyp4K.Isp (H : D.Hyp4K S) {n : ℕ} (U V : D.GObj S n) : Prop :=
  ∃ U' V', H.BlowupStar U U' ∧ H.BlowupStar V V' ∧ U'.Iso V'

/-- A blowup acts on classes as `CBStep`. -/
theorem Hyp4K.cbstep_of_isBlowup (H : D.Hyp4K S) {n : ℕ} {U W : D.GObj S n}
    (h : H.IsBlowup U W) : CBStep (H.gcls U) (H.gcls W) := by
  obtain ⟨j, hj, hjn, C, hC, hCU, h1, h2, h3⟩ := h
  have hsplit := H.kcls_sub_add (U.part ⟨j, hjn⟩) C hC hCU
  refine CBStep_of_coeff hj (H.kcls ((U.part ⟨j, hjn⟩).sub C hC hCU))
    (H.kcls ((U.part ⟨j, hjn⟩).sub _ ((U.part ⟨j, hjn⟩).tkDef.diff hC) Set.diff_subset)) ?_ ?_ ?_ ?_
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

theorem Hyp4K.cbstar_of_blowupStar (H : D.Hyp4K S) {n : ℕ} {U W : D.GObj S n}
    (h : H.BlowupStar U W) : CBStar (H.gcls U) (H.gcls W) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (H.cbstep_of_isBlowup hs)

/-- A step on classes is realized by a blowup of objects (or by nothing, above degree `n`). -/
theorem Hyp4K.exists_blowup_of_cbstep (H : D.Hyp4K S) {n : ℕ} (U : D.GObj S n)
    {p : DimEuler[X]} (h : CBStep (H.gcls U) p) : ∃ W, H.BlowupStar U W ∧ H.gcls W = p := by
  classical
  obtain ⟨j, c, c', hj, hsplit, hcj, hcj1, hci⟩ := coeff_of_CBStep h
  by_cases hjn : j < n + 1
  · rw [H.coeff_gcls, H.cvN_of_lt U ⟨j, hjn⟩] at hsplit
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
    refine ⟨W, Relation.ReflTransGen.single ⟨j, hj, hjn, C, hC, hCU, ?_, ?_, fun i h1 h2 => ?_⟩,
      ?_⟩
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
  · -- above degree `n` the step is trivial
    have hzero : (H.gcls U).coeff j = 0 := by
      rw [H.coeff_gcls]; simp [Hyp4K.cvN, hjn]
    rw [hzero] at hsplit
    obtain ⟨hc0, hc'0⟩ := (DimEuler.add_eq_zero_iff' c c').mp hsplit
    subst hc0; subst hc'0
    refine ⟨U, Relation.ReflTransGen.refl, ?_⟩
    ext i
    by_cases h1 : i = j
    · subst h1; rw [hcj, hzero]; simp
    · by_cases h2 : i = j - 1
      · subst h2; rw [hcj1, add_zero]
      · rw [hci i h1 h2]

theorem Hyp4K.exists_blowupStar (H : D.Hyp4K S) {n : ℕ} (U : D.GObj S n) {p : DimEuler[X]}
    (h : CBStar (H.gcls U) p) : ∃ W, H.BlowupStar U W ∧ H.gcls W = p := by
  induction h with
  | refl => exact ⟨U, Relation.ReflTransGen.refl, rfl⟩
  | tail _ hs ih =>
    obtain ⟨W, hW, hWp⟩ := ih
    rw [← hWp] at hs
    obtain ⟨W', hW', hW'p⟩ := H.exists_blowup_of_cbstep W hs
    exact ⟨W', hW.trans hW', hW'p⟩

/-! ### Remark 4.12: `isp` is the kernel of `gsk Λ[*] → 𝒪 ⌞ 𝒪` -/

/-- **Remark 4.12**: `(U, V) ∈ isp` iff `U`, `V` have the same class in `𝒪 ⌞ 𝒪`: the same top
degree, and the same class (top degree `0`) or the same Euler characteristic (positive top
degree). -/
theorem Hyp4K.isp_iff (H : D.Hyp4K S) {n : ℕ} (U V : D.GObj S n) :
    H.Isp U V ↔ toDE2 (H.gcls U) = toDE2 (H.gcls V) := by
  constructor
  · rintro ⟨U', V', hU, hV, hiso⟩
    rw [← toDE2_CBStar (H.cbstar_of_blowupStar hU), ← toDE2_CBStar (H.cbstar_of_blowupStar hV),
      (H.giso_iff U' V').mp hiso]
  · intro h
    obtain ⟨hd, h0, hpos⟩ := (toDE2_eq_iff _ _).mp h
    rcases Nat.eq_zero_or_pos (H.gcls U).natDegree with hd0 | hd0
    · -- top degree `0`: the classes are equal
      refine ⟨U, V, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl,
        (H.giso_iff U V).mpr ?_⟩
      have hd0' : (H.gcls V).natDegree = 0 := hd ▸ hd0
      calc H.gcls U = C ((H.gcls U).coeff 0) := eq_C_of_natDegree_eq_zero hd0
        _ = C ((H.gcls V).coeff 0) := by rw [h0 hd0]
        _ = H.gcls V := (eq_C_of_natDegree_eq_zero hd0').symm
    · obtain ⟨r, hUr, hVr⟩ := lemma_4_10_alg hd0 rfl hd.symm (by
        have := congrArg DimEuler2.euler h
        rw [toDE2_apply, toDE2_apply, toDE2Fun_of_natDegree_pos hd0,
          toDE2Fun_of_natDegree_pos (hd ▸ hd0)] at this
        exact this)
      obtain ⟨U', hU', hU'r⟩ := H.exists_blowupStar U hUr
      obtain ⟨V', hV', hV'r⟩ := H.exists_blowupStar V hVr
      exact ⟨U', V', hU', hV', (H.giso_iff U' V').mpr (hU'r.trans hV'r.symm)⟩

/-- The Euler characteristic `χ([U]) = Σ (−1)^i χ(U_i)` of a graded object (Definition 4.8). -/
noncomputable def Hyp4K.gchi (H : D.Hyp4K S) {n : ℕ} (U : D.GObj S n) : ℤ := gEuler (H.gcls U)

/-- The signature `sig(U) = (dim_K U_i, χ(U_i))_i` of a graded object (Definition 4.8). -/
noncomputable def Hyp4K.sig (H : D.Hyp4K S) {n : ℕ} (U : D.GObj S n) :
    Fin (n + 1) → WithBot ℕ × ℤ :=
  fun i => (H.dimK (U.part i), H.chi (U.part i))

/-- Definition 4.8: by Theorem 4.2 the signature determines the object up to isomorphism. -/
theorem Hyp4K.sig_eq_iff (H : D.Hyp4K S) {n : ℕ} (U V : D.GObj S n) :
    H.sig U = H.sig V ↔ U.Iso V := by
  constructor
  · intro h i
    have e := congrFun h i
    simp only [Hyp4K.sig, Prod.mk.injEq] at e
    exact (H.iso_iff _ _).mpr (DimEuler.ext_dim_euler e.1 e.2)
  · intro h
    funext i
    have e := H.kcls_eq_of_iso (h i)
    simp only [Hyp4K.sig, Hyp4K.dimK, Hyp4K.chi, e]

/-- `U ∈* Λ[≤ n]`: the degree-`n` part is nonempty. -/
def GObj.TopFull {n : ℕ} (U : D.GObj S n) : Prop := (U.part (Fin.last n)).carrier.Nonempty

theorem Hyp4K.natDegree_of_topFull (H : D.Hyp4K S) {n : ℕ} {U : D.GObj S n}
    (hU : U.TopFull) : (H.gcls U).natDegree = n := by
  apply le_antisymm (H.natDegree_gcls_le U)
  apply le_natDegree_of_ne_zero
  have hc : (H.gcls U).coeff (Fin.last n : ℕ) = H.kcls (U.part (Fin.last n)) := by
    rw [H.coeff_gcls, H.cvN_of_lt]
  change (H.gcls U).coeff (Fin.last n : ℕ) ≠ 0
  rw [hc]
  intro h0
  obtain ⟨x, hx⟩ := hU
  have hiso := (H.iso_iff (U.part (Fin.last n)) (KObj.empty D S 0)).mpr
    (h0.trans (H.kcls_empty 0).symm)
  obtain ⟨f, -, hf⟩ := hiso
  exact hf.mapsTo hx

theorem Hyp4K.not_topFull (H : D.Hyp4K S) {n : ℕ} {U : D.GObj S n} (hU : ¬ U.TopFull) :
    (H.gcls U).natDegree < n ∨ n = 0 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact Or.inr hn
  left
  refine lt_of_le_of_ne (H.natDegree_gcls_le U) fun he => hU ?_
  have hc : (H.gcls U).coeff n ≠ 0 := by
    have h0 : H.gcls U ≠ 0 := fun h => by rw [h, natDegree_zero] at he; omega
    have := mt leadingCoeff_eq_zero.mp h0
    unfold leadingCoeff at this; rwa [he] at this
  have hc' : (H.gcls U).coeff (Fin.last n : ℕ) = H.kcls (U.part (Fin.last n)) := by
    rw [H.coeff_gcls, H.cvN_of_lt]
  change (H.gcls U).coeff (Fin.last n : ℕ) ≠ 0 at hc
  rw [hc'] at hc
  by_contra hne
  unfold GObj.TopFull at hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  apply hc
  have : (U.part (Fin.last n)).Iso (KObj.empty D S 0) :=
    ⟨fun _ => Fin.elim0, by
      let _ := D.toLTKStructure
      exact FirstOrder.Language.Calc.defFun_of_coords fun i => i.elim0,
      by rw [show (U.part (Fin.last n)).carrier = ∅ from hne]; exact Set.bijOn_empty _⟩
  rw [H.kcls_eq_of_iso this, H.kcls_empty]

/-- **Lemma 4.10.** For `U, V ∈* Λ[≤ n]` with `n > 0`, `U`, `V` have isomorphic blowups iff
`χ([U]) = χ([V])`. -/
theorem Hyp4K.lemma_4_10 (H : D.Hyp4K S) {n : ℕ} (hn : 0 < n) {U V : D.GObj S n}
    (hU : U.TopFull) (hV : V.TopFull) : H.Isp U V ↔ H.gchi U = H.gchi V := by
  rw [H.isp_iff, toDE2_eq_iff, H.natDegree_of_topFull hU, H.natDegree_of_topFull hV]
  constructor
  · rintro ⟨-, -, h⟩; exact h hn
  · intro h; exact ⟨rfl, fun h0 => by omega, fun _ => h⟩

/-- The observation after Lemma 4.10: if `U ∈* Λ[≤ n]` and `V ∉* Λ[≤ n]` (`n > 0`), they have no
isomorphic blowups. -/
theorem Hyp4K.not_isp_of_topFull (H : D.Hyp4K S) {n : ℕ} (hn : 0 < n) {U V : D.GObj S n}
    (hU : U.TopFull) (hV : ¬ V.TopFull) : ¬ H.Isp U V := by
  rw [H.isp_iff, toDE2_eq_iff, H.natDegree_of_topFull hU]
  rintro ⟨h, -, -⟩
  rcases H.not_topFull hV with h' | h' <;> omega

/-- **Lemma 4.9** (with `l ≥ 3`, as approved). For `n > 0`, `U ∈* Λ[≤ n]`, integers `m_i` with
`Σ_i (−1)^i m_i = 0`, and `l ≥ max{3, dim_K(U_i) + 2}`, some blowup `U♯` of `U` has
`sig(U♯) = ((l − 2, m_0 + χ(U_0)), (l, m_1 + χ(U_1)), …, (l, m_n + χ(U_n)))`, stated part by
part (with `Hyp4K.sig`: `Hyp4K.lemma_4_9_sig`). -/
theorem Hyp4K.lemma_4_9 (H : D.Hyp4K S) {n : ℕ} (hn : 0 < n) (U : D.GObj S n)
    (hU : U.TopFull) (m : Fin (n + 1) → ℤ) (hm : ∑ i : Fin (n + 1), (-1) ^ (i : ℕ) * m i = 0)
    (l : ℕ) (hl : 3 ≤ l) (hdim : ∀ i, H.dimK (U.part i) + 2 ≤ WithBot.some l) :
    ∃ W, H.BlowupStar U W ∧
      H.dimK (W.part 0) = WithBot.some (l - 2) ∧ H.chi (W.part 0) = m 0 + H.chi (U.part 0) ∧
      ∀ i : Fin (n + 1), i ≠ 0 →
        H.dimK (W.part i) = WithBot.some l ∧ H.chi (W.part i) = m i + H.chi (U.part i) := by
  set mN : ℕ → ℤ := fun i => if h : i < n + 1 then m ⟨i, h⟩ else 0
  have hmN : ∀ i : Fin (n + 1), mN i = m i := fun i => by
    show (if h : (i : ℕ) < n + 1 then m ⟨i, h⟩ else 0) = m i
    rw [dif_pos i.2]
  have hc : ∀ i : Fin (n + 1), (H.gcls U).coeff i = H.kcls (U.part i) := fun i => by
    rw [H.coeff_gcls, H.cvN_of_lt]
  have hdimN : ∀ i : Fin (n + 1), (H.kcls (U.part i)).dim ≤ wb (l - 2) := fun i => by
    have := hdim i
    unfold Hyp4K.dimK at this
    cases h : (H.kcls (U.part i)).dim with
    | bot => exact bot_le
    | coe k =>
      rw [h] at this
      have h2 : WithBot.some (k + 2) ≤ WithBot.some l := by
        rw [WithBot.coe_add]; exact this
      have : k + 2 ≤ l := WithBot.coe_le_coe.mp h2
      exact WithBot.coe_le_coe.mpr (by omega)
  have hdeg := H.natDegree_of_topFull hU
  have hne : (H.gcls U).coeff n ≠ 0 := by
    have h0 : H.gcls U ≠ 0 := fun h => by rw [h, natDegree_zero] at hdeg; omega
    have := mt leadingCoeff_eq_zero.mp h0
    unfold leadingCoeff at this; rwa [hdeg] at this
  have hdn : ((H.gcls U).coeff n).dim ≤ wb l := by
    have := hc (Fin.last n)
    simp only [Fin.val_last] at this
    rw [this]; exact (hdimN _).trans (WithBot.coe_le_coe.mpr (by omega))
  have hlow : ∀ i < n, ((H.gcls U).coeff i).dim ≤ wb (l - 2) := fun i hi => by
    have := hc ⟨i, by omega⟩
    simp only at this
    rw [this]; exact hdimN _
  have hsum : ∑ i ∈ Finset.range (n + 1), (-1) ^ i * mN i = 0 := by
    rw [Finset.sum_range]; simpa only [hmN] using hm
  obtain ⟨p', hp', hp'0, hp'i, hp'hi⟩ := lemma_4_9_alg l hl n hn (H.gcls U) mN hne hdn hlow hsum
  obtain ⟨W, hW, hWp⟩ := H.exists_blowupStar U hp'
  have hcW : ∀ i : Fin (n + 1), H.kcls (W.part i) = p'.coeff i := fun i => by
    rw [← hWp, H.coeff_gcls, H.cvN_of_lt]
  have hc0 := hc 0
  have hmN0 := hmN 0
  have hcW0 := hcW 0
  simp only [Fin.val_zero] at hc0 hmN0 hcW0
  refine ⟨W, hW, ?_, ?_, fun i hi => ?_⟩
  · unfold Hyp4K.dimK; rw [hcW0, hp'0, DimEuler.dim_pos]; congr 1; omega
  · unfold Hyp4K.chi; rw [hcW0, hp'0, DimEuler.euler_pos, hmN0, hc0]
  · have hi1 : 1 ≤ (i : ℕ) := Nat.one_le_iff_ne_zero.mpr (fun h => hi (Fin.ext h))
    have := hp'i i hi1 (by omega)
    refine ⟨?_, ?_⟩
    · unfold Hyp4K.dimK; rw [hcW i, this, DimEuler.dim_pos]; congr 1; omega
    · unfold Hyp4K.chi; rw [hcW i, this, DimEuler.euler_pos, hc i, hmN i]

/-- **Lemma 4.9** in terms of signatures: some blowup `U♯` of `U` has
`sig(U♯) = ((l − 2, m_0 + χ(U_0)), (l, m_1 + χ(U_1)), …, (l, m_n + χ(U_n)))`. -/
theorem Hyp4K.lemma_4_9_sig (H : D.Hyp4K S) {n : ℕ} (hn : 0 < n) (U : D.GObj S n)
    (hU : U.TopFull) (m : Fin (n + 1) → ℤ) (hm : ∑ i : Fin (n + 1), (-1) ^ (i : ℕ) * m i = 0)
    (l : ℕ) (hl : 3 ≤ l) (hdim : ∀ i, H.dimK (U.part i) + 2 ≤ WithBot.some l) :
    ∃ W, H.BlowupStar U W ∧
      H.sig W = fun i => if i = 0 then (WithBot.some (l - 2), m 0 + H.chi (U.part 0))
        else (WithBot.some l, m i + H.chi (U.part i)) := by
  obtain ⟨W, hW, h0, h0', hi⟩ := H.lemma_4_9 hn U hU m hm l hl hdim
  refine ⟨W, hW, funext fun i => ?_⟩
  show (H.dimK (W.part i), H.chi (W.part i)) = _
  split_ifs with hi0
  · subst hi0
    rw [h0, h0']
  · rw [(hi i hi0).1, (hi i hi0).2]

end TKVFModel

end PseudoExp.Section2
