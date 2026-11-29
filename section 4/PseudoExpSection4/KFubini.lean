module

public import PseudoExpSection4.Lemma413
public import PseudoExpSection4.VdDFamily

/-!
# Fubini over definable families in `K`

For finitely many definable families `A_i ⊆ K^(m + q_i)` over the same base `K^m`, the base is cut
into finitely many definable pieces `L_σ` on which every fiber class `cls((A_i)_a)` is constant,
equal to `σ i`; then `cls(A_i) = Σ_σ cls(L_σ) · σ i` (`Hyp4K.exists_levels`, from the cited
`VdDFamily` and `VdDEuler.fiber`).

Consequence for graded families (`Hyp4K.toDE2_fubini`): if two graded families have, over every
point of the base, fibers with the same class in `𝒪 ⌞ 𝒪`, then the total graded objects have the
same class in `𝒪 ⌞ 𝒪`. By Remark 4.12 this is the assembly of fiberwise `isp` used in Lemma 4.21
(decision U6).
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

/-! ### Definable sets in `K` -/

theorem edef_fiberK {m m' : ℕ} {A : Set (Fin (m + m') → D.kSubstructure)} (hA : D.EDef A)
    (a : Fin m → D.kSubstructure) : D.EDef (D.fiberK A a) := by
  let _ := D.kExpLogStructure
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hA
  refine Set.definable_iff_exists_formula_sum.mpr
    ⟨φ.relabel (Sum.elim Sum.inl (Fin.addCases (fun i => Sum.inl ⟨a i, Set.mem_univ _⟩)
      Sum.inr)), ?_⟩
  ext b
  show Fin.append a b ∈ A ↔ (φ.relabel _).Realize _
  rw [Formula.realize_relabel, hφ]
  show φ.Realize _ ↔ φ.Realize _
  apply iff_of_eq
  congr 1
  funext x
  rcases x with p | k
  · rfl
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp
    · simp

theorem edef_projK {m m' : ℕ} {A : Set (Fin (m + m') → D.kSubstructure)} (hA : D.EDef A) :
    D.EDef (D.projK A) := by
  let _ := D.kExpLogStructure
  have : D.projK A = (fun z => z ∘ Fin.castAdd m') '' A := by
    ext a
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨_, hb, funext fun i => Fin.append_left a b i⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z ∘ Fin.natAdd m, ?_⟩
      show Fin.append (fun i => z (Fin.castAdd m' i)) (fun j => z (Fin.natAdd m j)) ∈ A
      rwa [Fin.append_castAdd_natAdd]
  rw [this]
  exact Set.Definable.image_comp hA _

/-- The part of `A` over `L`. -/
def restrictK {m m' : ℕ} (A : Set (Fin (m + m') → D.kSubstructure))
    (B : Set (Fin m → D.kSubstructure)) : Set (Fin (m + m') → D.kSubstructure) :=
  {z | z ∈ A ∧ (fun i => z (Fin.castAdd m' i)) ∈ B}

theorem edef_restrictK {m m' : ℕ} {A : Set (Fin (m + m') → D.kSubstructure)}
    {B : Set (Fin m → D.kSubstructure)} (hA : D.EDef A) (hB : D.EDef B) :
    D.EDef (D.restrictK A B) := by
  let _ := D.kExpLogStructure
  exact Set.Definable.inter hA (Set.Definable.preimage_comp (Fin.castAdd m') hB)

theorem fiberK_restrictK {m m' : ℕ} (A : Set (Fin (m + m') → D.kSubstructure))
    {B : Set (Fin m → D.kSubstructure)} {a : Fin m → D.kSubstructure} (h : a ∈ B) :
    D.fiberK (D.restrictK A B) a = D.fiberK A a := by
  ext b
  have e : (fun i => Fin.append a b (Fin.castAdd m' i)) = a := funext fun i => Fin.append_left a b i
  show (Fin.append a b ∈ A ∧ (fun i => Fin.append a b (Fin.castAdd m' i)) ∈ B) ↔ _
  rw [e]
  exact ⟨fun h' => h'.1, fun h' => ⟨h', h⟩⟩

theorem fiberK_eq_empty_iff {m m' : ℕ} (A : Set (Fin (m + m') → D.kSubstructure))
    (a : Fin m → D.kSubstructure) : D.fiberK A a = ∅ ↔ a ∉ D.projK A := by
  rw [Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h ⟨b, hb⟩ => h b hb, fun h b hb => h ⟨b, hb⟩⟩

/-! ### The invariant of a set and of its fibers -/

theorem Hyp4K.cls_ne_zero (H : D.Hyp4K S) {n : ℕ} {A : Set (Fin n → D.kSubstructure)}
    (hA : D.EDef A) (hne : A.Nonempty) : H.vdd.cls A ≠ 0 := by
  intro h0
  have := H.vdd.dim_eq hA hne
  rw [h0, DimEuler.zero_def, DimEuler.dim_zero'] at this
  exact WithBot.bot_ne_coe this

theorem Hyp4K.cls_eq_zero_iff (H : D.Hyp4K S) {n : ℕ} {A : Set (Fin n → D.kSubstructure)}
    (hA : D.EDef A) : H.vdd.cls A = 0 ↔ A = ∅ :=
  ⟨fun h => by
    by_contra hne
    exact H.cls_ne_zero hA (Set.nonempty_iff_ne_empty.mpr hne) h,
   fun h => h ▸ H.cls_empty _⟩

theorem Hyp4K.dim_cls_le (H : D.Hyp4K S) {n : ℕ} {A : Set (Fin n → D.kSubstructure)}
    (hA : D.EDef A) (hne : A.Nonempty) : (H.vdd.cls A).dim ≤ WithBot.some n := by
  rw [H.vdd.dim_eq hA hne]
  refine WithBot.coe_le_coe.mpr ?_
  unfold projectionDimension
  refine Finset.sup_le fun b hb => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hb
  exact Nat.lt_succ_iff.mp hb.1

theorem Hyp4K.cls_fiberK_eq_zero_iff (H : D.Hyp4K S) {m m' : ℕ}
    {A : Set (Fin (m + m') → D.kSubstructure)} (hA : D.EDef A) (a : Fin m → D.kSubstructure) :
    H.vdd.cls (D.fiberK A a) = 0 ↔ a ∉ D.projK A := by
  rw [H.cls_eq_zero_iff (edef_fiberK hA a), fiberK_eq_empty_iff]

/-- The level set of a fiber class is definable. -/
theorem Hyp4K.edef_level (H : D.Hyp4K S) (hF : VdDFamily H.vdd) {m m' : ℕ}
    {A : Set (Fin (m + m') → D.kSubstructure)} (hA : D.EDef A) (c : DimEuler) :
    D.EDef {a | H.vdd.cls (D.fiberK A a) = c} := by
  let _ := D.kExpLogStructure
  by_cases hc : c = 0
  · subst hc
    have : {a | H.vdd.cls (D.fiberK A a) = 0} = (D.projK A)ᶜ := by
      ext a; exact H.cls_fiberK_eq_zero_iff hA a
    rw [this]
    exact Set.Definable.compl (edef_projK hA)
  · have : {a | H.vdd.cls (D.fiberK A a) = c} =
        {a | a ∈ D.projK A ∧ (H.vdd.cls (D.fiberK A a)).dim = c.dim} ∩
          {a | a ∈ D.projK A ∧ DimEuler.euler (H.vdd.cls (D.fiberK A a)) = DimEuler.euler c} := by
      ext a
      constructor
      · intro h
        have ha : a ∈ D.projK A := by
          by_contra ha
          exact hc (h ▸ (H.cls_fiberK_eq_zero_iff hA a).mpr ha)
        exact ⟨⟨ha, by rw [show H.vdd.cls (D.fiberK A a) = c from h]⟩,
          ⟨ha, by rw [show H.vdd.cls (D.fiberK A a) = c from h]⟩⟩
      · rintro ⟨⟨-, h1⟩, ⟨-, h2⟩⟩
        exact DimEuler.ext_dim_euler h1 h2
    rw [this]
    exact Set.Definable.inter (hF.dim_def hA _) (hF.euler_def hA _)

/-- The fibers of a definable family have finitely many classes. -/
theorem Hyp4K.finite_fiber_classes (H : D.Hyp4K S) (hF : VdDFamily H.vdd) {m m' : ℕ}
    {A : Set (Fin (m + m') → D.kSubstructure)} (hA : D.EDef A) :
    (Set.range fun a => H.vdd.cls (D.fiberK A a)).Finite := by
  let f : DimEuler → WithBot ℕ × ℤ := fun c => (c.dim, DimEuler.euler c)
  have hinj : Set.InjOn f (Set.range fun a => H.vdd.cls (D.fiberK A a)) :=
    fun c _ c' _ h => DimEuler.ext_dim_euler (congrArg Prod.fst h) (congrArg Prod.snd h)
  refine Set.Finite.of_finite_image ?_ hinj
  have hE := hF.euler_finite hA
  refine Set.Finite.subset ((((Finset.range (m' + 1)).image fun k => (WithBot.some k : WithBot ℕ))
    ∪ {⊥} : Finset (WithBot ℕ)).finite_toSet.prod (hE.union (Set.finite_singleton 0))) ?_
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  by_cases ha : a ∈ D.projK A
  · obtain ⟨b, hb⟩ := ha
    have hne : (D.fiberK A a).Nonempty := ⟨b, hb⟩
    have hle := H.dim_cls_le (edef_fiberK hA a) hne
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (H.vdd.cls (D.fiberK A a)).dim = WithBot.some k := by
      rw [H.vdd.dim_eq (edef_fiberK hA a) hne]; exact ⟨_, rfl⟩
    refine ⟨?_, Or.inl ⟨a, ⟨b, hb⟩, rfl⟩⟩
    simp only [f, Finset.coe_union, Finset.coe_image, Finset.coe_range, Finset.coe_singleton,
      Set.mem_union, Set.mem_image, Set.mem_Iio, Set.mem_singleton_iff]
    left
    rw [hk] at hle ⊢
    exact ⟨k, Nat.lt_succ_of_le (WithBot.coe_le_coe.mp hle), rfl⟩
  · have h0 := (H.cls_fiberK_eq_zero_iff hA a).mpr ha
    refine ⟨?_, Or.inr ?_⟩
    · simp [f, h0, DimEuler.zero_def]
    · simp [f, h0, DimEuler.zero_def]

/-- Finite additivity of the invariant. -/
theorem Hyp4K.cls_biUnion (H : D.Hyp4K S) {n : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (P : ι → Set (Fin n → D.kSubstructure)) (hP : ∀ i, D.EDef (P i))
    (hd : (s : Set ι).PairwiseDisjoint P) :
    H.vdd.cls (⋃ i ∈ s, P i) = ∑ i ∈ s, H.vdd.cls (P i) := by
  let _ := D.kExpLogStructure
  induction s using Finset.induction_on with
  | empty => simp [H.cls_empty]
  | insert j s hj ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hj,
      H.vdd.union (hP j) (Set.definable_biUnion_finset (fun i => hP i) s) ?_,
      ih (hd.subset (by simp))]
    rw [Set.disjoint_iUnion₂_right]
    intro i hi
    exact hd (by simp) (by simp [hi]) (fun e => hj (e ▸ hi))

/-- **Level sets.** For finitely many definable families over `K^m`, the base is cut into
finitely many definable pieces on which all fiber classes are constant. -/
theorem Hyp4K.exists_levels (H : D.Hyp4K S) (hF : VdDFamily H.vdd) {m : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {q : ι → ℕ} (A : ∀ i, Set (Fin (m + q i) → D.kSubstructure))
    (hA : ∀ i, D.EDef (A i)) :
    ∃ (Ss : Finset (ι → DimEuler)) (Lσ : (ι → DimEuler) → Set (Fin m → D.kSubstructure)),
      (∀ σ, D.EDef (Lσ σ)) ∧ (∀ σ, ∀ a ∈ Lσ σ, ∀ i, H.vdd.cls (D.fiberK (A i) a) = σ i) ∧
      ∀ i, H.vdd.cls (A i) = ∑ σ ∈ Ss, H.vdd.cls (Lσ σ) * σ i := by
  classical
  let _ := D.kExpLogStructure
  let C : ι → Finset DimEuler := fun i => (H.finite_fiber_classes hF (hA i)).toFinset
  let Lσ : (ι → DimEuler) → Set (Fin m → D.kSubstructure) :=
    fun σ => {a | ∀ i, H.vdd.cls (D.fiberK (A i) a) = σ i}
  have hL : ∀ σ, D.EDef (Lσ σ) := fun σ => by
    have : Lσ σ = ⋂ i, {a | H.vdd.cls (D.fiberK (A i) a) = σ i} := by
      ext a; simp [Lσ]
    rw [this]
    exact Set.definable_iInter_of_finite fun i => H.edef_level hF (hA i) (σ i)
  refine ⟨Fintype.piFinset C, Lσ, hL, fun σ a ha i => ha i, fun i => ?_⟩
  -- the decomposition of `A i`
  have hcover : A i = ⋃ σ ∈ Fintype.piFinset C, D.restrictK (A i) (Lσ σ) := by
    ext z
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hz
      refine ⟨fun j => H.vdd.cls (D.fiberK (A j) (fun k => z (Fin.castAdd (q i) k))), ?_,
        hz, fun j => rfl⟩
      rw [Fintype.mem_piFinset]
      intro j
      simp [C]
    · rintro ⟨σ, -, hz, -⟩; exact hz
  have hdisj : ((Fintype.piFinset C : Finset (ι → DimEuler)) : Set (ι → DimEuler)).PairwiseDisjoint
      fun σ => D.restrictK (A i) (Lσ σ) := by
    intro σ _ σ' _ hne
    refine Set.disjoint_left.mpr fun z hz hz' => hne (funext fun j => ?_)
    exact (hz.2 j).symm.trans (hz'.2 j)
  rw [hcover, H.cls_biUnion _ _ (fun σ => edef_restrictK (hA i) (hL σ)) hdisj]
  refine Finset.sum_congr rfl fun σ _ => ?_
  -- one piece
  by_cases hσ : σ i = 0
  · have : D.restrictK (A i) (Lσ σ) = ∅ := by
      ext z
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hz, hzL⟩
      have h0 := hzL i
      rw [hσ, H.cls_fiberK_eq_zero_iff (hA i)] at h0
      apply h0
      refine ⟨fun k => z (Fin.natAdd m k), ?_⟩
      show Fin.append (fun k => z (Fin.castAdd (q i) k)) (fun k => z (Fin.natAdd m k)) ∈ A i
      rwa [Fin.append_castAdd_natAdd]
    rw [this, H.cls_empty, hσ, mul_zero]
  · have hproj : D.projK (D.restrictK (A i) (Lσ σ)) = Lσ σ := by
      ext a
      constructor
      · rintro ⟨b, -, hb⟩
        have e : (fun k => Fin.append a b (Fin.castAdd (q i) k)) = a :=
          funext fun k => Fin.append_left a b k
        rw [e] at hb; exact hb
      · intro ha
        have hne : H.vdd.cls (D.fiberK (A i) a) ≠ 0 := by rw [ha i]; exact hσ
        rw [Ne, H.cls_fiberK_eq_zero_iff (hA i), not_not] at hne
        obtain ⟨b, hb⟩ := hne
        refine ⟨b, hb, ?_⟩
        have e : (fun k => Fin.append a b (Fin.castAdd (q i) k)) = a :=
          funext fun k => Fin.append_left a b k
        rw [e]; exact ha
    have h := H.vdd.fiber (σ i) (edef_restrictK (hA i) (hL σ)) (fun a ha => by
      rw [hproj] at ha
      rw [fiberK_restrictK _ ha]
      exact ha i)
    rw [h, hproj]

/-! ### Graded families -/

/-- The graded class `Σ_k [Z_k] X^k` of a family of sets in `K`. -/
noncomputable def Hyp4K.gclsK (H : D.Hyp4K S) {N n : ℕ}
    (Z : Fin (N + 1) → Set (Fin n → D.kSubstructure)) : DimEuler[X] :=
  ∑ k : Fin (N + 1), C (H.vdd.cls (Z k)) * X ^ (k : ℕ)

/-- **Fubini for `τ`.** If two graded families over `K^m` have, over every point, fibers with
the same class in `𝒪 ⌞ 𝒪`, then so do the families themselves. -/
theorem Hyp4K.toDE2_fubini (H : D.Hyp4K S) (hF : VdDFamily H.vdd) {m N q q' : ℕ}
    (Z : Fin (N + 1) → Set (Fin (m + q) → D.kSubstructure))
    (Z' : Fin (N + 1) → Set (Fin (m + q') → D.kSubstructure))
    (hZ : ∀ k, D.EDef (Z k)) (hZ' : ∀ k, D.EDef (Z' k))
    (h : ∀ a, toDE2 (H.gclsK fun k => D.fiberK (Z k) a) =
      toDE2 (H.gclsK fun k => D.fiberK (Z' k) a)) :
    toDE2 (H.gclsK Z) = toDE2 (H.gclsK Z') := by
  classical
  let A : ∀ i : Fin (N + 1) ⊕ Fin (N + 1),
      Set (Fin (m + Sum.elim (fun _ => q) (fun _ => q') i) → D.kSubstructure) := fun i =>
    match i with
    | .inl k => Z k
    | .inr k => Z' k
  have hA : ∀ i, D.EDef (A i) := fun i => by
    rcases i with k | k
    · exact hZ k
    · exact hZ' k
  obtain ⟨Ss, Lσ, hL, hfib, hsum⟩ := H.exists_levels hF A hA
  have e1 : H.gclsK Z = ∑ σ ∈ Ss, C (H.vdd.cls (Lσ σ)) *
      ∑ k : Fin (N + 1), C (σ (.inl k)) * X ^ (k : ℕ) := by
    simp only [Hyp4K.gclsK, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show H.vdd.cls (Z k) = ∑ σ ∈ Ss, H.vdd.cls (Lσ σ) * σ (.inl k) from hsum (.inl k),
      map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, mul_assoc]
  have e2 : H.gclsK Z' = ∑ σ ∈ Ss, C (H.vdd.cls (Lσ σ)) *
      ∑ k : Fin (N + 1), C (σ (.inr k)) * X ^ (k : ℕ) := by
    simp only [Hyp4K.gclsK, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show H.vdd.cls (Z' k) = ∑ σ ∈ Ss, H.vdd.cls (Lσ σ) * σ (.inr k) from hsum (.inr k),
      map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, mul_assoc]
  rw [e1, e2, map_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_mul, map_mul]
  by_cases hne : (Lσ σ).Nonempty
  · obtain ⟨a, ha⟩ := hne
    have h1 : (∑ k : Fin (N + 1), C (σ (.inl k)) * X ^ (k : ℕ)) =
        H.gclsK fun k => D.fiberK (Z k) a := by
      simp only [Hyp4K.gclsK]
      exact Finset.sum_congr rfl fun k _ => by rw [← hfib σ a ha (.inl k)]; rfl
    have h2 : (∑ k : Fin (N + 1), C (σ (.inr k)) * X ^ (k : ℕ)) =
        H.gclsK fun k => D.fiberK (Z' k) a := by
      simp only [Hyp4K.gclsK]
      exact Finset.sum_congr rfl fun k _ => by rw [← hfib σ a ha (.inr k)]; rfl
    rw [h1, h2, h a]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, H.cls_empty, map_zero, map_zero, zero_mul,
      zero_mul]

end TKVFModel

end PseudoExp.Section2
