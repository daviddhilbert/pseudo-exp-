module

public import PseudoExpSection1.Definable
public import PseudoExpSection4.MainYin
public import PseudoExpSection4.MainYinRing

/-!
# S5 for `VF_*`: the category over `j(M)` in `N` is the category of definable sets of `M`

Let `j : M ↪ₑ N` be an elementary embedding of models of `TKVF` (in `L_TK`) with `j 0 = 0` and
`j 1 = 1`, for any `T` with `Hypogenous T ℚ` (the field of exponents is `ℚ`, decision S3). Section 4's `VF_*` over the base `S = j(M)` in `N` has as objects the sets definable
over `j(M)` and as isomorphisms the bijections with graph definable over `j(M)`. Section 4's
`VF_*` of `M` over the base `S = M` has the definable sets and the definable bijections of `M`.

* `vfPre`: `A ↦ j⁻¹(A)`, from the first category to the second;
* `vfPre_iso_iff`: `A ≅ B` exactly when `j⁻¹(A) ≅ j⁻¹(B)` (`Definable.lean`, both directions);
* `vfPre_surjective`: every object of `VF_*` of `M` is some `j⁻¹(A)`, up to equality;
* `gvfAddEquiv`: so `gsk VF_*` over `j(M)` and `gsk VF_*` of `M` are isomorphic additive monoids, and
  the isomorphism preserves the product and the unit (`gvfAddEquiv_mul`, `gvfAddEquiv_one`).
* `gvfRingEquiv`: the same isomorphism, as one for disjoint union and product;
* `grothendieckCongr`: an isomorphism of additive monoids induces one of Grothendieck groups.
-/

@[expose] public section

noncomputable section

namespace PseudoExp.Section1

open FirstOrder FirstOrder.Language GeneralizedEuler.Section2 PseudoExp.Section2
  PseudoExp.Section4 TKVFModel

/-! ### Grothendieck groups -/

section Groth

variable {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]

theorem grothendieck_lift_of {G : Type*} [AddCommGroup G] (f : A →+ G) (a : A) :
    Algebra.GrothendieckAddGroup.lift f (Algebra.GrothendieckAddGroup.of a) = f a := by
  have := Algebra.GrothendieckAddGroup.lift.symm_apply_apply f
  rw [Algebra.GrothendieckAddGroup.lift_symm_apply] at this
  exact DFunLike.congr_fun this a

theorem grothendieck_hom_ext {G : Type*} [AddCommGroup G]
    {u v : Algebra.GrothendieckAddGroup A →+ G}
    (h : ∀ a, u (Algebra.GrothendieckAddGroup.of a) = v (Algebra.GrothendieckAddGroup.of a)) :
    u = v :=
  Algebra.GrothendieckAddGroup.lift.symm.injective (by
    rw [Algebra.GrothendieckAddGroup.lift_symm_apply, Algebra.GrothendieckAddGroup.lift_symm_apply]
    exact AddMonoidHom.ext h)

/-- An isomorphism of additive monoids induces an isomorphism of their Grothendieck groups. -/
def grothendieckCongr (e : A ≃+ B) :
    Algebra.GrothendieckAddGroup A ≃+ Algebra.GrothendieckAddGroup B :=
  let f : Algebra.GrothendieckAddGroup A →+ Algebra.GrothendieckAddGroup B :=
    Algebra.GrothendieckAddGroup.lift (Algebra.GrothendieckAddGroup.of.comp e.toAddMonoidHom)
  let g : Algebra.GrothendieckAddGroup B →+ Algebra.GrothendieckAddGroup A :=
    Algebra.GrothendieckAddGroup.lift (Algebra.GrothendieckAddGroup.of.comp e.symm.toAddMonoidHom)
  { toFun := f
    invFun := g
    left_inv := fun x => by
      have : g.comp f = AddMonoidHom.id _ := grothendieck_hom_ext fun a => by
        change g (f (Algebra.GrothendieckAddGroup.of a)) = Algebra.GrothendieckAddGroup.of a
        simp only [f, g]
        rw [grothendieck_lift_of, AddMonoidHom.comp_apply, grothendieck_lift_of,
          AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.coe_toAddMonoidHom,
          AddEquiv.symm_apply_apply]
      exact DFunLike.congr_fun this x
    right_inv := fun x => by
      have : f.comp g = AddMonoidHom.id _ := grothendieck_hom_ext fun a => by
        change f (g (Algebra.GrothendieckAddGroup.of a)) = Algebra.GrothendieckAddGroup.of a
        simp only [f, g]
        rw [grothendieck_lift_of, AddMonoidHom.comp_apply, grothendieck_lift_of,
          AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.coe_toAddMonoidHom,
          AddEquiv.apply_symm_apply]
      exact DFunLike.congr_fun this x
    map_add' := f.map_add }

theorem grothendieckCongr_of (e : A ≃+ B) (a : A) :
    grothendieckCongr e (Algebra.GrothendieckAddGroup.of a) =
      Algebra.GrothendieckAddGroup.of (e a) := by
  change Algebra.GrothendieckAddGroup.lift
    (Algebra.GrothendieckAddGroup.of.comp e.toAddMonoidHom) (Algebra.GrothendieckAddGroup.of a) = _
  rw [grothendieck_lift_of]
  rfl

end Groth

/-! ### `VF_*` over `j(M)` and `VF_*` of `M` -/

/- The field of exponents is `ℚ` (decision S3 of the author): `T` is any theory with
`Hypogenous T ℚ`. -/
variable {L : Language.{0, 0}} {T : L.Theory} {hT : Hypogenous T ℚ}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]
  {N : Type} [Field N] [LinearOrder N] [IsStrictOrderedRing N] [TopologicalSpace N]
  [OrderTopology N] [L.Structure N]

/-- The whole field is closed under the symbols of `L_TK`. -/
theorem tkClosed_univ (D : TKVFModel hT hexp M) : TKClosed D Set.univ where
  closed := by intro n f x _; trivial
  exp := fun _ _ => trivial
  log := fun _ _ => trivial
  vv := fun _ _ => trivial
  ac := fun _ _ => trivial
  π := fun _ _ => trivial

theorem vfObj_eq {D : TKVFModel hT hexp M} {S : Set M} {m : ℕ} {c c' : Set (Fin m → M)}
    {h : D.TKDef S c} {h' : D.TKDef S c'} (e : c = c') :
    (⟨m, c, h⟩ : D.VFObj S) = ⟨m, c', h'⟩ := by
  subst e; rfl

variable {DM : TKVFModel hT hexp M} {DN : TKVFModel hT hexp N}
  (j : @ElementaryEmbedding (LTK L) M N DM.toLTKStructure DN.toLTKStructure)

/-- `j⁻¹(X)`, for the `L_TK`-structures of `DM` and `DN`. -/
abbrev pre {α : Type*} (X : Set (α → N)) : Set (α → M) :=
  @jPre (LTK L) M N DM.toLTKStructure DN.toLTKStructure j α X

/-- `A ↦ j⁻¹(A)`, from `VF_*` over `j(M)` to `VF_*` of `M`. -/
def vfPre (A : DN.VFObj (Set.range j)) : DM.VFObj Set.univ :=
  letI := DM.toLTKStructure
  letI := DN.toLTKStructure
  ⟨A.m, pre j A.carrier, definable_preimage j A.tkDef⟩

theorem vfPre_carrier (A : DN.VFObj (Set.range j)) : (vfPre j A).carrier = pre j A.carrier :=
  rfl

/-- **S5 for `VF_*`.** Two objects over `j(M)` are isomorphic (by a bijection with graph definable
over `j(M)`) exactly when their preimages are isomorphic in `M` (by a definable bijection). -/
theorem vfPre_iso_iff (A B : DN.VFObj (Set.range j)) : A.Iso B ↔ (vfPre j A).Iso (vfPre j B) := by
  let _ := DM.toLTKStructure
  let _ := DN.toLTKStructure
  constructor
  · rintro ⟨f, hf, hb⟩
    obtain ⟨f₀, hf₀, hdef⟩ := exists_restrict_of_graph j f hf
    exact ⟨f₀, hdef, (bijOn_iff_restrict j f f₀ hf₀ hf A.tkDef B.tkDef).mp hb⟩
  · rintro ⟨g, hg, hb⟩
    obtain ⟨f, hf, hfg⟩ := exists_extend_of_graph j g hg
    exact ⟨f, hf, (bijOn_iff_restrict j f g hfg hf A.tkDef B.tkDef).mpr hb⟩

/-- **S5 for `VF_*`.** Every object of `VF_*` of `M` is the preimage of an object over `j(M)`. -/
theorem vfPre_surjective (B : DM.VFObj Set.univ) : ∃ A : DN.VFObj (Set.range j), vfPre j A = B := by
  let _ := DM.toLTKStructure
  let _ := DN.toLTKStructure
  obtain ⟨m, c, hc⟩ := B
  obtain ⟨A0, hA0, hpre⟩ := exists_definable_preimage_eq j hc
  exact ⟨⟨m, A0, hA0⟩, vfObj_eq hpre⟩

variable (hN : TKClosed DN (Set.range j))

/-- **S5 for `gsk VF_*`.** The classes of `VF_*` over `j(M)` and of `VF_*` of `M` correspond. -/
def gvfEquiv : GVF hN ≃ GVF (tkClosed_univ DM) :=
  Equiv.ofBijective
    (Quotient.map (vfPre j) fun A B h => (vfPre_iso_iff j A B).mp h)
    ⟨fun x y => Quotient.inductionOn₂ x y fun A B h =>
        Quotient.sound ((vfPre_iso_iff j A B).mpr (Quotient.exact h)),
      fun y => Quotient.inductionOn y fun B => by
        obtain ⟨A, hA⟩ := vfPre_surjective j B
        exact ⟨Quotient.mk _ A, by rw [← hA]; rfl⟩⟩

theorem gvfEquiv_mk (A : DN.VFObj (Set.range j)) :
    gvfEquiv j hN (Quotient.mk _ A) = Quotient.mk _ (vfPre j A) := rfl

variable {j}

/-- `j` sends `0` to `0` and `1` to `1`. -/
structure PreservesZeroOne : Prop where
  zero : j 0 = 0
  one : j 1 = 1

variable (hj : PreservesZeroOne (j := j))
include hj

omit hN in
theorem pre_vsumL {m m' : ℕ} (X : Set (Fin m → N)) :
    pre j (vsumL (m' := m') X) = vsumL (m' := m') (pre j X) := by
  have h0 : ∀ a : M, j a = 0 ↔ a = 0 := fun a => by
    rw [← hj.zero]
    exact (@ElementaryEmbedding.injective _ _ _ DM.toLTKStructure DN.toLTKStructure j).eq_iff
  ext z
  simp only [pre, jPre, vsumL, Set.mem_ofPred_eq, Function.comp_apply, h0]
  exact Iff.rfl

omit hN in
theorem pre_vsumR {m m' : ℕ} (X : Set (Fin m' → N)) :
    pre j (vsumR (m := m) X) = vsumR (m := m) (pre j X) := by
  have hinj := @ElementaryEmbedding.injective _ _ _ DM.toLTKStructure DN.toLTKStructure j
  have h0 : ∀ a : M, j a = 0 ↔ a = 0 := fun a => by rw [← hj.zero]; exact hinj.eq_iff
  have h1 : ∀ a : M, j a = 1 ↔ a = 1 := fun a => by rw [← hj.one]; exact hinj.eq_iff
  ext z
  simp only [pre, jPre, vsumR, Set.mem_ofPred_eq, Function.comp_apply, h0, h1]
  exact Iff.rfl

theorem gvfEquiv_add (x y : GVF hN) :
    gvfEquiv j hN (x + y) = gvfEquiv j hN x + gvfEquiv j hN y := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  rename_i A B
  change Quotient.mk _ (vfPre j (vsum hN A B)) = Quotient.mk _ (vsum _ (vfPre j A) (vfPre j B))
  congr 1
  have : pre j (vsumL A.carrier ∪ vsumR B.carrier) =
      vsumL (pre j A.carrier) ∪ vsumR (pre j B.carrier) := by
    rw [← pre_vsumL hj, ← pre_vsumR hj]; rfl
  exact vfObj_eq this

omit hj in
theorem gvfEquiv_mul (x y : GVF hN) :
    gvfEquiv j hN (x * y) = gvfEquiv j hN x * gvfEquiv j hN y := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  rfl

omit hj in
theorem gvfEquiv_one : gvfEquiv j hN 1 = 1 := by
  change Quotient.mk _ (vfPre j (liftOne hN 0 (KObj.point DN _))) =
    Quotient.mk _ (liftOne (tkClosed_univ DM) 0 (KObj.point DM _))
  congr 1
  have : pre j (liftOne hN 0 (KObj.point DN (Set.range j))).carrier =
      (liftOne (tkClosed_univ DM) 0 (KObj.point DM Set.univ)).carrier := by
    ext z
    simp [pre, jPre, liftOne, KObj.point]
    exact ⟨fun _ => trivial, fun _ => trivial⟩
  exact vfObj_eq this

/-- **S5 for `gsk VF_*`**, additively: `gsk VF_*` over `j(M)` and `gsk VF_*` of `M` are isomorphic
monoids under disjoint union; the isomorphism preserves products and the unit. -/
def gvfAddEquiv : GVF hN ≃+ GVF (tkClosed_univ DM) :=
  { gvfEquiv j hN with map_add' := gvfEquiv_add hN hj }

theorem gvfAddEquiv_apply (x : GVF hN) : gvfAddEquiv hN hj x = gvfEquiv j hN x := rfl

/-- **S5 for `gsk VF_*`**, with the product: an isomorphism for disjoint union and product. -/
def gvfRingEquiv : GVF hN ≃+* GVF (tkClosed_univ DM) :=
  { gvfAddEquiv hN hj with map_mul' := gvfEquiv_mul hN }

theorem gvfRingEquiv_symm_apply (x : GVF (tkClosed_univ DM)) :
    (gvfRingEquiv hN hj).symm x = (gvfAddEquiv hN hj).symm x := rfl

end PseudoExp.Section1
