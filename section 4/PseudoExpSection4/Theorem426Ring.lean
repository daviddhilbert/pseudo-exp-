module

public import PseudoExpSection4.Theorem426
public import PseudoExpSection4.GradedSemiring

/-!
# Theorem 4.26: the semiring isomorphism

The product of `VF_*` is the Cartesian product `VFObj.prod`; on classes it is a multiplication of
`gsk VF_*` with unit the class of a point (`𝕃_0` of the point of `Def^C_K`).

* `VFObj.prod_congr`, `VFObj.prod_comm`, `VFObj.sigma_prod` (the product distributes over finite
  disjoint unions), `liftOne_prod` (`𝕃_i(X) × 𝕃_j(Y) ≅ 𝕃_{i+j}(X × Y)`).
* `Hyp4K.mk_liftG_mul`: `[𝕃U] [𝕃V] = 𝕃([U] [V])`; so `𝕃 : 𝒪[X] → gsk VF_*` is multiplicative.
* `Hyp4X.integralRing`: **Theorem 4.26**, the canonical isomorphism of Grothendieck semirings
  `∫ : gsk VF_* ≃+* 𝒪 ⌞ 𝒪`; `Hyp4X.integralRingIsp`: the same onto `gsk Λ[*] / isp`, the
  quotient of the semiring `gsk Λ[*]` by the congruence `isp[*]` (Remark 4.12,
  `Hyp4K.ispLamQuotEquiv`), with `∫ [A] = [U] / isp` iff `[A] = [𝕃U]`
  (`Hyp4X.integralRingIsp_mk_eq_iff`).
* `Hyp4X.gvfCommSemiring`: `gsk VF_*`, with the disjoint union and the product, is a commutative
  semiring (transported along `∫`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 PseudoExp.Section4
  Polynomial

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M} {S : Set M}

/-! ### Isomorphisms of products -/

section Prod

theorem tkFun1_prefix {P : Set M} {a b k : ℕ} {f : (Fin a → M) → (Fin k → M)}
    (hf : D.TKFunV P f) (q : Fin k) :
    D.TKFun1 P fun z : Fin (a + b) → M => f (fun i => z (Fin.castAdd b i)) q :=
  TKFun1.comp_vecV (tkFunV_comp_map (D := D) (P := P) (Fin.castAdd b)) (hf.coord q)

theorem tkFun1_suffix {P : Set M} {a b k : ℕ} {f : (Fin b → M) → (Fin k → M)}
    (hf : D.TKFunV P f) (q : Fin k) :
    D.TKFun1 P fun z : Fin (a + b) → M => f (fun j => z (Fin.natAdd a j)) q :=
  TKFun1.comp_vecV (tkFunV_comp_map (D := D) (P := P) (Fin.natAdd a)) (hf.coord q)

theorem append_split {a b : ℕ} (z : Fin (a + b) → M) :
    Fin.append (fun i => z (Fin.castAdd b i)) (fun j => z (Fin.natAdd a j)) = z := by
  funext q
  refine Fin.addCases (fun i => ?_) (fun j => ?_) q <;> simp

/-- Products of isomorphic objects are isomorphic. -/
theorem VFObj.prod_congr {A A' B B' : D.VFObj S} (hA : A.Iso A') (hB : B.Iso B') :
    (A.prod B).Iso (A'.prod B') := by
  obtain ⟨f, hf, hfb⟩ := hA
  obtain ⟨g, hg, hgb⟩ := hB
  refine ⟨fun z => Fin.append (f fun i => z (Fin.castAdd B.m i)) (g fun j => z (Fin.natAdd A.m j)),
    ?_, ⟨fun z hz => ?_, fun z hz z' hz' e => ?_, fun w hw => ?_⟩⟩
  · refine tkFunV_of_coords fun q => ?_
    refine Fin.addCases (fun i => ?_) (fun j => ?_) q
    · simp only [Fin.append_left]; exact tkFun1_prefix hf i
    · simp only [Fin.append_right]; exact tkFun1_suffix hg j
  · refine ⟨?_, ?_⟩
    · simp only [Fin.append_left]; exact hfb.mapsTo hz.1
    · simp only [Fin.append_right]; exact hgb.mapsTo hz.2
  · have e1 : f (fun i => z (Fin.castAdd B.m i)) = f (fun i => z' (Fin.castAdd B.m i)) := by
      funext i; have := congrFun e (Fin.castAdd B'.m i); simpa using this
    have e2 : g (fun j => z (Fin.natAdd A.m j)) = g (fun j => z' (Fin.natAdd A.m j)) := by
      funext j; have := congrFun e (Fin.natAdd A'.m j); simpa using this
    have h1 := hfb.injOn hz.1 hz'.1 e1
    have h2 := hgb.injOn hz.2 hz'.2 e2
    rw [← append_split z, ← append_split z', h1, h2]
  · obtain ⟨x, hx, hxe⟩ := hfb.surjOn hw.1
    obtain ⟨y, hy, hye⟩ := hgb.surjOn hw.2
    refine ⟨Fin.append x y, ⟨by simpa using hx, by simpa using hy⟩, ?_⟩
    simp only [Fin.append_left, Fin.append_right]
    rw [hxe, hye]
    exact append_split w

/-- The product is commutative up to isomorphism. -/
theorem VFObj.prod_comm (A B : D.VFObj S) : (A.prod B).Iso (B.prod A) := by
  refine ⟨fun z => Fin.append (fun j => z (Fin.natAdd A.m j)) (fun i => z (Fin.castAdd B.m i)),
    ?_, ⟨fun z hz => ?_, fun z hz z' hz' e => ?_, fun w hw => ?_⟩⟩
  · refine tkFunV_of_coords fun q => ?_
    refine Fin.addCases (fun i => ?_) (fun j => ?_) q
    · simp only [Fin.append_left]; exact tkFun1_var _
    · simp only [Fin.append_right]; exact tkFun1_var _
  · exact ⟨by simpa using hz.2, by simpa using hz.1⟩
  · rw [← append_split z, ← append_split z']
    congr 1
    · funext i; have := congrFun e (Fin.natAdd B.m i); simpa using this
    · funext j; have := congrFun e (Fin.castAdd A.m j); simpa using this
  · refine ⟨Fin.append (fun i => w (Fin.natAdd B.m i)) (fun j => w (Fin.castAdd A.m j)),
      ⟨by simpa using hw.2, by simpa using hw.1⟩, ?_⟩
    simp only [Fin.append_left, Fin.append_right]
    exact append_split w

/-- **Gluing along images**: if the carriers of `A` and `B` are the disjoint unions of the images
of the same definable sets `C t` under definable injections, then `A ≅ B`. -/
theorem VFObj.iso_of_images (hS0 : (0 : M) ∈ S) {A B : D.VFObj S} {r : ℕ} {k : Fin r → ℕ}
    (C : ∀ t, Set (Fin (k t) → M)) (hC : ∀ t, D.TKDef S (C t))
    (α : ∀ t, (Fin (k t) → M) → (Fin A.m → M)) (β : ∀ t, (Fin (k t) → M) → (Fin B.m → M))
    (hα : ∀ t, D.TKFunV S (α t)) (hβ : ∀ t, D.TKFunV S (β t))
    (hαi : ∀ t, Set.InjOn (α t) (C t)) (hβi : ∀ t, Set.InjOn (β t) (C t))
    (hA : A.carrier = ⋃ t, α t '' C t) (hB : B.carrier = ⋃ t, β t '' C t)
    (hdA : Pairwise fun s t => Disjoint (α s '' C s) (α t '' C t))
    (hdB : Pairwise fun s t => Disjoint (β s '' C s) (β t '' C t)) : A.Iso B := by
  refine VFObj.iso_of_pieces hS0 (fun t => α t '' C t) (fun t => β t '' C t)
    (fun t => tkDef_image (hC t) (hα t)) hA hB hdA hdB fun t => ?_
  obtain ⟨g, hg, hgb, -⟩ := tkFunV_invOn (hC t) (tkDef_image (hC t) (hα t)) hS0 (hα t)
    (hαi t).bijOn_image
  exact ⟨β t ∘ g, hg.comp (hβ t), (hβi t).bijOn_image.comp hgb⟩

/-- The product distributes over finite disjoint unions. -/
theorem VFObj.sigma_prod (hS : TKClosed D S) {r : ℕ} (F : Fin r → D.VFObj S) (B : D.VFObj S) :
    ((VFObj.sigma hS F).prod B).Iso (VFObj.sigma hS fun t => (F t).prod B) := by
  have hS0 := zero_mem_of_closed hS
  set Am := maxArity fun i => (F i).m with hAm
  set Bm := maxArity fun i => ((F i).prod B).m with hBm
  have htag : ∀ (s t : Fin r) (x : Fin (F s).m → M) (y : Fin (F t).m → M),
      tagEmb (A := Am) (F s).m s x = tagEmb (A := Am) (F t).m t y → s = t := by
    intro s t x y e
    by_contra hst
    exact Set.disjoint_left.1 (tagEmb_disjoint (le_maxArity (fun i => (F i).m) s)
      (le_maxArity (fun i => (F i).m) t) (fun h => hst (Fin.ext h)) {x} {y})
      ⟨x, rfl, rfl⟩ ⟨y, rfl, e.symm⟩
  let C : ∀ t, Set (Fin ((F t).m + B.m) → M) := fun t =>
    {z | (fun i => z (Fin.castAdd B.m i)) ∈ (F t).carrier ∧
      (fun j => z (Fin.natAdd (F t).m j)) ∈ B.carrier}
  let α : ∀ t, (Fin ((F t).m + B.m) → M) → (Fin ((Am + 1) + B.m) → M) := fun t z =>
    Fin.append (tagEmb (A := Am) (F t).m t fun i => z (Fin.castAdd B.m i))
      fun j => z (Fin.natAdd (F t).m j)
  let β : ∀ t, (Fin ((F t).m + B.m) → M) → (Fin (Bm + 1) → M) := fun t =>
    tagEmb (A := Bm) ((F t).m + B.m) t
  have hαt : ∀ t (z : Fin ((F t).m + B.m) → M) (i : Fin (F t).m),
      α t z (Fin.castAdd B.m (⟨i, by have := le_maxArity (fun i => (F i).m) t; omega⟩ :
        Fin (Am + 1))) = z (Fin.castAdd B.m i) := by
    intro t z i
    simp only [α, Fin.append_left]
    exact tagEmb_low (A := Am) t _ i (le_maxArity (fun i => (F i).m) t)
  have hαn : ∀ t (z : Fin ((F t).m + B.m) → M) (j : Fin B.m),
      α t z (Fin.natAdd (Am + 1) j) = z (Fin.natAdd (F t).m j) := by
    intro t z j
    simp only [α, Fin.append_right]
  refine VFObj.iso_of_images (k := fun t => (F t).m + B.m) hS0 C (fun t => ((F t).prod B).tkDef)
    α β (fun t => ?_) (fun t => tkFunV_tagEmb hS t) (fun t => ?_)
    (fun t => (tagEmb_injective (m := (F t).m + B.m) (le_maxArity (fun i => ((F i).prod B).m) t)
      t).injOn) ?_ rfl ?_
    (fun s t hst => tagEmb_disjoint (m := (F s).m + B.m) (m' := (F t).m + B.m)
      (le_maxArity (fun i => ((F i).prod B).m) s) (le_maxArity (fun i => ((F i).prod B).m) t)
      (fun h => hst (Fin.ext h)) _ _)
  · show D.TKFunV S (fun z : Fin ((F t).m + B.m) → M => (α t z : Fin ((Am + 1) + B.m) → M))
    refine tkFunV_of_coords fun q => ?_
    refine Fin.addCases (fun i => ?_) (fun j => ?_) q
    · simp only [α, Fin.append_left]
      exact tkFun1_prefix (b := B.m) (tkFunV_tagEmb (A := Am) hS t) i
    · simp only [α, Fin.append_right]
      exact tkFun1_var _
  · intro z _ z' _ e
    have e1 : (fun i => z (Fin.castAdd B.m i)) = fun i => z' (Fin.castAdd B.m i) := by
      refine tagEmb_injective (le_maxArity (fun i => (F i).m) t) t ?_
      funext q
      have := congrFun e (Fin.castAdd B.m q)
      simp only [α, Fin.append_left] at this
      exact this
    have e2 : (fun j => z (Fin.natAdd (F t).m j)) = fun j => z' (Fin.natAdd (F t).m j) := by
      funext j
      have := congrFun e (Fin.natAdd (Am + 1) j)
      rwa [hαn, hαn] at this
    rw [← append_split z, ← append_split z', e1, e2]
  · ext z
    constructor
    · rintro ⟨hz1, hz2⟩
      obtain ⟨t, x, hx, hxe⟩ := Set.mem_iUnion.1 hz1
      refine Set.mem_iUnion.2 ⟨t, Fin.append x fun j => z (Fin.natAdd (Am + 1) j), ⟨?_, ?_⟩, ?_⟩
      · show (fun i => (Fin.append x fun j => z (Fin.natAdd (Am + 1) j) :
          Fin ((F t).m + B.m) → M) (Fin.castAdd B.m i)) ∈ (F t).carrier
        simp only [Fin.append_left]; exact hx
      · show (fun j => (Fin.append x fun j => z (Fin.natAdd (Am + 1) j) :
          Fin ((F t).m + B.m) → M) (Fin.natAdd (F t).m j)) ∈ B.carrier
        simp only [Fin.append_right]; exact hz2
      · show Fin.append (tagEmb (A := Am) (F t).m t fun i => (Fin.append x
          fun j => z (Fin.natAdd (Am + 1) j) : Fin ((F t).m + B.m) → M) (Fin.castAdd B.m i))
          (fun j => (Fin.append x fun j => z (Fin.natAdd (Am + 1) j) :
            Fin ((F t).m + B.m) → M) (Fin.natAdd (F t).m j)) = z
        simp only [Fin.append_left, Fin.append_right]
        rw [hxe]
        exact append_split z
    · intro hz
      obtain ⟨t, z', ⟨hz1, hz2⟩, rfl⟩ := Set.mem_iUnion.1 hz
      refine ⟨Set.mem_iUnion.2 ⟨t, _, hz1, ?_⟩, ?_⟩
      · funext q
        exact (Fin.append_left _ _ q).symm
      · show (fun j => α t z' (Fin.natAdd (Am + 1) j)) ∈ B.carrier
        simp only [hαn]
        exact hz2
  · intro s t hst
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, -, rfl⟩ ⟨z', -, e⟩
    refine hst (htag t s (fun i => z' (Fin.castAdd B.m i)) (fun i => z (Fin.castAdd B.m i))
      ?_).symm
    funext q
    have := congrFun e (Fin.castAdd B.m q)
    simp only [α, Fin.append_left] at this
    exact this

end Prod

/-! ### The product of two lifts -/

section LiftProd

variable (hS : TKClosed D S)

/-- The rearrangement `(t, x, s, y) ↦ (t, s, x, y)`, as a map of indices. -/
def liftIdx (i j a b : ℕ) : Fin ((i + j) + (a + b)) → Fin ((i + a) + (j + b)) :=
  Fin.addCases
    (Fin.addCases (fun k => Fin.castAdd _ (Fin.castAdd _ k)) fun k => Fin.natAdd _ (Fin.castAdd _ k))
    (Fin.addCases (fun l => Fin.castAdd _ (Fin.natAdd _ l)) fun l => Fin.natAdd _ (Fin.natAdd _ l))

/-- The inverse rearrangement. -/
def liftIdx' (i j a b : ℕ) : Fin ((i + a) + (j + b)) → Fin ((i + j) + (a + b)) :=
  Fin.addCases
    (Fin.addCases (fun k => Fin.castAdd _ (Fin.castAdd _ k)) fun l => Fin.natAdd _ (Fin.castAdd _ l))
    (Fin.addCases (fun k => Fin.castAdd _ (Fin.natAdd _ k)) fun l => Fin.natAdd _ (Fin.natAdd _ l))

theorem liftIdx_liftIdx' (i j a b : ℕ) (q : Fin ((i + a) + (j + b))) :
    liftIdx i j a b (liftIdx' i j a b q) = q := by
  refine Fin.addCases (fun q => ?_) (fun q => ?_) q <;>
    refine Fin.addCases (fun k => ?_) (fun k => ?_) q <;> simp [liftIdx, liftIdx']

theorem liftIdx'_liftIdx (i j a b : ℕ) (q : Fin ((i + j) + (a + b))) :
    liftIdx' i j a b (liftIdx i j a b q) = q := by
  refine Fin.addCases (fun q => ?_) (fun q => ?_) q <;>
    refine Fin.addCases (fun k => ?_) (fun k => ?_) q <;> simp [liftIdx, liftIdx']

/-- `𝕃_i(X) × 𝕃_j(Y) ≅ 𝕃_{i+j}(X × Y)`. -/
theorem liftOne_prod (i j : ℕ) (P Q : D.KObj S) :
    ((liftOne hS i P).prod (liftOne hS j Q)).Iso (liftOne hS (i + j) (P.prod Q)) := by
  refine ⟨fun w : Fin ((i + P.m) + (j + Q.m)) → M => w ∘ liftIdx i j P.m Q.m, tkFunV_comp_map _,
    ⟨fun w hw => ?_, fun w _ w' _ e => ?_, fun v hv => ?_⟩⟩
  · obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hw
    refine ⟨fun k => ?_, ?_, ?_⟩
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · show D.OneAddM (w (liftIdx i j P.m Q.m (Fin.castAdd (P.m + Q.m) (Fin.castAdd j k))))
        simp only [liftIdx, Fin.addCases_left]; exact h1 k
      · show D.OneAddM (w (liftIdx i j P.m Q.m (Fin.castAdd (P.m + Q.m) (Fin.natAdd i k))))
        simp only [liftIdx, Fin.addCases_left, Fin.addCases_right]; exact h3 k
    · show (fun a => w (liftIdx i j P.m Q.m (Fin.natAdd (i + j) (Fin.castAdd Q.m a)))) ∈ P.carrier
      simp only [liftIdx, Fin.addCases_left, Fin.addCases_right]; exact h2
    · show (fun b => w (liftIdx i j P.m Q.m (Fin.natAdd (i + j) (Fin.natAdd P.m b)))) ∈ Q.carrier
      simp only [liftIdx, Fin.addCases_right]; exact h4
  · funext q
    have := congrFun e (liftIdx' i j P.m Q.m q)
    exact (congrArg w (liftIdx_liftIdx' i j P.m Q.m q)).symm.trans
      (this.trans (congrArg w' (liftIdx_liftIdx' i j P.m Q.m q)))
  · obtain ⟨h1, h2, h3⟩ := hv
    refine ⟨v ∘ liftIdx' i j P.m Q.m, ⟨⟨fun k => ?_, ?_⟩, ⟨fun k => ?_, ?_⟩⟩, ?_⟩
    · show D.OneAddM (v (liftIdx' i j P.m Q.m (Fin.castAdd (j + Q.m) (Fin.castAdd P.m k))))
      simp only [liftIdx', Fin.addCases_left]; exact h1 (Fin.castAdd j k)
    · show (fun a => v (liftIdx' i j P.m Q.m (Fin.castAdd (j + Q.m) (Fin.natAdd i a)))) ∈ P.carrier
      simp only [liftIdx', Fin.addCases_left, Fin.addCases_right]; exact h2
    · show D.OneAddM (v (liftIdx' i j P.m Q.m (Fin.natAdd (i + P.m) (Fin.castAdd Q.m k))))
      simp only [liftIdx', Fin.addCases_left, Fin.addCases_right]; exact h1 (Fin.natAdd i k)
    · show (fun b => v (liftIdx' i j P.m Q.m (Fin.natAdd (i + P.m) (Fin.natAdd j b)))) ∈ Q.carrier
      simp only [liftIdx', Fin.addCases_right]; exact h3
    · funext q
      exact congrArg v (liftIdx'_liftIdx i j P.m Q.m q)

end LiftProd

/-! ### The multiplication of `gsk VF_*` -/

section Mul

variable (hS : TKClosed D S)

instance : Mul (GVF hS) :=
  ⟨Quotient.map₂ VFObj.prod fun _ _ hA _ _ hB => VFObj.prod_congr hA hB⟩

/-- The unit: the class of a point. -/
instance : One (GVF hS) := ⟨⟦liftOne hS 0 (KObj.point D S)⟧⟩

theorem GVF.mk_mul (A B : D.VFObj S) : (⟦A⟧ * ⟦B⟧ : GVF hS) = ⟦A.prod B⟧ := rfl

theorem GVF.mul_comm' (x y : GVF hS) : x * y = y * x :=
  Quotient.inductionOn₂ x y fun A B => Quotient.sound (VFObj.prod_comm A B)

theorem GVF.sigma_mul {r : ℕ} (F : Fin r → D.VFObj S) (B : D.VFObj S) :
    (⟦VFObj.sigma hS F⟧ * ⟦B⟧ : GVF hS) = ∑ t, ⟦F t⟧ * ⟦B⟧ := by
  rw [GVF.mk_mul, Quotient.sound (VFObj.sigma_prod hS F B), GVF.mk_sigma]
  rfl

end Mul

/-- `[𝕃U] [𝕃V] = 𝕃([U] [V])`: `𝕃` is multiplicative. -/
theorem Hyp4K.mk_liftG_mul (H : D.Hyp4K S) {n n' : ℕ} (U : D.GObj S n) (V : D.GObj S n') :
    (⟦liftG H.closed U⟧ * ⟦liftG H.closed V⟧ : GVF H.closed) =
      H.lbar (H.gcls U * H.gcls V) := by
  have hone : ∀ (i j : ℕ) (P Q : D.KObj S),
      (⟦liftOne H.closed i P⟧ * ⟦liftOne H.closed j Q⟧ : GVF H.closed) =
        H.lbar (C (H.kcls P) * X ^ i * (C (H.kcls Q) * X ^ j)) := by
    intro i j P Q
    rw [GVF.mk_mul, Quotient.sound (liftOne_prod H.closed i j P Q), ← H.lone_eq, H.kcls_prod,
      ← H.lbar_monomial]
    congr 1
    rw [map_mul, pow_add]
    ring
  have hi : ∀ i : Fin (n + 1),
      (⟦liftOne H.closed i (U.part i)⟧ * ⟦liftG H.closed V⟧ : GVF H.closed) =
        ∑ j : Fin (n' + 1), H.lbar (C (H.kcls (U.part i)) * X ^ (i : ℕ) *
          (C (H.kcls (V.part j)) * X ^ (j : ℕ))) := by
    intro i
    rw [GVF.mul_comm', liftG, GVF.sigma_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [GVF.mul_comm', hone]
  rw [liftG, GVF.sigma_mul, Finset.sum_congr rfl fun i _ => hi i]
  rw [Hyp4K.gcls, Hyp4K.gcls, Finset.sum_mul_sum, map_sum, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [H.cvN_of_lt, H.cvN_of_lt]

/-! ### Theorem 4.26: the semiring isomorphism -/

theorem Hyp4X.exists_liftG_class (H : D.Hyp4X S) (x : GVF H.closed) :
    ∃ (n : ℕ) (U : D.GObj S n), x = ⟦liftG H.closed U⟧ := by
  induction x using Quotient.inductionOn with
  | h A =>
    obtain ⟨n, U, hU⟩ := H.toHyp4.exists_lift A
    exact ⟨n, U, Quotient.sound hU⟩

theorem Hyp4X.integral_mul (H : D.Hyp4X S) (hbij : H.BijInv) (x y : GVF H.closed) :
    H.integral hbij (x * y) =
      H.integral hbij x * H.integral hbij y := by
  obtain ⟨n, U, rfl⟩ := H.exists_liftG_class x
  obtain ⟨n', V, rfl⟩ := H.exists_liftG_class y
  rw [H.toHyp4K.mk_liftG_mul, H.integral_lbar, map_mul, H.integral_mk_liftG,
    H.integral_mk_liftG]

theorem Hyp4X.integral_one (H : D.Hyp4X S) (hbij : H.BijInv) :
    H.integral hbij 1 = 1 := by
  have e : (1 : GVF H.closed) = H.toHyp4K.lbar (C 1 * X ^ 0) := by
    rw [H.toHyp4K.lbar_monomial, ← H.toHyp4K.kcls_point, H.toHyp4K.lone_eq]
    rfl
  rw [e, H.integral_lbar, pow_zero, mul_one, map_one, map_one]

/-- **Theorem 4.26**: the canonical isomorphism of Grothendieck semirings
`∫ : gsk VF_* ≃+* 𝒪 ⌞ 𝒪`. -/
noncomputable def Hyp4X.integralRing (H : D.Hyp4X S) (hbij : H.BijInv) : GVF H.closed ≃+* DimEuler2 :=
  { H.integral hbij with map_mul' := H.integral_mul hbij }

/-- **Theorem 4.26**, onto `gsk Λ[*] / isp`: the quotient of the semiring `gsk Λ[*]` by the
semiring congruence `isp[*]` (Remark 4.12). -/
noncomputable def Hyp4X.integralRingIsp (H : D.Hyp4X S) (hbij : H.BijInv) :
    GVF H.closed ≃+* H.toHyp4K.ispLam.Quotient :=
  (H.integralRing hbij).trans H.toHyp4K.ispLamQuotEquiv.symm

/-- **Theorem 4.26**, the characterization: `∫ [A] = [U] / isp` if and only if `[A] = [𝕃U]`. -/
theorem Hyp4X.integralRingIsp_mk_eq_iff (H : D.Hyp4X S) (hbij : H.BijInv) (A : D.VFObj S)
    (U : D.LamObj S) :
    H.integralRingIsp hbij ⟦A⟧ = ((⟦U⟧ : GLam H.toHyp4K) : H.toHyp4K.ispLam.Quotient) ↔
      A.Iso (liftG H.closed U.2) := by
  show H.toHyp4K.ispLamQuotEquiv.symm (H.integralRing hbij ⟦A⟧) = _ ↔ _
  rw [RingEquiv.symm_apply_eq, H.toHyp4K.ispLamQuotEquiv_mk]
  exact H.integral_mk_eq_iff hbij A U.2

section Semiring

variable (hS : TKClosed D S)

/-- Powers in `gsk VF_*`. -/
instance : Pow (GVF hS) ℕ := ⟨fun x n => npowRec n x⟩

/-- The natural numbers in `gsk VF_*`. -/
instance : NatCast (GVF hS) := ⟨Nat.unaryCast⟩

end Semiring

/-- `gsk VF_*`, with the disjoint union and the product, is a commutative semiring (transported
along `∫`, which is injective and preserves the operations). -/
@[instance_reducible]
noncomputable def Hyp4X.gvfCommSemiring (H : D.Hyp4X S) (hbij : H.BijInv) :
    CommSemiring (GVF H.closed) :=
  Function.Injective.commSemiring (H.integral hbij) (H.integral hbij).injective
    (map_zero _) (H.integral_one hbij) (map_add _) (H.integral_mul hbij)
    (fun n x => map_nsmul (H.integral hbij) n x)
    (fun x n => by
      induction n with
      | zero => exact H.integral_one hbij
      | succ n ih =>
        show H.integral hbij (npowRec n x * x) = _
        rw [H.integral_mul, pow_succ]
        rw [← ih]
        rfl)
    (fun n => by
      induction n with
      | zero => exact map_zero _
      | succ n ih =>
        show H.integral hbij (Nat.unaryCast n + 1) = _
        rw [map_add, H.integral_one, Nat.cast_succ, ← ih]
        rfl)

end TKVFModel

end PseudoExp.Section2
