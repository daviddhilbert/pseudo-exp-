module

public import PseudoExpSection4.Lift

/-!
# `𝕃` (Definition 4.5), its additivity, and Lemma 4.20

* `liftOne hS i X = (1 + 𝔪)^i × X ⊆ VF^{i + m}`; `liftG hS U = ∐_{i ≤ n} 𝕃_i(U_i)` for `U ∈ Λ[≤ n]`.
* `liftOne_congr`: isomorphic objects have isomorphic lifts.
* `Hyp4K.liftOne_sum`: `𝕃_i(X ⊔ Y) ≅ 𝕃_i(X) ⊔ 𝕃_i(Y)`.
* `Hyp4K.liftOne_blowup`: `𝕃_{j+1}(C) ≅ 𝕃_{j+1}(C × Q) ⊔ 𝕃_j(C)`.
-/

@[expose] public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 PseudoExp.Section4
  Polynomial SignedValuedData

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

variable {D : TKVFModel hT hexp M} {S : Set M}

/-- `1 + 𝔪`. -/
def OneAddM (D : TKVFModel hT hexp M) (t : M) : Prop := |D.vv (t - 1)| < 1

theorem tkDef_oneAddM {P : Set M} (hP1 : (1 : M) ∈ P) {α : Type*} [Finite α] (a : α) :
    D.TKDef P {z : α → M | D.OneAddM (z a)} :=
  tkDef_lt ((tkFun1_var a).sub (tkFun1_const hP1)).vv.abs (tkFun1_const hP1)

/-- `𝕃_i(X) = (1 + 𝔪)^i × X` (Definition 4.5). -/
def liftOne (hS : TKClosed D S) (i : ℕ) (X : D.KObj S) : D.VFObj S where
  m := i + X.m
  carrier := {z | (∀ k : Fin i, D.OneAddM (z (Fin.castAdd X.m k))) ∧
    (fun j => z (Fin.natAdd i j)) ∈ X.carrier}
  tkDef := by
    let _ := D.toLTKStructure
    refine TKDef.inter ?_ (tkDef_comp (Fin.natAdd i) X.tkDef)
    exact (show D.TKDef S (⋂ k : Fin i, {z : Fin (i + X.m) → M |
        D.OneAddM (z (Fin.castAdd X.m k))}) from Set.definable_iInter_of_finite fun k =>
      tkDef_oneAddM (one_mem_of_closed hS) _).congr
      (by ext z; simp only [Set.mem_iInter]; exact Iff.rfl)

/-- `𝕃U = ∐_{i ≤ n} 𝕃_i(U_i)` for `U ∈ Λ[≤ n]` (Definition 4.5). -/
def liftG (hS : TKClosed D S) {n : ℕ} (U : D.GObj S n) : D.VFObj S :=
  VFObj.sigma hS fun i : Fin (n + 1) => liftOne hS i (U.part i)

/-! ### Maps acting on the last block -/

/-- `(t, x) ↦ (t, g x)`. -/
def appendMap (i : ℕ) {a b : ℕ} (g : (Fin a → M) → (Fin b → M)) (z : Fin (i + a) → M) :
    Fin (i + b) → M :=
  Fin.append (fun k => z (Fin.castAdd a k)) (g fun j => z (Fin.natAdd i j))

theorem appendMap_left (i : ℕ) {a b : ℕ} (g : (Fin a → M) → (Fin b → M)) (z : Fin (i + a) → M)
    (k : Fin i) : appendMap i g z (Fin.castAdd b k) = z (Fin.castAdd a k) := by
  simp [appendMap]

theorem appendMap_right (i : ℕ) {a b : ℕ} (g : (Fin a → M) → (Fin b → M)) (z : Fin (i + a) → M)
    : (fun j => appendMap i g z (Fin.natAdd i j)) = g fun j => z (Fin.natAdd i j) := by
  funext j; simp [appendMap]

theorem appendMap_append (i : ℕ) {a b : ℕ} (g : (Fin a → M) → (Fin b → M)) (t : Fin i → M)
    (x : Fin a → M) : appendMap i g (Fin.append t x) = Fin.append t (g x) := by
  simp only [appendMap, Fin.append_left, Fin.append_right]

theorem appendMap_left' (i : ℕ) {a b : ℕ} (g : (Fin a → M) → (Fin b → M)) (z : Fin (i + a) → M) :
    (fun k => appendMap i g z (Fin.castAdd b k)) = fun k => z (Fin.castAdd a k) := by
  funext k; simp [appendMap]

/-- Surjectivity of `appendMap` onto points whose last block is in the image of `g`. -/
theorem appendMap_eq_of (i : ℕ) {a b : ℕ} (g : (Fin a → M) → (Fin b → M)) (w : Fin (i + b) → M)
    (x : Fin a → M) (hx : g x = fun j => w (Fin.natAdd i j)) :
    appendMap i g (Fin.append (fun k => w (Fin.castAdd b k)) x) = w := by
  rw [appendMap_append, hx, Fin.append_castAdd_natAdd]

theorem tkFunV_appendMap {P : Set M} (i : ℕ) {a b : ℕ} {g : (Fin a → M) → (Fin b → M)}
    (hg : D.TKFunV P g) : D.TKFunV P (appendMap (M := M) i g) := by
  refine tkFunV_of_coords fun k => ?_
  refine Fin.addCases (fun k => ?_) (fun j => ?_) k
  · simpa [appendMap] using tkFun1_var (D := D) (P := P) (Fin.castAdd a k)
  · simp only [appendMap, Fin.append_right]
    exact (hg.coord j).comp_vecV (tkFunV_comp_map (Fin.natAdd i))

theorem appendMap_injective (i : ℕ) {a b : ℕ} {g : (Fin a → M) → (Fin b → M)}
    {X : Set (Fin a → M)} (hg : Set.InjOn g X) :
    Set.InjOn (appendMap (M := M) i g) {z | (fun j => z (Fin.natAdd i j)) ∈ X} := by
  intro z hz z' hz' e
  have h1 : ∀ k : Fin i, z (Fin.castAdd a k) = z' (Fin.castAdd a k) := fun k => by
    have := congrFun e (Fin.castAdd b k); simpa [appendMap] using this
  have h2 := hg hz hz' (by
    have := congrArg (fun w : Fin (i + b) → M => fun j => w (Fin.natAdd i j)) e
    simpa only [appendMap_right] using this)
  funext k
  refine Fin.addCases (fun k => h1 k) (fun j => ?_) k
  exact congrFun h2 j

theorem liftOne_congr (hS : TKClosed D S) (i : ℕ) {X Y : D.KObj S} (h : X.Iso Y) :
    (liftOne hS i X).Iso (liftOne hS i Y) := by
  obtain ⟨f, hf, hbij⟩ := h
  refine ⟨appendMap i f, tkFunV_appendMap i hf, ⟨fun z hz => ?_, fun z hz z' hz' e => ?_,
    fun w hw => ?_⟩⟩
  · refine ⟨fun k => ?_, ?_⟩
    · have := hz.1 k; simpa [appendMap] using this
    · have := hbij.mapsTo hz.2; simpa [appendMap] using this
  · exact appendMap_injective i hbij.injOn hz.2 hz'.2 e
  · obtain ⟨x, hx, hxw⟩ := hbij.surjOn hw.2
    refine ⟨Fin.append (fun k => w (Fin.castAdd Y.m k)) x, ⟨fun k => ?_, ?_⟩,
      appendMap_eq_of i f w x hxw⟩
    · simpa using hw.1 k
    · simpa using hx

theorem liftG_congr (hS : TKClosed D S) {n : ℕ} {U V : D.GObj S n} (h : U.Iso V) :
    (liftG hS U).Iso (liftG hS V) :=
  VFObj.sigma_iso hS fun i => liftOne_congr hS i (h i)

/-! ### Additivity of `𝕃_i` -/

theorem Hyp4K.liftOne_sum (H : D.Hyp4K S) (i : ℕ) (X Y : D.KObj S) :
    (liftOne H.closed i (H.sum X Y)).Iso
      (vsum H.closed (liftOne H.closed i X) (liftOne H.closed i Y)) := by
  set hS := H.closed
  have hS0 := zero_mem_of_closed hS
  set eL := appendMap (M := M) i (jL X.m Y.m)
  set eR := appendMap (M := M) i (jR X.m Y.m)
  have hsL : jL X.m Y.m '' X.carrier = sumL X Y :=
    (vsumL_bij (D := D) (S := S) (m' := Y.m) X.carrier hS0).2.image_eq
  have hsR : jR X.m Y.m '' Y.carrier = sumR X Y :=
    (vsumR_bij (D := D) (S := S) (m := X.m) Y.carrier hS0 (one_mem_of_closed hS)).2.image_eq
  have hinjL : Set.InjOn eL (liftOne hS i X).carrier := fun z hz z' hz' e =>
    appendMap_injective i (jL_inj X.m Y.m).injOn (X := Set.univ) trivial trivial e
  have hinjR : Set.InjOn eR (liftOne hS i Y).carrier := fun z hz z' hz' e =>
    appendMap_injective i (jR_inj X.m Y.m).injOn (X := Set.univ) trivial trivial e
  refine VFObj.iso_of_pieces hS0 ![eL '' (liftOne hS i X).carrier, eR '' (liftOne hS i Y).carrier]
    ![jL _ _ '' (liftOne hS i X).carrier, jR _ _ '' (liftOne hS i Y).carrier] ?_ ?_ ?_ ?_ ?_ ?_
  · intro k; fin_cases k
    · exact tkDef_image (liftOne hS i X).tkDef (tkFunV_appendMap i (jL_tk hS _ _))
    · exact tkDef_image (liftOne hS i Y).tkDef (tkFunV_appendMap i (jR_tk hS _ _))
  · rw [iUnion_two]
    ext z
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_union]
    constructor
    · rintro ⟨hz1, hz2 | hz2⟩
      · rw [← hsL] at hz2
        obtain ⟨x, hx, hxz⟩ := hz2
        refine Or.inl ⟨Fin.append (fun k => z (Fin.castAdd _ k)) x, ⟨fun k => ?_, ?_⟩,
          appendMap_eq_of i _ z x hxz⟩
        · simpa using hz1 k
        · simpa using hx
      · rw [← hsR] at hz2
        obtain ⟨y, hy, hyz⟩ := hz2
        refine Or.inr ⟨Fin.append (fun k => z (Fin.castAdd _ k)) y, ⟨fun k => ?_, ?_⟩,
          appendMap_eq_of i _ z y hyz⟩
        · simpa using hz1 k
        · simpa using hy
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · refine ⟨fun k => ?_, ?_⟩
        · show D.OneAddM (appendMap i (jL X.m Y.m) w (Fin.castAdd (X.m + Y.m + 1) k))
          rw [appendMap_left]; exact hw.1 k
        · show (fun j => appendMap i (jL X.m Y.m) w (Fin.natAdd i j)) ∈ sumL X Y ∪ sumR X Y
          rw [appendMap_right]; left; rw [← hsL]; exact ⟨_, hw.2, rfl⟩
      · refine ⟨fun k => ?_, ?_⟩
        · show D.OneAddM (appendMap i (jR X.m Y.m) w (Fin.castAdd (X.m + Y.m + 1) k))
          rw [appendMap_left]; exact hw.1 k
        · show (fun j => appendMap i (jR X.m Y.m) w (Fin.natAdd i j)) ∈ sumL X Y ∪ sumR X Y
          rw [appendMap_right]; right; rw [← hsR]; exact ⟨_, hw.2, rfl⟩
  · rw [iUnion_two, vsum_carrier]; rfl
  · refine pairwise_two (Set.disjoint_left.mpr ?_)
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, e⟩
    have := congrArg (fun w : Fin (i + (X.m + Y.m + 1)) → M => fun j => w (Fin.natAdd i j)) e
    simp only [eL, eR, appendMap_right] at this
    exact jL_ne_jR _ _ this.symm
  · exact pairwise_two (jL_jR_disjoint _ _ _ _)
  · intro k; fin_cases k
    · exact piece_iso hS0 (liftOne hS i X).tkDef (tkFunV_appendMap i (jL_tk hS _ _))
        (jL_tk hS _ _) hinjL (jL_inj _ _).injOn
    · exact piece_iso hS0 (liftOne hS i Y).tkDef (tkFunV_appendMap i (jR_tk hS _ _))
        (jR_tk hS _ _) hinjR (jR_inj _ _).injOn

end TKVFModel

end PseudoExp.Section2
