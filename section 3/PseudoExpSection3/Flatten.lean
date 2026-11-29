module

public import PseudoExpSection3.Reach

/-!
# Successive special bijections form one special bijection

A sequence of special bijections, each on the image of the previous ones with fresh slots
(`Reach`), is one special bijection in append form on the starting set with all the slots
appended at once (`Reach.flatten`). The two only differ by a permutation of the coordinates.

This is the last sentence of the proof of Lemma 3.4: the local special bijections, run round after
round, "form one special bijection".
-/

public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 Calc

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

/-! ### Padding and relabelling -/

theorem padPt_zero {M : Type*} [Zero M] {K : ℕ} (a : Fin K → M) : padPt 0 a = a := by
  funext i
  exact Fin.append_left a 0 i

theorem padPt_add {M : Type*} [Zero M] {K : ℕ} (ℓ₁ ℓ : ℕ) (a : Fin K → M) :
    padPt (ℓ₁ + ℓ) a ∘ finCongr (Nat.add_assoc K ℓ₁ ℓ) = padPt ℓ (padPt ℓ₁ a) := by
  funext q
  induction q using Fin.addCases with
  | left q' =>
    induction q' using Fin.addCases with
    | left i =>
      have e : finCongr (Nat.add_assoc K ℓ₁ ℓ) (Fin.castAdd ℓ (Fin.castAdd ℓ₁ i)) =
          Fin.castAdd (ℓ₁ + ℓ) i := Fin.ext rfl
      simp only [Function.comp_apply, e]
      simp [padPt]
    | right k =>
      have e : finCongr (Nat.add_assoc K ℓ₁ ℓ) (Fin.castAdd ℓ (Fin.natAdd K k)) =
          Fin.natAdd K (Fin.castAdd ℓ k) := Fin.ext rfl
      simp only [Function.comp_apply, e]
      simp [padPt]
  | right k =>
    have e : finCongr (Nat.add_assoc K ℓ₁ ℓ) (Fin.natAdd (K + ℓ₁) k) =
        Fin.natAdd K (Fin.natAdd ℓ₁ k) := Fin.ext (by simp [Nat.add_assoc])
    simp only [Function.comp_apply, e]
    simp [padPt]

/-- The permutation `σ₁` of the first block, extended by the identity on `ℓ` new slots. -/
@[expose] def extEquiv {K ℓ₁ K₁ : ℕ} (σ₁ : Fin (K + ℓ₁) ≃ Fin K₁) (ℓ : ℕ) :
    Fin (K + ℓ₁ + ℓ) ≃ Fin (K₁ + ℓ) :=
  finSumFinEquiv.symm.trans ((σ₁.sumCongr (_root_.Equiv.refl (Fin ℓ))).trans finSumFinEquiv)

theorem extEquiv_castAdd {K ℓ₁ K₁ : ℕ} (σ₁ : Fin (K + ℓ₁) ≃ Fin K₁) (ℓ : ℕ) (i : Fin (K + ℓ₁)) :
    extEquiv σ₁ ℓ (Fin.castAdd ℓ i) = Fin.castAdd ℓ (σ₁ i) := by
  simp [extEquiv]

theorem extEquiv_natAdd {K ℓ₁ K₁ : ℕ} (σ₁ : Fin (K + ℓ₁) ≃ Fin K₁) (ℓ : ℕ) (k : Fin ℓ) :
    extEquiv σ₁ ℓ (Fin.natAdd (K + ℓ₁) k) = Fin.natAdd K₁ k := by
  simp [extEquiv]

theorem extEquiv_symm_natAdd {K ℓ₁ K₁ : ℕ} (σ₁ : Fin (K + ℓ₁) ≃ Fin K₁) (ℓ : ℕ) (k : Fin ℓ) :
    (extEquiv σ₁ ℓ).symm (Fin.natAdd K₁ k) = Fin.natAdd (K + ℓ₁) k := by
  rw [_root_.Equiv.symm_apply_eq, extEquiv_natAdd]

theorem padPt_comp_extEquiv {M : Type*} [Zero M] {K ℓ₁ K₁ : ℕ} (σ₁ : Fin (K + ℓ₁) ≃ Fin K₁)
    (ℓ : ℕ) (y : Fin K₁ → M) : padPt ℓ y ∘ extEquiv σ₁ ℓ = padPt ℓ (y ∘ σ₁) := by
  funext q
  refine Fin.addCases (fun i => ?_) (fun k => ?_) q
  · simp [extEquiv_castAdd, padPt]
  · simp [extEquiv_natAdd, padPt]

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] {D : SignedValuedData M}

/-- Sets that correspond under a permutation of the coordinates. -/
theorem corresp_of_equiv {N₀ N : ℕ} (σ : Fin N₀ ≃ Fin N) {X' : Set (Fin N → M)}
    {Y' : Set (Fin N₀ → M)} (hX' : ∀ z ∈ X', z ∘ σ ∈ Y') (hY' : ∀ y ∈ Y', y ∘ σ.symm ∈ X') :
    D.Corresp σ X' Y' where
  inj := σ.injective
  maps := hX'
  onto y hy := ⟨y ∘ σ.symm, hY' y hy, by funext i; simp⟩
  extra_kΔ _ _ q hq := absurd ⟨σ.symm q, by simp⟩ hq
  extra_det _ _ _ _ _ q hq := absurd ⟨σ.symm q, by simp⟩ hq

end SignedValuedData

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M}

open Classical

/-- **Successive special bijections form one special bijection.** If `Z` is reached from `A` by
successive special bijections with composite `φ`, there is one special bijection `T` in append
form, valid over `S` on `A` with all the slots appended, that agrees with `φ` up to a permutation
`σ` of the coordinates. -/
theorem Reach.flatten {S : Set M} {K K' : ℕ} {A : Set (Fin K → M)} {Z : Set (Fin K' → M)}
    {φ : (Fin K → M) → (Fin K' → M)} (h : D.Reach S A Z φ) :
    ∃ (ℓ : ℕ) (T : List (SComp M (K + ℓ))) (σ : Fin (K + ℓ) ≃ Fin K'), AppendForm T ∧
      D.Valid S (padTo ℓ A) T ∧ ∀ a ∈ A, D.chainFun T (padPt ℓ a) = φ a ∘ σ := by
  induction h with
  | refl =>
    refine ⟨0, [], _root_.Equiv.refl _, ⟨rfl, fun k hk => absurd hk (by simp)⟩, trivial,
      fun a _ => ?_⟩
    rw [chainFun_nil, padPt_zero]
    rfl
  | @step K₁ Y φ₁ ℓ cs hR hAF hcs ih =>
    obtain ⟨ℓ₁, T₁, σ₁, ⟨hlen₁, hslot₁⟩, hT₁, hT₁v⟩ := ih
    obtain ⟨hlen, hslot⟩ := hAF
    -- the image of the first chain
    have hYW : ∀ y ∈ Y, y ∘ σ₁ ∈ D.chainFun T₁ '' padTo ℓ₁ A := by
      intro y hy
      rw [hR.image] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      exact ⟨padPt ℓ₁ a, ⟨a, ha, rfl⟩, hT₁v a ha⟩
    have hWY : ∀ w ∈ D.chainFun T₁ '' padTo ℓ₁ A, w ∘ σ₁.symm ∈ Y := by
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      rw [hT₁v a ha]
      have : (φ₁ a ∘ σ₁) ∘ σ₁.symm = φ₁ a := by funext i; simp
      rw [this]
      exact hR.mem ha
    -- step 1: lift the first chain by `ℓ` slots
    obtain ⟨hT₁', hT₁'v⟩ := valid_liftPad (D := D) hT₁ ℓ
    have himage₁ : D.chainFun (T₁.map (liftComp (Fin.castAdd ℓ))) '' padTo ℓ (padTo ℓ₁ A) =
        padTo ℓ (D.chainFun T₁ '' padTo ℓ₁ A) := by
      ext z
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        rw [hT₁'v x hx]
        exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨padPt ℓ x, ⟨x, hx, rfl⟩, hT₁'v x hx⟩
    -- step 2: relabel the second chain along the permutation `σ₁`
    have hcorr : D.Corresp (extEquiv σ₁ ℓ).symm (padTo ℓ (D.chainFun T₁ '' padTo ℓ₁ A))
        (padTo ℓ Y) := by
      refine corresp_of_equiv (extEquiv σ₁ ℓ).symm ?_ ?_
      · rintro _ ⟨w, hw, rfl⟩
        refine ⟨w ∘ σ₁.symm, hWY w hw, ?_⟩
        have h1 := padPt_comp_extEquiv σ₁ ℓ (w ∘ σ₁.symm)
        have h2 : (w ∘ σ₁.symm) ∘ σ₁ = w := by funext i; simp
        rw [h2] at h1
        rw [← h1]
        funext q
        simp
      · rintro _ ⟨y, hy, rfl⟩
        refine ⟨y ∘ σ₁, hYW y hy, ?_⟩
        rw [_root_.Equiv.symm_symm]
        exact (padPt_comp_extEquiv σ₁ ℓ y).symm
    obtain ⟨hcs', hcs'v⟩ := Corresp.valid_liftChain hcorr hcs
    -- the two chains together, on `A` with `ℓ₁` and then `ℓ` slots
    have hT₂ : D.Valid S (padTo ℓ (padTo ℓ₁ A))
        (T₁.map (liftComp (Fin.castAdd ℓ)) ++ cs.map (liftComp (extEquiv σ₁ ℓ).symm)) := by
      rw [valid_append, himage₁]
      exact ⟨hT₁', hcs'⟩
    -- step 3: relabel along `K + ℓ₁ + ℓ = K + (ℓ₁ + ℓ)`
    have hcorr₃ : D.Corresp (finCongr (Nat.add_assoc K ℓ₁ ℓ)) (padTo (ℓ₁ + ℓ) A)
        (padTo ℓ (padTo ℓ₁ A)) := by
      refine corresp_of_equiv (finCongr (Nat.add_assoc K ℓ₁ ℓ)) ?_ ?_
      · rintro _ ⟨a, ha, rfl⟩
        exact ⟨padPt ℓ₁ a, ⟨a, ha, rfl⟩, (padPt_add ℓ₁ ℓ a).symm⟩
      · rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        refine ⟨a, ha, ?_⟩
        rw [← padPt_add ℓ₁ ℓ a]
        funext q
        simp
    obtain ⟨hT, hTv⟩ := Corresp.valid_liftChain hcorr₃ hT₂
    refine ⟨ℓ₁ + ℓ, _, (finCongr (Nat.add_assoc K ℓ₁ ℓ)).symm.trans (extEquiv σ₁ ℓ), ?_, hT,
      fun a ha => ?_⟩
    · -- append form
      have hlenT : ((T₁.map (liftComp (Fin.castAdd ℓ)) ++
          cs.map (liftComp (extEquiv σ₁ ℓ).symm)).map
            (liftComp (finCongr (Nat.add_assoc K ℓ₁ ℓ)))).length = ℓ₁ + ℓ := by
        simp [hlen₁, hlen]
      refine ⟨hlenT, fun k hk => ?_⟩
      have hk' : k < ℓ₁ + ℓ := hlenT ▸ hk
      simp only [List.getElem_map]
      by_cases hk₁ : k < ℓ₁
      · rw [List.getElem_append_left (by simpa [hlen₁] using hk₁)]
        simp only [List.getElem_map, liftComp, hslot₁ k (by omega)]
        exact Fin.ext rfl
      · rw [List.getElem_append_right (by simp [hlen₁]; omega)]
        simp only [List.getElem_map, liftComp, List.length_map, hlen₁]
        rw [hslot (k - ℓ₁) (by omega), extEquiv_symm_natAdd]
        apply Fin.ext
        simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd]
        omega
    · -- the composite
      have h3 := hTv (padPt (ℓ₁ + ℓ) a) ⟨a, ha, rfl⟩
      rw [padPt_add, chainFun_append, hT₁'v _ ⟨a, ha, rfl⟩, hT₁v a ha] at h3
      have h2 := hcs'v (padPt ℓ (φ₁ a ∘ σ₁)) ⟨_, hYW _ (hR.mem ha), rfl⟩
      have hpad2 : padPt ℓ (φ₁ a ∘ σ₁) ∘ (extEquiv σ₁ ℓ).symm = padPt ℓ (φ₁ a) := by
        rw [← padPt_comp_extEquiv σ₁ ℓ (φ₁ a)]
        funext q
        simp
      rw [hpad2] at h2
      funext q
      have e1 := congrFun h3 ((finCongr (Nat.add_assoc K ℓ₁ ℓ)).symm q)
      have e2 := congrFun h2 (extEquiv σ₁ ℓ ((finCongr (Nat.add_assoc K ℓ₁ ℓ)).symm q))
      simp only [Function.comp_apply, _root_.Equiv.apply_symm_apply,
        _root_.Equiv.symm_apply_apply] at e1 e2
      simp only [Function.comp_apply, _root_.Equiv.trans_apply]
      rw [e1, ← e2]

end TKVFModel

end PseudoExp.Section2
