module

public import PseudoExpSection3.Thm38Lift

/-!
# Theorem 3.8: lifting `T_1` to the polydisc

* `glue_const_valid`: a special bijection valid on `X`, glued over `Y` as a constant family, is a
  special bijection valid on the product `Y × X`, acting on the first block only.
* `dcOne N ℓ₁ i`: the coordinates of `VF^(N+1) × {0}^ℓ₁` split into the coordinate `i` with the
  `ℓ₁` slots, and the other coordinates.
* `padTo_rvPolydisc_eq_prodSet`: the padded polydisc is the product of the padded `rv`-disc of the
  coordinate `i` and the polydisc of the other coordinates.
* `lift_T1`: the special bijection `T_1` on the `rv`-disc of the coordinate `i`, lifted to the
  polydisc, in append form.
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

/-- The splitting of `VF^(N+1) × {0}^ℓ₁` into the coordinate `i` followed by the `ℓ₁` slots, and
the other coordinates. -/
@[expose] def dcOne (N ℓ₁ : ℕ) (i : Fin (N + 1)) : Decomp (1 + ℓ₁) N ((N + 1) + ℓ₁) where
  e₁ := Fin.addCases (fun _ => Fin.castAdd ℓ₁ i) (fun k => Fin.natAdd (N + 1) k)
  e₂ := fun j => Fin.castAdd ℓ₁ (i.succAbove j)
  inj₁ := by
    intro p q h
    have hi := i.isLt
    induction p using Fin.addCases with
    | left p =>
      induction q using Fin.addCases with
      | left q => rw [Fin.fin_one_eq_zero p, Fin.fin_one_eq_zero q]
      | right q =>
        have := congrArg Fin.val h
        simp only [Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd] at this
        omega
    | right p =>
      induction q using Fin.addCases with
      | left q =>
        have := congrArg Fin.val h
        simp only [Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd] at this
        omega
      | right q =>
        have := congrArg Fin.val h
        simp only [Fin.addCases_right, Fin.val_natAdd] at this
        exact Fin.ext (by simp only [Fin.val_natAdd]; omega)
  inj₂ := by
    intro j j' h
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd] at this
    exact Fin.succAbove_right_injective (Fin.ext this)
  disj := by
    intro p j h
    have hi := i.isLt
    induction p using Fin.addCases with
    | left p =>
      have := congrArg Fin.val h
      simp only [Fin.addCases_left, Fin.val_castAdd] at this
      exact i.succAbove_ne j (Fin.ext this).symm
    | right p =>
      have := congrArg Fin.val h
      simp only [Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd] at this
      have := (i.succAbove j).isLt
      omega
  cover := by
    intro q
    induction q using Fin.addCases with
    | left q =>
      by_cases hq : q = i
      · subst hq
        exact Or.inl ⟨Fin.castAdd ℓ₁ 0, by simp⟩
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hq
        exact Or.inr ⟨j, rfl⟩
    | right k => exact Or.inl ⟨Fin.natAdd 1 k, by simp⟩

section dcOne

variable {N ℓ₁ : ℕ} (i : Fin (N + 1))

@[simp] theorem dcOne_e₁_castAdd (p : Fin 1) :
    (dcOne N ℓ₁ i).e₁ (Fin.castAdd ℓ₁ p) = Fin.castAdd ℓ₁ i := by
  simp [dcOne]

@[simp] theorem dcOne_e₁_natAdd (k : Fin ℓ₁) :
    (dcOne N ℓ₁ i).e₁ (Fin.natAdd 1 k) = Fin.natAdd (N + 1) k := by
  simp [dcOne]

@[simp] theorem dcOne_e₂ (j : Fin N) :
    (dcOne N ℓ₁ i).e₂ j = Fin.castAdd ℓ₁ (i.succAbove j) := rfl

theorem padPt_comp_dcOne_e₁ {M : Type*} [Zero M] (x : Fin (N + 1) → M) :
    padPt ℓ₁ x ∘ (dcOne N ℓ₁ i).e₁ = padPt ℓ₁ (fun _ : Fin 1 => x i) := by
  funext q
  induction q using Fin.addCases with
  | left p => simp [padPt]
  | right k => simp [padPt]

theorem padPt_comp_dcOne_e₂ {M : Type*} [Zero M] (x : Fin (N + 1) → M) :
    padPt ℓ₁ x ∘ (dcOne N ℓ₁ i).e₂ = Fin.removeNth i x := by
  funext j
  simp [padPt, Fin.removeNth]

end dcOne

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M}

open Classical

variable {S : Set M} {K₁ K₂ K : ℕ}

theorem Valid.slot_ne' {K : ℕ} :
    ∀ {X : Set (Fin K → M)} {cs : List (SComp M K)}, D.Valid S X cs → ∀ c ∈ cs, c.slot ≠ c.coord
  | _, [], _, _, hc => absurd hc List.not_mem_nil
  | _, _ :: _, ⟨hc', hcs⟩, c, hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hc'.slot_ne
    · exact Valid.slot_ne' hcs c hc

theorem Valid.defs {K : ℕ} :
    ∀ {X : Set (Fin K → M)} {cs : List (SComp M K)}, D.Valid S X cs → ∀ c ∈ cs,
      D.TKDef S c.locus ∧ D.TKDef S {w : Fin (K + 1) → M | w (Fin.last K) = c.focus (Fin.init w)}
  | _, [], _, _, hc => absurd hc List.not_mem_nil
  | _, _ :: _, ⟨hc', hcs⟩, c, hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨hc'.def_locus, hc'.def_focus⟩
    · exact Valid.defs hcs c hc

/-- **A special bijection glued as a constant family.** -/
theorem glue_const_valid (dc : Decomp K₁ K₂ K) {Y : Set (Fin K₂ → M)} (hY : D.IsRVPullback Y)
    (hYdef : D.TKDef S Y) {X : Set (Fin K₁ → M)} {cs : List (SComp M K₁)} (hcs : D.Valid S X cs) :
    D.Valid S (prodSet dc Y (fun _ => X)) ((cs.pmap constF hcs.slot_ne').map (·.glue dc Y)) ∧
    D.chainFun ((cs.pmap constF hcs.slot_ne').map (·.glue dc Y)) '' prodSet dc Y (fun _ => X) =
      prodSet dc Y (fun _ => D.chainFun cs '' X) ∧
    ∀ z ∈ prodSet dc Y (fun _ => X),
      D.chainFun ((cs.pmap constF hcs.slot_ne').map (·.glue dc Y)) z ∘ dc.e₁ =
          D.chainFun cs (z ∘ dc.e₁) ∧
        D.chainFun ((cs.pmap constF hcs.slot_ne').map (·.glue dc Y)) z ∘ dc.e₂ = z ∘ dc.e₂ := by
  have hgeo := hcs.geoValid
  have hfib : ∀ y ∈ Y, D.GeoValid ((fun _ => X) y) ((cs.pmap constF hcs.slot_ne').map (·.inst y)) :=
    fun y _ => by rw [map_inst_pmap_constF]; exact hgeo
  have hU := unifChain_const (D := D) (Y := Y) cs hcs.slot_ne' X hgeo
  refine ⟨?_, ?_, fun z hz => ?_⟩
  · refine glue_valid dc hY hYdef _ _ hfib hU (fun fc hfc => ?_)
      (locDefChain_const dc hY cs hcs.slot_ne' X hcs)
    obtain ⟨c, hc, rfl⟩ := List.mem_pmap.mp hfc
    obtain ⟨hl, hf⟩ := hcs.defs c hc
    exact ⟨(hl.preimage_comp Sum.inl).congr rfl,
      TKFun1.comp_fun (tkFunV_comp_map Sum.inl) (tkFun1_of_graph hf)⟩
  · rw [image_glue_chain]
    congr 1
    funext y
    rw [map_inst_pmap_constF]
  · obtain ⟨h₁, h₂⟩ := (glue_geoValid dc hY _ _ hfib hU).2 z hz
    rw [map_inst_pmap_constF] at h₁
    exact ⟨h₁, h₂⟩

/-! ### The polydisc as a product -/

section Polydisc

variable {N ℓ₁ : ℕ} (i : Fin (N + 1)) {w : Fin (N + 1) → M} {F : Set (Fin (N + 1))}

theorem padTo_rvPolydisc_eq_prodSet (hi : i ∉ F) {Xd : Set (Fin 1 → M)}
    (hXd : ∀ x, x ∈ Xd ↔ D.lg (x 0) = w i) :
    padTo ℓ₁ (D.rvPolydisc w F) =
      prodSet (dcOne N ℓ₁ i) (D.rvPolydisc (w ∘ i.succAbove) (i.succAbove ⁻¹' F))
        (fun _ => padTo ℓ₁ Xd) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hxi, hxr⟩ := (mem_rvPolydisc_iff_removeNth i hi x).mp hx
    refine ⟨?_, ?_⟩
    · rw [padPt_comp_dcOne_e₂]; exact hxr
    · rw [padPt_comp_dcOne_e₁]; exact ⟨_, (hXd _).mpr hxi, rfl⟩
  · rintro ⟨h₂, x₁, hx₁, he⟩
    have h0 : ∀ k : Fin ℓ₁, z (Fin.natAdd (N + 1) k) = 0 := by
      intro k
      have := congrFun he (Fin.natAdd 1 k)
      simp only [Function.comp, dcOne_e₁_natAdd, padPt_natAdd] at this
      exact this.symm
    refine ⟨unpad ℓ₁ z, ?_, padPt_unpad h0⟩
    refine (mem_rvPolydisc_iff_removeNth i hi _).mpr ⟨?_, ?_⟩
    · have := congrFun he (Fin.castAdd ℓ₁ 0)
      simp only [Function.comp, dcOne_e₁_castAdd, padPt_castAdd] at this
      rw [show unpad ℓ₁ z i = z (Fin.castAdd ℓ₁ i) from rfl, ← this]
      exact (hXd _).mp hx₁
    · exact h₂

end Polydisc

/-- **`T_1`, lifted to the polydisc.** -/
theorem lift_T1 {N ℓ₁ : ℕ} (i : Fin (N + 1)) {P' : Set (Fin N → M)} (hP'pb : D.IsRVPullback P')
    (hP' : D.TKDef S P') {Xd : Set (Fin 1 → M)} {T₁ : List (SComp M (1 + ℓ₁))}
    (hAF : AppendForm T₁) (hT : D.Valid S (padTo ℓ₁ Xd) T₁) :
    ∃ T₁' : List (SComp M ((N + 1) + ℓ₁)), AppendForm T₁' ∧
      D.Valid S (prodSet (dcOne N ℓ₁ i) P' (fun _ => padTo ℓ₁ Xd)) T₁' ∧
      D.chainFun T₁' '' prodSet (dcOne N ℓ₁ i) P' (fun _ => padTo ℓ₁ Xd) =
        prodSet (dcOne N ℓ₁ i) P' (fun _ => D.chainFun T₁ '' padTo ℓ₁ Xd) ∧
      ∀ z ∈ prodSet (dcOne N ℓ₁ i) P' (fun _ => padTo ℓ₁ Xd),
        D.chainFun T₁' z ∘ (dcOne N ℓ₁ i).e₁ = D.chainFun T₁ (z ∘ (dcOne N ℓ₁ i).e₁) ∧
        D.chainFun T₁' z ∘ (dcOne N ℓ₁ i).e₂ = z ∘ (dcOne N ℓ₁ i).e₂ := by
  obtain ⟨hv, himg, hpt⟩ := glue_const_valid (dcOne N ℓ₁ i) hP'pb hP' hT
  refine ⟨_, ?_, hv, himg, hpt⟩
  obtain ⟨hlen, hslot⟩ := hAF
  refine ⟨by simp [hlen], fun k hk => ?_⟩
  have hk' : k < T₁.length := by simpa using hk
  simp only [List.getElem_map, List.getElem_pmap, FComp.glue, constF]
  rw [hslot k hk']
  simp only [dcOne_e₁_natAdd]

end TKVFModel

end PseudoExp.Section2
