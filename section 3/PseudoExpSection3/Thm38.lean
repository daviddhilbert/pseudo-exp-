module

public import PseudoExpSection3.Thm38GlueC

/-!
# Theorem 3.8

* `thm38Prop_succ`: the inductive step of the proof of Theorem 3.8. For a polydisc `𝔭` with `n + 1`
  coordinates not frozen, choose one, `i`, and let `𝔡` be its `rv`-disc and `𝔭'` the polydisc of
  the other coordinates. For every `a ∈ 𝔡`, the inductive hypothesis over `𝕊⟨a⟩` gives `R_a` on
  `𝔭'` (`fiber_chain`); one scheme `ρ` describes all of them (`exists_sch_global`); one special
  bijection `T_1` on `𝔡` makes the data of `ρ` constant on its polydiscs (`exists_T1`). Then `T_1`
  is lifted to `𝔭` (`lift_T1`) and `ρ` is glued over `T_1(𝔡)` (`glue_sch_valid`).
* `thm38Prop`: Theorem 3.8 for every `S`-definable `RV`-polydisc, with `R` the identity.
* `Hyp38.theorem_3_8`, `theorem_3_8`: **Theorem 3.8**.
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

/-- The two blocks of a splitting exchanged, with `ℓ` new coordinates added to the new first
block. -/
@[expose] def Decomp.swapPad {K₁ K₂ K : ℕ} (dc : Decomp K₁ K₂ K) (ℓ : ℕ) :
    Decomp (K₂ + ℓ) K₁ (K + ℓ) where
  e₁ := Fin.addCases (fun j => Fin.castAdd ℓ (dc.e₂ j)) (fun k => Fin.natAdd K k)
  e₂ := fun i => Fin.castAdd ℓ (dc.e₁ i)
  inj₁ := by
    intro p q h
    induction p using Fin.addCases with
    | left p =>
      induction q using Fin.addCases with
      | left q =>
        simp only [Fin.addCases_left] at h
        have := congrArg Fin.val h
        simp only [Fin.val_castAdd] at this
        rw [dc.inj₂ (Fin.ext this)]
      | right q =>
        have := congrArg Fin.val h
        simp only [Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd] at this
        have := (dc.e₂ p).isLt
        omega
    | right p =>
      induction q using Fin.addCases with
      | left q =>
        have := congrArg Fin.val h
        simp only [Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd] at this
        have := (dc.e₂ q).isLt
        omega
      | right q =>
        have := congrArg Fin.val h
        simp only [Fin.addCases_right, Fin.val_natAdd] at this
        exact Fin.ext (by simp only [Fin.val_natAdd]; omega)
  inj₂ := by
    intro i i' h
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd] at this
    exact dc.inj₁ (Fin.ext this)
  disj := by
    intro p i h
    induction p using Fin.addCases with
    | left p =>
      have := congrArg Fin.val h
      simp only [Fin.addCases_left, Fin.val_castAdd] at this
      exact dc.disj i p (Fin.ext this).symm
    | right p =>
      have := congrArg Fin.val h
      simp only [Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd] at this
      have := (dc.e₁ i).isLt
      omega
  cover := by
    intro q
    induction q using Fin.addCases with
    | left q =>
      rcases dc.cover q with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
      · exact Or.inl ⟨Fin.castAdd ℓ j, by simp⟩
    | right k => exact Or.inl ⟨Fin.natAdd K₂ k, by simp⟩

section swapPad

variable {K₁ K₂ K : ℕ} (dc : Decomp K₁ K₂ K) (ℓ : ℕ)

@[simp] theorem swapPad_e₁_natAdd (k : Fin ℓ) :
    (dc.swapPad ℓ).e₁ (Fin.natAdd K₂ k) = Fin.natAdd K k := by
  simp [Decomp.swapPad]

theorem padPt_comp_swapPad_e₁ {M : Type*} [Zero M] (z : Fin K → M) :
    padPt ℓ z ∘ (dc.swapPad ℓ).e₁ = padPt ℓ (z ∘ dc.e₂) := by
  funext q
  induction q using Fin.addCases with
  | left j => simp [Decomp.swapPad, padPt]
  | right k => simp [Decomp.swapPad, padPt]

theorem padPt_comp_swapPad_e₂ {M : Type*} [Zero M] (z : Fin K → M) :
    padPt ℓ z ∘ (dc.swapPad ℓ).e₂ = z ∘ dc.e₁ := by
  funext i
  simp [Decomp.swapPad, padPt]

end swapPad

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M}

open Classical

variable {S : Set M}

theorem padTo_prodSet_swap {K₁ K₂ K : ℕ} (dc : Decomp K₁ K₂ K) (ℓ : ℕ) (Y : Set (Fin K₂ → M))
    (X : Set (Fin K₁ → M)) :
    padTo ℓ (SignedValuedData.prodSet dc Y (fun _ => X)) =
      SignedValuedData.prodSet (dc.swapPad ℓ) X (fun _ => padTo ℓ Y) := by
  ext z
  constructor
  · rintro ⟨z', ⟨h₂, h₁⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [padPt_comp_swapPad_e₂]; exact h₁
    · rw [padPt_comp_swapPad_e₁]; exact ⟨_, h₂, rfl⟩
  · rintro ⟨h₂, y, hy, he⟩
    have h0 : ∀ k : Fin ℓ, z (Fin.natAdd K k) = 0 := by
      intro k
      have := congrFun he (Fin.natAdd K₂ k)
      simp only [Function.comp, swapPad_e₁_natAdd, padPt_natAdd] at this
      exact this.symm
    refine ⟨unpad ℓ z, ⟨?_, ?_⟩, padPt_unpad h0⟩
    · have : unpad ℓ z ∘ dc.e₂ = y := by
        funext j
        have := congrFun he (Fin.castAdd ℓ j)
        simp only [Function.comp, Decomp.swapPad, Fin.addCases_left, padPt_castAdd] at this
        exact this.symm
      rw [this]; exact hy
    · exact h₂

/-- The contraction `G(a, d, c)` of a scheme that works at `a` is `lg τ(a, y, c)` for any `y`
over `d`. -/
theorem Sch.FG_eq {N ℓ m : ℕ} {ρ : D.Sch S N ℓ} {P' : Set (Fin N → M)}
    {τ' : M → (Fin N → M) → (Fin m → M) → M} {w0 a : M} (hW : ρ.W P' τ' w0 (fun _ => a))
    {y : Fin N → M} (hy : y ∈ P') {c : Fin m → M} (hc : ∀ j, c j ∈ D.KΔ) :
    ρ.FG P' τ' (Fin.append (fun _ : Fin 1 => a)
      (Fin.append (D.lgv (D.chainFun (ρ.inst (fun _ => a)) (padPt ℓ y))) c)) =
      D.lg (τ' a y c) := by
  have hpa : Sch.pa (Fin.append (fun _ : Fin 1 => a)
      (Fin.append (D.lgv (D.chainFun (ρ.inst (fun _ => a)) (padPt ℓ y))) c)) = a := by
    simp
  have hpc1 : (fun j => Sch.pc (Fin.append (fun _ : Fin 1 => a)
      (Fin.append (D.lgv (D.chainFun (ρ.inst (fun _ => a)) (padPt ℓ y))) c)) (Fin.castAdd m j)) =
      D.lgv (D.chainFun (ρ.inst (fun _ => a)) (padPt ℓ y)) := by
    funext j; simp
  have hpc2 : (fun j => Sch.pc (Fin.append (fun _ : Fin 1 => a)
      (Fin.append (D.lgv (D.chainFun (ρ.inst (fun _ => a)) (padPt ℓ y))) c)) (Fin.natAdd (N + ℓ) j))
      = c := by
    funext j; simp
  have hmem : ∀ r, Sum.elim (Fin.append (fun _ : Fin 1 => a)
      (Fin.append (D.lgv (D.chainFun (ρ.inst (fun _ => a)) (padPt ℓ y))) c)) (fun _ : Unit => r) ∈
        ρ.RG P' τ' ↔ r = D.lg (τ' a y c) := by
    intro r
    simp only [Sch.RG, Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_inr]
    rw [hpa, hpc1, hpc2]
    constructor
    · rintro ⟨y'', hy'', hl, hr⟩
      rw [hr]
      exact hW.2.2.2 c hc y'' hy'' y hy hl
    · intro hr
      exact ⟨y, hy, rfl, hr⟩
  have hex : ∃! r, Sum.elim (Fin.append (fun _ : Fin 1 => a)
      (Fin.append (D.lgv (D.chainFun (ρ.inst (fun _ => a)) (padPt ℓ y))) c)) (fun _ : Unit => r) ∈
        ρ.RG P' τ' :=
    ⟨_, (hmem _).mpr rfl, fun r hr => (hmem r).mp hr⟩
  simp only [Sch.FG, hex, ↓reduceDIte]
  exact (hmem _).mp hex.exists.choose_spec

/-- **The inductive step of Theorem 3.8.** -/
theorem thm38Prop_succ {n : ℕ} (IH : D.Thm38Prop n) : D.Thm38Prop (n + 1) := by
  intro S H N w F hw hP hc m τ hτ
  by_cases hcn : nfCount F ≤ n
  · exact IH S H w F hw hP hcn τ hτ
  -- a coordinate that is not frozen
  have hexi : ∃ i, i ∉ F := by
    by_contra hall
    push Not at hall
    apply hcn
    have h0 : nfCount F = 0 := by
      rw [nfCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun j _ hj => hj (hall j)
    omega
  obtain ⟨i, hi⟩ := hexi
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by have := i.pos; omega⟩
  -- the polydisc of the other coordinates and the `rv`-disc of the coordinate `i`
  have hP' : D.TKDef S (D.rvPolydisc (w ∘ i.succAbove) (i.succAbove ⁻¹' F)) :=
    tkDef_rvPolydisc_succAbove i hi (hw i) hP
  have hP'pb : D.IsRVPullback (D.rvPolydisc (w ∘ i.succAbove) (i.succAbove ⁻¹' F)) :=
    isRVPullback_of_isRVPolydisc ⟨_, fun j => hw _, _, rfl⟩
  have hXdS : D.TKDef S {x : Fin 1 → M | D.lg (x 0) = w i} := tkDef_disc_coord i hi hw hP
  have hXd : ∀ x : Fin 1 → M, x ∈ {x : Fin 1 → M | D.lg (x 0) = w i} ↔ D.lg (x 0) = w i :=
    fun x => Iff.rfl
  have hXdpb : D.IsRVPullback {x : Fin 1 → M | D.lg (x 0) = w i} := isRVPullback_disc1 hXd
  -- the function on the fibers
  have hτ' : D.TKFun1 S fun v : (Fin 1 ⊕ Fin N') ⊕ Fin m → M =>
      (fun a y c => τ (Fin.insertNth i a y) c) (v (Sum.inl (Sum.inl 0))) (v ∘ Sum.inl ∘ Sum.inr)
        (v ∘ Sum.inr) := by
    have hmap : D.TKFunV S fun v : (Fin 1 ⊕ Fin N') ⊕ Fin m → M =>
        (Sum.elim (Fin.insertNth i (v (Sum.inl (Sum.inl 0))) (v ∘ Sum.inl ∘ Sum.inr))
          (v ∘ Sum.inr) : Fin (N' + 1) ⊕ Fin m → M) :=
      tkFunV_elim (tkFunV_insertNth i (tkFun1_var _) (tkFunV_comp_map _)) (tkFunV_comp_map _)
    exact TKFun1.comp_fun hmap hτ
  -- one scheme for all the fibers
  have hexρ : ∀ a, D.lg a = w i → ∃ ℓ, ∃ ρ : D.Sch S N' ℓ,
      ρ.W (D.rvPolydisc (w ∘ i.succAbove) (i.succAbove ⁻¹' F))
        (fun a y c => τ (Fin.insertNth i a y) c) (w i) (fun _ => a) := by
    intro a ha
    obtain ⟨ℓ, R, hAF, hRv, hRc⟩ := fiber_chain i IH H hi hw hP hc hτ a
    exact ⟨ℓ, Sch.exists_of_valid H hP' (τ' := fun a y c => τ (Fin.insertNth i a y) c) ha hAF
      hRv hRc⟩
  obtain ⟨ℓ, ρ, hρ⟩ := exists_sch_global H hP' hτ' hXdS hexρ
  -- `T_1` on the `rv`-disc of the coordinate `i`
  obtain ⟨ℓ₁, T₁, hAF₁, hT₁, hDE⟩ := Sch.exists_T1 H (hw i) hXdS hXd ρ hP'
    (τ' := fun a y c => τ (Fin.insertNth i a y) c) hτ'
  have hR₁ : D.Reach S {x : Fin 1 → M | D.lg (x 0) = w i}
      (D.chainFun T₁ '' padTo ℓ₁ {x : Fin 1 → M | D.lg (x 0) = w i})
      (D.chainFun T₁ ∘ padPt ℓ₁ ∘ id) := Reach.refl.step hAF₁ hT₁
  -- the parameter as a function on `U = T_1(𝔡)`
  obtain ⟨aU, haU, haUv⟩ := hR₁.locL hXdS hXdpb (locL_var (0 : Fin 1))
  have hUpb := hR₁.isRVPullback hXdpb
  have hUdef := hR₁.tkDef hXdS
  have hmemU : ∀ u ∈ D.chainFun T₁ '' padTo ℓ₁ {x : Fin 1 → M | D.lg (x 0) = w i},
      ∃ x : Fin 1 → M, D.lg (x 0) = w i ∧ u = D.chainFun T₁ (padPt ℓ₁ x) ∧ aU u = x 0 := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl, haUv x hx⟩
  have hW' : ∀ u ∈ D.chainFun T₁ '' padTo ℓ₁ {x : Fin 1 → M | D.lg (x 0) = w i},
      ρ.W (D.rvPolydisc (w ∘ i.succAbove) (i.succAbove ⁻¹' F))
        (fun a y c => τ (Fin.insertNth i a y) c) (w i) (fun _ => aU u) := by
    intro u hu
    obtain ⟨x, hx, -, hax⟩ := hmemU u hu
    rw [hax]
    exact hρ _ hx
  have hE' : ∀ u ∈ D.chainFun T₁ '' padTo ℓ₁ {x : Fin 1 → M | D.lg (x 0) = w i},
      ∀ u' ∈ D.chainFun T₁ '' padTo ℓ₁ {x : Fin 1 → M | D.lg (x 0) = w i},
      D.lgv u = D.lgv u' → ρ.DataEq (D.rvPolydisc (w ∘ i.succAbove) (i.succAbove ⁻¹' F))
        (fun a y c => τ (Fin.insertNth i a y) c) (aU u) (aU u') := by
    intro u hu u' hu' hl
    obtain ⟨x, hx, rfl, hax⟩ := hmemU u hu
    obtain ⟨x', hx', rfl, hax'⟩ := hmemU u' hu'
    rw [hax, hax']
    exact hDE x hx x' hx' hl
  -- first step: `T_1`, lifted to the polydisc
  obtain ⟨T₁', hAF₁', hT₁', himg₁, hpt₁⟩ := lift_T1 i hP'pb hP' hAF₁ hT₁
  have hpad := padTo_rvPolydisc_eq_prodSet (D := D) (ℓ₁ := ℓ₁) i hi hXd
  rw [← hpad] at hT₁' himg₁ hpt₁
  have hRA := (Reach.refl (D := D) (S := S) (X := D.rvPolydisc w F)).step hAF₁' hT₁'
  -- second step: the scheme, glued over `T_1(𝔡)`
  obtain ⟨hCv, -, hCpt⟩ := glue_sch_valid H.h34 ((dcOne N' ℓ₁ i).swapPad ℓ) hUpb hUdef haU ρ hW' hE'
  have hAFC : AppendForm ((ρ.fcs aU).map (·.glue ((dcOne N' ℓ₁ i).swapPad ℓ)
      (D.chainFun T₁ '' padTo ℓ₁ {x : Fin 1 → M | D.lg (x 0) = w i}))) := by
    refine ⟨by simp [ρ.length_fcs], fun k hk => ?_⟩
    simp only [List.getElem_map, ρ.getElem_fcs, FComp.glue, FamComp.toF]
    rw [ρ.slot_eq]
    exact swapPad_e₁_natAdd _ _ _
  have hY₁ : padTo ℓ (D.chainFun T₁' '' padTo ℓ₁ (D.rvPolydisc w F)) =
      prodSet ((dcOne N' ℓ₁ i).swapPad ℓ)
        (D.chainFun T₁ '' padTo ℓ₁ {x : Fin 1 → M | D.lg (x 0) = w i})
        (fun _ => padTo ℓ (D.rvPolydisc (w ∘ i.succAbove) (i.succAbove ⁻¹' F))) := by
    rw [himg₁]
    exact padTo_prodSet_swap _ _ _ _
  rw [← hY₁] at hCv hCpt
  refine ⟨_, _, _, hRA.step hAFC hCv, fun c hc x hx x' hx' hl => ?_⟩
  -- the two blocks of the image of a point
  have hblocks : ∀ x ∈ D.rvPolydisc w F,
      D.chainFun ((ρ.fcs aU).map (·.glue ((dcOne N' ℓ₁ i).swapPad ℓ)
          (D.chainFun T₁ '' padTo ℓ₁ {x : Fin 1 → M | D.lg (x 0) = w i})))
        (padPt ℓ (D.chainFun T₁' (padPt ℓ₁ x))) ∘ ((dcOne N' ℓ₁ i).swapPad ℓ).e₂ =
        D.chainFun T₁ (padPt ℓ₁ (fun _ => x i)) ∧
      D.chainFun ((ρ.fcs aU).map (·.glue ((dcOne N' ℓ₁ i).swapPad ℓ)
          (D.chainFun T₁ '' padTo ℓ₁ {x : Fin 1 → M | D.lg (x 0) = w i})))
        (padPt ℓ (D.chainFun T₁' (padPt ℓ₁ x))) ∘ ((dcOne N' ℓ₁ i).swapPad ℓ).e₁ =
        D.chainFun (ρ.inst (fun _ => x i)) (padPt ℓ (Fin.removeNth i x)) := by
    intro x hx
    have hxp : padPt ℓ₁ x ∈ padTo ℓ₁ (D.rvPolydisc w F) := ⟨x, hx, rfl⟩
    have hz : padPt ℓ (D.chainFun T₁' (padPt ℓ₁ x)) ∈
        padTo ℓ (D.chainFun T₁' '' padTo ℓ₁ (D.rvPolydisc w F)) := ⟨_, ⟨_, hxp, rfl⟩, rfl⟩
    obtain ⟨h₁, h₂⟩ := hCpt _ hz
    obtain ⟨g₁, g₂⟩ := hpt₁ _ hxp
    have e₂ : padPt ℓ (D.chainFun T₁' (padPt ℓ₁ x)) ∘ ((dcOne N' ℓ₁ i).swapPad ℓ).e₂ =
        D.chainFun T₁ (padPt ℓ₁ (fun _ => x i)) := by
      rw [padPt_comp_swapPad_e₂, g₁, padPt_comp_dcOne_e₁]
    have e₁ : padPt ℓ (D.chainFun T₁' (padPt ℓ₁ x)) ∘ ((dcOne N' ℓ₁ i).swapPad ℓ).e₁ =
        padPt ℓ (Fin.removeNth i x) := by
      rw [padPt_comp_swapPad_e₁, g₂, padPt_comp_dcOne_e₂]
    have hxXd : D.lg ((fun _ : Fin 1 => x i) 0) = w i :=
      ((mem_rvPolydisc_iff_removeNth i hi x).mp hx).1
    have hau : aU (D.chainFun T₁ (padPt ℓ₁ (fun _ => x i))) = x i := haUv _ hxXd
    refine ⟨h₂.trans e₂, ?_⟩
    rw [h₁, e₂, e₁, hau]
  have hl' : D.lgv (D.chainFun ((ρ.fcs aU).map (·.glue ((dcOne N' ℓ₁ i).swapPad ℓ)
        (D.chainFun T₁ '' padTo ℓ₁ {x : Fin 1 → M | D.lg (x 0) = w i})))
        (padPt ℓ (D.chainFun T₁' (padPt ℓ₁ x)))) =
      D.lgv (D.chainFun ((ρ.fcs aU).map (·.glue ((dcOne N' ℓ₁ i).swapPad ℓ)
        (D.chainFun T₁ '' padTo ℓ₁ {x : Fin 1 → M | D.lg (x 0) = w i})))
        (padPt ℓ (D.chainFun T₁' (padPt ℓ₁ x')))) := hl
  obtain ⟨hb₂, hb₁⟩ := hblocks x hx
  obtain ⟨hb₂', hb₁'⟩ := hblocks x' hx'
  obtain ⟨hl₁, hl₂⟩ := (lgv_eq_iff_decomp (D := D.toSignedValuedData)
    ((dcOne N' ℓ₁ i).swapPad ℓ)).mp hl'
  rw [hb₂, hb₂'] at hl₂
  rw [hb₁, hb₁'] at hl₁
  have hxXd : D.lg ((fun _ : Fin 1 => x i) 0) = w i :=
    ((mem_rvPolydisc_iff_removeNth i hi x).mp hx).1
  have hx'Xd : D.lg ((fun _ : Fin 1 => x' i) 0) = w i :=
    ((mem_rvPolydisc_iff_removeNth i hi x').mp hx').1
  have hE : ρ.DataEq (D.rvPolydisc (w ∘ i.succAbove) (i.succAbove ⁻¹' F))
      (fun a y c => τ (Fin.insertNth i a y) c) (x i) (x' i) := hDE _ hxXd _ hx'Xd hl₂
  have hy := ((mem_rvPolydisc_iff_removeNth i hi x).mp hx).2
  have hy' := ((mem_rvPolydisc_iff_removeNth i hi x').mp hx').2
  have hcK : ∀ j, D.lg (c j) = c j := fun j => D.toSignedValuedData.lg_of_mem_KΔ (hc j)
  have hFG := hE.e6 (D.lgv (D.chainFun (ρ.inst (fun _ => x i)) (padPt ℓ (Fin.removeNth i x)))) c
    (fun j => D.lg_lg _) hcK
  rw [Sch.FG_eq (hρ _ hxXd) hy hc, hl₁, Sch.FG_eq (hρ _ hx'Xd) hy' hc] at hFG
  have ex : ∀ x : Fin (N' + 1) → M, τ x c = τ (Fin.insertNth i (x i) (Fin.removeNth i x)) c :=
    fun x => by rw [Fin.insertNth_self_removeNth]
  rw [ex x, ex x']
  exact hFG

/-- **Theorem 3.8 for an `RV`-polydisc, with `R` the identity**, for any number of coordinates
that are not frozen. -/
theorem thm38Prop : ∀ n, D.Thm38Prop n
  | 0 => thm38Prop_zero
  | n + 1 => thm38Prop_succ (thm38Prop n)

/-- **Theorem 3.8.** Let `𝔭 ⊆ VF^N` be an `S`-definable `RV`-polydisc, `R` a special bijection on
`𝔭` valid over `S`, and `τ : VF^N × KΔ^m → VF` a function definable over `S`. Then there is a
special bijection `T` on `A = R(𝔭)`, in append form and valid over `S`, such that for every
`c ∈ KΔ^m` the function `τ(-, c) ∘ R⁻¹ ∘ T⁻¹` is `rv`-contractible. `T` does not depend on `c`. -/
theorem Hyp38.theorem_3_8 (H : D.Hyp38 S) {N : ℕ} {w : Fin N → M} (hw : ∀ j, w j ∈ D.KΔ)
    {F : Set (Fin N)} (h𝔭 : D.TKDef S (D.rvPolydisc w F)) {ℓ : ℕ} {R : List (SComp M (N + ℓ))}
    (hR : D.Valid S (padTo ℓ (D.rvPolydisc w F)) R) {m : ℕ}
    {τ : (Fin N → M) → (Fin m → M) → M}
    (hτ : D.TKFun1 S fun v : Fin (N + m) → M =>
      τ (fun i => v (Fin.castAdd m i)) (fun j => v (Fin.natAdd N j))) :
    ∃ (ℓ' : ℕ) (Tc : List (SComp M (N + ℓ + ℓ'))), AppendForm Tc ∧
      D.Valid S (padTo ℓ' (D.chainFun R '' padTo ℓ (D.rvPolydisc w F))) Tc ∧
      ∀ c : Fin m → M, (∀ j, c j ∈ D.KΔ) → ∀ z ∈ D.rvPolydisc w F, ∀ z' ∈ D.rvPolydisc w F,
        D.lgv (D.chainFun Tc (padPt ℓ' (D.chainFun R (padPt ℓ z)))) =
          D.lgv (D.chainFun Tc (padPt ℓ' (D.chainFun R (padPt ℓ z')))) →
        D.lg (τ z c) = D.lg (τ z' c) := by
  have hτ' : D.TKFun1 S fun v : Fin N ⊕ Fin m → M => τ (v ∘ Sum.inl) (v ∘ Sum.inr) := by
    have hmap : D.TKFunV S fun v : Fin N ⊕ Fin m → M =>
        (Fin.append (v ∘ Sum.inl) (v ∘ Sum.inr) : Fin (N + m) → M) := by
      refine tkFunV_of_coords fun q => ?_
      refine Fin.addCases (fun i => ?_) (fun j => ?_) q
      · exact (tkFun1_var (Sum.inl i)).congr fun v => by simp
      · exact (tkFun1_var (Sum.inr j)).congr fun v => by simp
    refine (TKFun1.comp_fun hmap hτ).congr fun v => ?_
    congr 1 <;> funext i <;> simp
  obtain ⟨K', Y, φ, hφ, hcon⟩ := thm38Prop (D := D) (nfCount F) S H w F hw h𝔭 le_rfl τ hτ'
  -- the inverse of `R`
  have hpX : D.TKDef S (padTo ℓ (D.rvPolydisc w F)) := tkDef_padTo h𝔭 ℓ
  have hXpb : D.IsRVPullback (D.rvPolydisc w F) := isRVPullback_of_isRVPolydisc ⟨w, hw, F, rfl⟩
  have hinv : ∀ j : Fin N, ∃ g : (Fin (N + ℓ) → M) → M, D.TKFun1 S g ∧
      ∀ z ∈ padTo ℓ (D.rvPolydisc w F), g (D.chainFun R z) = z (Fin.castAdd ℓ j) :=
    fun j => tkFun1_transport hpX hR.tkFunV_chainFun hR.geoValid.injOn (tkFun1_var _)
  choose g hg hgv using hinv
  -- the function `φ ∘ R⁻¹` on `A`, made `rv`-contractible (Lemma 3.4)
  have hG : D.TKFunV S fun a : Fin (N + ℓ) → M => φ (fun j => g j a) :=
    (tkFunV_of_coords hg).comp hφ.tkFunV
  have hA : D.TKDef S (D.chainFun R '' padTo ℓ (D.rvPolydisc w F)) :=
    TKFunV.image' hR.tkFunV_chainFun hpX
  have hApb : D.IsRVPullback (D.chainFun R '' padTo ℓ (D.rvPolydisc w F)) :=
    hR.geoValid.isRVPullback_image (isRVPullback_padTo hXpb ℓ)
  obtain ⟨K'', Z, ψ, hψ, hψc⟩ := H.h34.contractV hA hApb hG
  obtain ⟨ℓ', Tc, σ, hAF, hTc, hTcv⟩ := hψ.flatten
  refine ⟨ℓ', Tc, hAF, hTc, fun c hc z hz z' hz' hl => ?_⟩
  have ha : D.chainFun R (padPt ℓ z) ∈ D.chainFun R '' padTo ℓ (D.rvPolydisc w F) :=
    ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have ha' : D.chainFun R (padPt ℓ z') ∈ D.chainFun R '' padTo ℓ (D.rvPolydisc w F) :=
    ⟨_, ⟨z', hz', rfl⟩, rfl⟩
  rw [hTcv _ ha, hTcv _ ha', lgv_comp_equiv_iff] at hl
  have h1 := hψc _ ha _ ha' hl
  have hgz : ∀ z ∈ D.rvPolydisc w F, (fun j => g j (D.chainFun R (padPt ℓ z))) = z :=
    fun z hz => funext fun j => by rw [hgv j _ ⟨z, hz, rfl⟩]; simp
  rw [hgz z hz, hgz z' hz'] at h1
  exact hcon c hc z hz z' hz' h1

/-- **Theorem 3.8**, with its hypotheses stated one by one: the cited [Yin I, Corollary 5.6]
(`YinCor56`), the cited hypotheses of Section 2 under which quantifier elimination and
Corollary 2.15 are proved (`TConvexQE`, `ResidualStep`, `ValuationalStep`), the cited
`TermContinuity` (for statement (*) of Section 2); the base `S` closed under `L_TK` with `Γ(S)`
nontrivial; the model `κ`-saturated with `κ` greater than the cardinals of `S` and of the
function symbols of `L_TK`. -/
theorem theorem_3_8 (hYin : D.YinCor56) {Tconvex : (convexLanguage L).Theory}
    (hTc : TConvexQE hT Tconvex) (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    (hcont : TermContinuity hT) (hS : TKClosed D S) (hSΓ : ∃ s ∈ S, s ≠ 0 ∧ |D.vv s| ≠ 1)
    {κ : Cardinal.{u}} (hsat : letI := D.toLTKStructure; SaturatedExtension.IsSat (L := LTK L) M κ)
    (hSκ : Cardinal.mk S < κ) (hLκ : Cardinal.mk (Σ i, (LTK L).Functions i) < κ)
    {N : ℕ} {w : Fin N → M} (hw : ∀ j, w j ∈ D.KΔ)
    {F : Set (Fin N)} (h𝔭 : D.TKDef S (D.rvPolydisc w F)) {ℓ : ℕ} {R : List (SComp M (N + ℓ))}
    (hR : D.Valid S (padTo ℓ (D.rvPolydisc w F)) R) {m : ℕ}
    {τ : (Fin N → M) → (Fin m → M) → M}
    (hτ : D.TKFun1 S fun v : Fin (N + m) → M =>
      τ (fun i => v (Fin.castAdd m i)) (fun j => v (Fin.natAdd N j))) :
    ∃ (ℓ' : ℕ) (Tc : List (SComp M (N + ℓ + ℓ'))), AppendForm Tc ∧
      D.Valid S (padTo ℓ' (D.chainFun R '' padTo ℓ (D.rvPolydisc w F))) Tc ∧
      ∀ c : Fin m → M, (∀ j, c j ∈ D.KΔ) → ∀ z ∈ D.rvPolydisc w F, ∀ z' ∈ D.rvPolydisc w F,
        D.lgv (D.chainFun Tc (padPt ℓ' (D.chainFun R (padPt ℓ z)))) =
          D.lgv (D.chainFun Tc (padPt ℓ' (D.chainFun R (padPt ℓ z')))) →
        D.lg (τ z c) = D.lg (τ z' c) :=
  Hyp38.theorem_3_8 ⟨⟨hYin, ⟨Tconvex, hTc⟩, hres, hval, hS, hSΓ, ⟨κ, hsat, hSκ⟩⟩, hcont,
    ⟨κ, hsat, hSκ, hLκ⟩⟩ hw h𝔭 hR hτ

end TKVFModel

end PseudoExp.Section2
