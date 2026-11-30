module

public import PseudoExpSection4.ContrClass

/-!
# Fubini for graded sets in `KΔ`

* `Hyp4K.cls_image_eq`: two definable parametrizations of sets in `K` that identify the same
  parameters give sets with the same class.
* `Hyp4K.τG_fubini`: two sets in `KΔ^{p+q}`, `KΔ^{p+q'}` (flags among the last coordinates) whose
  fibers over every `u ∈ KΔ^p` have the same class in `𝒪 ⌞ 𝒪` have the same class. This is the
  Fubini lemma `Hyp4K.toDE2_fubini`, read on the codes of the points.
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

/-- **Two definable parametrizations identifying the same parameters give sets with the same
class.** -/
theorem Hyp4K.cls_image_eq (H : D.Hyp4K S) {a b b' : ℕ} {P : Set (Fin a → M)}
    (hP : D.TKDef S P) {φ : (Fin a → M) → (Fin b → M)} {ψ : (Fin a → M) → (Fin b' → M)}
    (hφ : D.TKFunV S φ) (hψ : D.TKFunV S ψ) (hφK : ∀ x ∈ P, ∀ j, φ x j ∈ D.K)
    (hψK : ∀ x ∈ P, ∀ j, ψ x j ∈ D.K)
    (hinj : ∀ x ∈ P, ∀ x' ∈ P, φ x = φ x' ↔ ψ x = ψ x') :
    H.vdd.cls (D.toK (φ '' P)) = H.vdd.cls (D.toK (ψ '' P)) := by
  let G : Set (Fin (b + b') → M) := (fun x => Fin.append (φ x) (ψ x)) '' P
  have hGdef : D.TKDef S G := by
    let _ := D.toLTKStructure
    refine FirstOrder.Language.Calc.DefFun.image ?_ hP
    refine tkFunV_of_coords fun j => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]; exact hφ.coord j
    · simp only [Fin.append_right]; exact hψ.coord j
  have hGK : ∀ z ∈ G, ∀ j, z j ∈ D.K := by
    rintro _ ⟨x, hx, rfl⟩ j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]; exact hφK x hx j
    · simp only [Fin.append_right]; exact hψK x hx j
  have hA : D.TKDef S (φ '' P) := by
    let _ := D.toLTKStructure; exact FirstOrder.Language.Calc.DefFun.image hφ hP
  have hB : D.TKDef S (ψ '' P) := by
    let _ := D.toLTKStructure; exact FirstOrder.Language.Calc.DefFun.image hψ hP
  have h1 : Set.BijOn (fun z : Fin (b + b') → M => z ∘ Fin.castAdd b') G (φ '' P) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, by funext j; exact (Fin.append_left _ _ j).symm⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ e
      have e' : φ x = φ x' := by funext j; have := congrFun e j; simpa using this
      show Fin.append _ _ = Fin.append _ _
      rw [e', (hinj x hx x' hx').mp e']
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, by funext j; exact Fin.append_left _ _ j⟩
  have h2 : Set.BijOn (fun z : Fin (b + b') → M => z ∘ Fin.natAdd b) G (ψ '' P) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, by funext j; exact (Fin.append_right _ _ j).symm⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ e
      have e' : ψ x = ψ x' := by funext j; have := congrFun e j; simpa using this
      show Fin.append _ _ = Fin.append _ _
      rw [e', (hinj x hx x' hx').mpr e']
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, by funext j; exact Fin.append_right _ _ j⟩
  rw [← H.cls_eq_of_bijOn hGdef hA hGK (by rintro _ ⟨x, hx, rfl⟩ j; exact hφK x hx j) _
    (tkFunV_comp_map _) h1,
    ← H.cls_eq_of_bijOn hGdef hB hGK (by rintro _ ⟨x, hx, rfl⟩ j; exact hψK x hx j) _
    (tkFunV_comp_map _) h2]

/-- The code of a point of `KΔ^N` determines the point. -/
theorem codeF_univ_inj_KΔ {N : ℕ} {x x' : Fin N → M} (hx : ∀ j, x j ∈ D.KΔ)
    (hx' : ∀ j, x' j ∈ D.KΔ) (h : codeF D Finset.univ x = codeF D Finset.univ x') : x = x' := by
  have := (codeF_inj h).2
  funext j
  have h1 := congrFun this j
  simp only [lgv] at h1
  rwa [D.lg_of_mem_KΔ (hx j), D.lg_of_mem_KΔ (hx' j)] at h1

/-- The graded class of a set in `KΔ`, through the codes. -/
theorem τG_KΔ (H : D.Hyp4K S) {N B : ℕ} (hB : N ≤ B) {Fl : Finset (Fin N)}
    {Z : Set (Fin N → M)} (hZ : ∀ z ∈ Z, ∀ j, z j ∈ D.KΔ) :
    τG H.vdd Fl Z = toDE2 (∑ d ∈ Finset.range (B + 1),
      C (H.vdd.cls (D.toK (codeF D Finset.univ '' gpart Fl Z d))) * X ^ d) := by
  rw [τG_eq_sum H hB, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [gclsR_KΔ H (fun z hz => hZ z hz.1), map_mul, map_pow, mul_comm]

/-- The code of a point of `KΔ^{p+q}`, split into the codes of its two blocks. -/
noncomputable def codeSplit (D : TKVFModel hT hexp M) {p q : ℕ} (z : Fin (p + q) → M) :
    Fin (p + p + p + (q + q + q)) → M :=
  Fin.append (codeF D Finset.univ fun j => z (Fin.castAdd q j))
    (codeF D Finset.univ fun l => z (Fin.natAdd p l))

theorem tkFunV_codeSplit (hS : TKClosed D S) {p q : ℕ} :
    D.TKFunV S (codeSplit D (p := p) (q := q)) := by
  refine tkFunV_of_coords fun j => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [codeSplit, Fin.append_left]
    exact ((tkFunV_comp_map (Fin.castAdd q)).comp (tkFunV_codeF hS _)).coord j
  · simp only [codeSplit, Fin.append_right]
    exact ((tkFunV_comp_map (Fin.natAdd p)).comp (tkFunV_codeF hS _)).coord j

theorem codeSplit_mem_K {p q : ℕ} (z : Fin (p + q) → M) (j) : codeSplit D z j ∈ D.K := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [codeSplit, Fin.append_left]; exact codeF_mem_K _ _ _
  · simp only [codeSplit, Fin.append_right]; exact codeF_mem_K _ _ _

theorem deg_natAdd {p q : ℕ} (Fl : Finset (Fin q)) (u : Fin p → M) (c : Fin q → M) :
    deg (Fl.map (Fin.natAddEmb p)) (Fin.append u c) = deg Fl c := by
  unfold deg
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  refine Finset.filter_congr fun l _ => ?_
  simp

/-- **Fubini for graded sets in `KΔ`.** -/
theorem Hyp4K.τG_fubini (H : D.Hyp4K S) (hF : VdDFamily H.vdd) {p q q' : ℕ}
    {Z : Set (Fin (p + q) → M)} {Z' : Set (Fin (p + q') → M)} (hZ : D.TKDef S Z)
    (hZ' : D.TKDef S Z') (hZK : ∀ z ∈ Z, ∀ j, z j ∈ D.KΔ) (hZK' : ∀ z ∈ Z', ∀ j, z j ∈ D.KΔ)
    {Fl : Finset (Fin q)} {Fl' : Finset (Fin q')}
    (h : ∀ u : Fin p → M, τG H.vdd Fl (vfib Z u) = τG H.vdd Fl' (vfib Z' u)) :
    τG H.vdd (Fl.map (Fin.natAddEmb p)) Z = τG H.vdd (Fl'.map (Fin.natAddEmb p)) Z' := by
  classical
  have hS := H.closed
  set Nb := max (p + q) (p + q')
  have hq : q ≤ Nb := by omega
  have hq' : q' ≤ Nb := by omega
  -- the families of split codes
  let Zf : Fin (Nb + 1) → Set (Fin (p + p + p + (q + q + q)) → D.kSubstructure) := fun e =>
    D.toK (codeSplit D '' gpart (Fl.map (Fin.natAddEmb p)) Z e)
  let Zf' : Fin (Nb + 1) → Set (Fin (p + p + p + (q' + q' + q')) → D.kSubstructure) := fun e =>
    D.toK (codeSplit D '' gpart (Fl'.map (Fin.natAddEmb p)) Z' e)
  have hZf : ∀ e, D.EDef (Zf e) := fun e => H.edef (by
    let _ := D.toLTKStructure
    exact FirstOrder.Language.Calc.DefFun.image (tkFunV_codeSplit hS) (tkDef_gpart hZ e))
  have hZf' : ∀ e, D.EDef (Zf' e) := fun e => H.edef (by
    let _ := D.toLTKStructure
    exact FirstOrder.Language.Calc.DefFun.image (tkFunV_codeSplit hS) (tkDef_gpart hZ' e))
  -- the classes of the parts, through the split codes
  have hsplitInj : ∀ {qq : ℕ} {W : Set (Fin (p + qq) → M)}, (∀ z ∈ W, ∀ j, z j ∈ D.KΔ) →
      ∀ z ∈ W, ∀ z' ∈ W, (codeF D Finset.univ z = codeF D Finset.univ z' ↔
        codeSplit D z = codeSplit D z') := by
    intro qq W hW z hz z' hz'
    constructor
    · intro e; rw [codeF_univ_inj_KΔ (hW z hz) (hW z' hz') e]
    · intro e
      have e1 : codeF D Finset.univ (fun j => z (Fin.castAdd qq j)) =
          codeF D Finset.univ (fun j => z' (Fin.castAdd qq j)) := by
        funext j; have := congrFun e (Fin.castAdd _ j); simpa [codeSplit] using this
      have e2 : codeF D Finset.univ (fun l => z (Fin.natAdd p l)) =
          codeF D Finset.univ (fun l => z' (Fin.natAdd p l)) := by
        funext j; have := congrFun e (Fin.natAdd _ j); simpa [codeSplit] using this
      have f1 := codeF_univ_inj_KΔ (fun j => hW z hz _) (fun j => hW z' hz' _) e1
      have f2 := codeF_univ_inj_KΔ (fun j => hW z hz _) (fun j => hW z' hz' _) e2
      have : z = z' := by
        funext j
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · exact congrFun f1 j
        · exact congrFun f2 j
      rw [this]
  have hpart : ∀ e : ℕ, H.vdd.cls (D.toK (codeF D Finset.univ '' gpart (Fl.map (Fin.natAddEmb p)) Z e)) =
      H.vdd.cls (D.toK (codeSplit D '' gpart (Fl.map (Fin.natAddEmb p)) Z e)) := fun e =>
    H.cls_image_eq (tkDef_gpart hZ e) (tkFunV_codeF hS _) (tkFunV_codeSplit hS)
      (fun _ _ j => codeF_mem_K _ _ j) (fun _ _ j => codeSplit_mem_K _ j)
      fun z hz z' hz' => hsplitInj hZK z hz.1 z' hz'.1
  have hpart' : ∀ e : ℕ, H.vdd.cls (D.toK (codeF D Finset.univ '' gpart (Fl'.map (Fin.natAddEmb p)) Z' e)) =
      H.vdd.cls (D.toK (codeSplit D '' gpart (Fl'.map (Fin.natAddEmb p)) Z' e)) := fun e =>
    H.cls_image_eq (tkDef_gpart hZ' e) (tkFunV_codeF hS _) (tkFunV_codeSplit hS)
      (fun _ _ j => codeF_mem_K _ _ j) (fun _ _ j => codeSplit_mem_K _ j)
      fun z hz z' hz' => hsplitInj hZK' z hz.1 z' hz'.1
  have htot : τG H.vdd (Fl.map (Fin.natAddEmb p)) Z = toDE2 (H.gclsK Zf) := by
    rw [τG_KΔ H (by omega : p + q ≤ Nb) hZK, Hyp4K.gclsK, Fin.sum_univ_eq_sum_range
      (fun e => C (H.vdd.cls (D.toK (codeSplit D '' gpart (Fl.map (Fin.natAddEmb p)) Z e))) *
        X ^ e)]
    simp only [hpart]
  have htot' : τG H.vdd (Fl'.map (Fin.natAddEmb p)) Z' = toDE2 (H.gclsK Zf') := by
    rw [τG_KΔ H (by omega : p + q' ≤ Nb) hZK', Hyp4K.gclsK, Fin.sum_univ_eq_sum_range
      (fun e => C (H.vdd.cls (D.toK (codeSplit D '' gpart (Fl'.map (Fin.natAddEmb p)) Z' e))) *
        X ^ e)]
    simp only [hpart']
  rw [htot, htot']
  refine H.toDE2_fubini hF Zf Zf' hZf hZf' fun a => ?_
  -- the fibers over a code
  by_cases ha : ∃ u : Fin p → M, (∀ j, u j ∈ D.KΔ) ∧
      (fun j => (a j : M)) = codeF D Finset.univ u
  · obtain ⟨u, huK, hau⟩ := ha
    have hfib : ∀ {qq : ℕ} {W : Set (Fin (p + qq) → M)} {G : Finset (Fin qq)},
        (∀ z ∈ W, ∀ j, z j ∈ D.KΔ) → ∀ e : ℕ,
        D.fiberK (D.toK (codeSplit D '' gpart (G.map (Fin.natAddEmb p)) W e)) a =
          D.toK (codeF D Finset.univ '' gpart G (vfib W u) e) := by
      intro qq W G hW e
      ext b
      simp only [fiberK, toK, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨z, ⟨hz, hd⟩, hzb⟩
        have h1 : codeF D Finset.univ (fun j => z (Fin.castAdd qq j)) = codeF D Finset.univ u := by
          rw [← hau]; funext j; have := congrFun hzb (Fin.castAdd _ j)
          simpa [codeSplit] using this
        have hu : (fun j => z (Fin.castAdd qq j)) = u :=
          codeF_univ_inj_KΔ (fun j => hW z hz _) huK h1
        refine ⟨fun l => z (Fin.natAdd p l), ⟨?_, ?_⟩, ?_⟩
        · show Fin.append u _ ∈ W
          rw [← hu, Fin.append_castAdd_natAdd]; exact hz
        · rw [← deg_natAdd G u, ← hu, Fin.append_castAdd_natAdd]; exact hd
        · funext j; have := congrFun hzb (Fin.natAdd _ j); simpa [codeSplit] using this
      · rintro ⟨c, ⟨hc, hd⟩, hcb⟩
        refine ⟨Fin.append u c, ⟨hc, by rw [deg_natAdd]; exact hd⟩, ?_⟩
        funext j
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · have := congrFun hau j
          simp only [codeSplit, Fin.append_left]
          exact this.symm
        · simp only [codeSplit, Fin.append_right]
          exact congrFun hcb j
    have e1 := h u
    rw [τG_KΔ H hq (fun c hc j => by have := hZK _ hc (Fin.natAdd p j); simpa using this),
      τG_KΔ H hq' (fun c hc j => by have := hZK' _ hc (Fin.natAdd p j); simpa using this)] at e1
    simp only [Hyp4K.gclsK, Zf, Zf', hfib hZK, hfib hZK']
    rw [Fin.sum_univ_eq_sum_range (fun e => C (H.vdd.cls (D.toK (codeF D Finset.univ ''
        gpart Fl (vfib Z u) e))) * X ^ e),
      Fin.sum_univ_eq_sum_range (fun e => C (H.vdd.cls (D.toK (codeF D Finset.univ ''
        gpart Fl' (vfib Z' u) e))) * X ^ e)]
    exact e1
  · have hemp : ∀ {qq : ℕ} {W : Set (Fin (p + qq) → M)} {G : Finset (Fin qq)},
        (∀ z ∈ W, ∀ j, z j ∈ D.KΔ) → ∀ e : ℕ,
        D.fiberK (D.toK (codeSplit D '' gpart (G.map (Fin.natAddEmb p)) W e)) a = ∅ := by
      intro qq W G hW e
      ext b
      simp only [fiberK, toK, Set.mem_ofPred_eq, Set.mem_image, Set.mem_empty_iff_false,
        iff_false, not_exists, not_and]
      intro z hz hzb
      refine ha ⟨fun j => z (Fin.castAdd qq j), fun j => hW z hz.1 _, ?_⟩
      funext j; have := congrFun hzb (Fin.castAdd _ j); simpa [codeSplit] using this.symm
    simp only [Hyp4K.gclsK, Zf, Zf', hemp hZK, hemp hZK', H.cls_empty]

end TKVFModel

end PseudoExp.Section2
