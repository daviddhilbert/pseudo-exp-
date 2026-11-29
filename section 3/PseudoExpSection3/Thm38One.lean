module

public import PseudoExpSection3.Thm38Slice

/-!
# Theorem 3.8, base case `n = 1`

**Theorem 3.8**, for `n = 1`. Let `τ : VF × KΔ^m → VF` be definable, `𝔭 ⊆ VF` an `RV`-disc and
`R : 𝔭 → A` a special bijection. Then there is a special bijection `T` on `A` such that, for every
`c ∈ KΔ^m`, the function `τ(-, c) ∘ R⁻¹ ∘ T⁻¹` is `rv`-contractible.

The proof is the base case in the revised manuscript.

1. Lemma 3.7, applied on `𝔭 × KΔ^m` with the parameters as frozen coordinates, gives one special
   bijection `T'`; its slice at `c` is the paper's `T_c`, uniform in `c` by construction.
2. `ran λ` is `focusSet w T'`, definable over `S`. Corollary 3.5 (ambient form) gives `T` on `A`
   such that membership in `R(ran λ)` depends only on the polydisc of `T(A)`.
3. Every point of `T(R(ran λ))` is by itself the trace of `T(A)` on its `rv`-fiber
   (`fiber_singleton`). The paper says that `T(ran λ)` has dimension `0`. Here: the trace is a point
   or an open disc (`preimage_fiber_cases`); an open disc inside `ran λ` would lie in
   `dcl_T(K ∪ Δ ∪ s₀)` for a finite `s₀ ⊆ S`, since each point of `ran λ` is definable over `s₀`
   and points of `KΔ` (`focusSet_subset_dclKΔ`), and then so would the maximal ideal, against
   statement (*) of Section 2.
4. Lemma 3.6, applied to `T ∘ R` and to each slice of `T'`.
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

theorem fin_append_zero {a b : ℕ} : Fin.append (0 : Fin a → M) (0 : Fin b → M) = 0 := by
  funext q
  induction q using Fin.addCases with
  | left i => simp
  | right j => simp

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M}

open Classical

variable {S : Set M}

/-! ### Small facts -/

theorem isRVPullback_disc1 {Xd : Set (Fin 1 → M)} {w : M} (hXd : ∀ x, x ∈ Xd ↔ D.lg (x 0) = w) :
    D.IsRVPullback Xd := by
  intro x hx
  refine ⟨∅, ?_⟩
  ext y
  refine ⟨fun h => ⟨h.2, fun i hi => absurd hi (Set.notMem_empty i)⟩, fun h => ⟨?_, h.1⟩⟩
  rw [hXd] at hx ⊢
  rw [← hx]
  exact congrFun h.1 0

theorem lg_append_zero {m L : ℕ} {c : Fin m → M} (hc : ∀ j, D.lg (c j) = c j) :
    ∀ i, D.lg (Fin.append c (0 : Fin L → M) i) = Fin.append c (0 : Fin L → M) i := by
  intro i
  induction i using Fin.addCases with
  | left i => simpa using hc i
  | right j => simp [D.lg_zero]

theorem tkFun1_of_graph {P : Set M} {N : ℕ} {f : (Fin N → M) → M}
    (h : D.TKDef P {w : Fin (N + 1) → M | w (Fin.last N) = f (Fin.init w)}) : D.TKFun1 P f := by
  have := h.preimage_comp
    (Fin.lastCases (Sum.inr ()) (fun i => Sum.inl i) : Fin (N + 1) → Fin N ⊕ Unit)
  refine TKDef.congr this ?_
  ext v
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have e1 : (v ∘ (Fin.lastCases (Sum.inr ()) (fun i => Sum.inl i) : Fin (N + 1) → Fin N ⊕ Unit))
      (Fin.last N) = v (Sum.inr ()) := by simp
  have e2 : Fin.init (v ∘ (Fin.lastCases (Sum.inr ()) (fun i => Sum.inl i) :
      Fin (N + 1) → Fin N ⊕ Unit)) = v ∘ Sum.inl := by
    funext i; simp [Fin.init]
  rw [e1, e2]

theorem tkFunV_chainFun_of {P : Set M} {N : ℕ} {cs : List (SComp M N)}
    (h : ∀ c ∈ cs, D.TKDef P c.locus ∧
      D.TKDef P {w : Fin (N + 1) → M | w (Fin.last N) = c.focus (Fin.init w)}) :
    D.TKFunV P (D.chainFun cs) := by
  induction cs with
  | nil => exact tkFunV_comp_map id
  | cons c cs ih =>
    obtain ⟨hL, hF⟩ := h c (List.mem_cons_self ..)
    exact (tkFunV_compFun hL (tkFun1_of_graph hF)).comp
      (ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

/-- The loci and foci of a valid chain, and a definable set, are definable over finitely many
parameters from `S`. -/
theorem exists_finset_params {N K : ℕ} {X : Set (Fin N → M)} {cs : List (SComp M N)}
    (h : D.Valid S X cs) {Y : Set (Fin K → M)} (hY : D.TKDef S Y) :
    ∃ s₀ : Finset M, (s₀ : Set M) ⊆ S ∧ D.TKDef s₀ Y ∧ ∀ c ∈ cs, D.TKDef s₀ c.locus ∧
      D.TKDef s₀ {w : Fin (N + 1) → M | w (Fin.last N) = c.focus (Fin.init w)} := by
  let _ := D.toLTKStructure
  induction cs generalizing X with
  | nil =>
    obtain ⟨A0, hA0, hd⟩ := (Set.definable_iff_finitely_definable).mp hY
    exact ⟨A0, hA0, hd, fun c hc => absurd hc List.not_mem_nil⟩
  | cons c cs ih =>
    obtain ⟨hc, hcs⟩ := h
    obtain ⟨s₁, hs₁, hY₁, h₁⟩ := ih hcs
    obtain ⟨A1, hA1, hd1⟩ := (Set.definable_iff_finitely_definable).mp hc.def_locus
    obtain ⟨A2, hA2, hd2⟩ := (Set.definable_iff_finitely_definable).mp hc.def_focus
    have h1 : (s₁ : Set M) ⊆ ((s₁ ∪ A1 ∪ A2 : Finset M) : Set M) :=
      Finset.coe_subset.mpr (Finset.subset_union_left.trans Finset.subset_union_left)
    have h2 : (A1 : Set M) ⊆ ((s₁ ∪ A1 ∪ A2 : Finset M) : Set M) :=
      Finset.coe_subset.mpr (Finset.subset_union_right.trans Finset.subset_union_left)
    have h3 : (A2 : Set M) ⊆ ((s₁ ∪ A1 ∪ A2 : Finset M) : Set M) :=
      Finset.coe_subset.mpr Finset.subset_union_right
    refine ⟨s₁ ∪ A1 ∪ A2, ?_, hY₁.mono h1, fun c' hc' => ?_⟩
    · simp only [Finset.coe_union, Set.union_subset_iff]
      exact ⟨⟨hs₁, hA1⟩, hA2⟩
    · rcases List.mem_cons.mp hc' with rfl | hc'
      · exact ⟨hd1.mono h2, hd2.mono h3⟩
      · exact ⟨(h₁ c' hc').1.mono h1, (h₁ c' hc').2.mono h1⟩

/-! ### Uniqueness of focus points -/

/-- Two points of the disc whose `j`-th intermediate images (with the same parameters `c`) have
the same `lg`-data and lie on the graph of the focus of the `j`-th component are equal. -/
theorem focus_unique {m L : ℕ} {Xd : Set (Fin 1 → M)} {w : M}
    (hXd : ∀ x, x ∈ Xd ↔ D.lg (x 0) = w) {Tp : List (SComp M (1 + m + L))}
    (hTp : D.Valid S (padTo L (D.prodK Xd m)) Tp) {c : Fin m → M} (hc : ∀ j, D.lg (c j) = c j)
    {j : ℕ} (hj : j < Tp.length) {a a' : M} (ha : D.lg a = w) (ha' : D.lg a' = w)
    (hP : D.chainFun (Tp.take j) (padPt L (Fin.append (fun _ : Fin 1 => a) c)) ∈ Tp[j].locus ∧
      D.chainFun (Tp.take j) (padPt L (Fin.append (fun _ : Fin 1 => a) c)) Tp[j].coord =
        Tp[j].focus (D.chainFun (Tp.take j) (padPt L (Fin.append (fun _ : Fin 1 => a) c))))
    (hP' : D.chainFun (Tp.take j) (padPt L (Fin.append (fun _ : Fin 1 => a') c)) Tp[j].coord =
        Tp[j].focus (D.chainFun (Tp.take j) (padPt L (Fin.append (fun _ : Fin 1 => a') c))))
    (hl : D.lgv (D.chainFun (Tp.take j) (padPt L (Fin.append (fun _ : Fin 1 => a) c))) =
      D.lgv (D.chainFun (Tp.take j) (padPt L (Fin.append (fun _ : Fin 1 => a') c)))) :
    a = a' := by
  have hk : ∀ i, D.lg (Fin.append c (0 : Fin L → M) i) = Fin.append c (0 : Fin L → M) i :=
    lg_append_zero hc
  obtain ⟨hRv, -⟩ := valid_slice hXd hTp hc Tp.length
  rw [List.take_length] at hRv
  have hgeo := hRv.geoValid
  have hjR : j < (Tp.map (liftComp (eSl m L))).length := by simpa using hj
  have hcj := hgeo.getElem hjR
  have hone := (hgeo.take j).oneVF_image (oneVF_padSet hk w)
  have hRtake : (Tp.map (liftComp (eSl m L))).take j = (Tp.take j).map (liftComp (eSl m L)) :=
    (List.map_take ..).symm
  have hRj : (Tp.map (liftComp (eSl m L)))[j] = liftComp (eSl m L) Tp[j] := List.getElem_map ..
  obtain ⟨-, hrel⟩ := valid_slice hXd hTp hc j
  set ya := D.chainFun ((Tp.map (liftComp (eSl m L))).take j) (pad (Fin.append c 0) a) with hyadef
  set ya' := D.chainFun ((Tp.map (liftComp (eSl m L))).take j) (pad (Fin.append c 0) a') with hya'def
  have hya : ya ∘ eSl m L = D.chainFun (Tp.take j) (padPt L (Fin.append (fun _ : Fin 1 => a) c)) := by
    rw [hyadef, hRtake]; exact hrel a ha
  have hya' : ya' ∘ eSl m L =
      D.chainFun (Tp.take j) (padPt L (Fin.append (fun _ : Fin 1 => a') c)) := by
    rw [hya'def, hRtake]; exact hrel a' ha'
  have hl' : D.lgv ya = D.lgv ya' := by
    funext q
    have := congrFun hl ((eSl m L).symm q)
    rw [← hya, ← hya'] at this
    simpa [lgv] using this
  have hin : ya ∈ (Tp.map (liftComp (eSl m L)))[j].locus := by
    rw [hRj]; show ya ∘ eSl m L ∈ Tp[j].locus; rw [hya]; exact hP.1
  have hyB : ya ∈ D.chainFun ((Tp.map (liftComp (eSl m L))).take j) ''
      D.padSet (Fin.append c 0) w := ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  have hc0 := hcj.coord_eq_zero hone hin hyB
  have htr := (hgeo.take j).translate (oneVF_padSet hk w) ⟨a, ha, rfl⟩ ⟨a', ha', rfl⟩ hl'
  simp only [pad_zero] at htr
  have hfoc : (Tp.map (liftComp (eSl m L)))[j].focus ya = (Tp.map (liftComp (eSl m L)))[j].focus ya' :=
    hcj.focus_dep ya ya' (fun i hi _ => htr.2 i (hc0 ▸ hi)) (congrFun hl' _)
  have heq : ∀ (y : Fin (m + L + 1) → M) (b : M), y ∘ eSl m L =
      D.chainFun (Tp.take j) (padPt L (Fin.append (fun _ : Fin 1 => b) c)) →
      D.chainFun (Tp.take j) (padPt L (Fin.append (fun _ : Fin 1 => b) c)) Tp[j].coord =
        Tp[j].focus (D.chainFun (Tp.take j) (padPt L (Fin.append (fun _ : Fin 1 => b) c))) →
      y ((Tp.map (liftComp (eSl m L)))[j].coord) = (Tp.map (liftComp (eSl m L)))[j].focus y := by
    intro y b hyb hb
    rw [hRj]
    show y (eSl m L Tp[j].coord) = Tp[j].focus (y ∘ eSl m L)
    rw [hyb, ← hb, ← hyb]
    rfl
  have e1 := heq ya a hya hP.2
  have e2 := heq ya' a' hya' hP'
  rw [hc0] at e1 e2
  have : ya 0 = ya' 0 := by rw [e1, e2, hfoc]
  have h0 : ya 0 - ya' 0 = a - a' := htr.1
  rw [this, sub_self] at h0
  linarith

/-! ### Points of `ran λ` lie in `dcl_T(K ∪ Δ ∪ s₀)` -/

theorem focusSet_subset_dclKΔ (H : D.Hyp34 S) {m L : ℕ} {Xd : Set (Fin 1 → M)} {w : M}
    (hXd : ∀ x, x ∈ Xd ↔ D.lg (x 0) = w) {Tp : List (SComp M (1 + m + L))}
    (hTp : D.Valid S (padTo L (D.prodK Xd m)) Tp) {s₀ : Finset M} (hXs : D.TKDef s₀ Xd)
    (hcs : ∀ c ∈ Tp, D.TKDef s₀ c.locus ∧
      D.TKDef s₀ {v : Fin (1 + m + L + 1) → M | v (Fin.last _) = c.focus (Fin.init v)}) :
    D.focusSet w Tp ⊆ (D.dclKΔ s₀ : Set M) := by
  obtain ⟨Tc, hTc⟩ := H.tconvex
  rintro a ⟨ha, c, hc, j, hj, hP⟩
  set d := D.lgv (D.chainFun (Tp.take j) (padPt L (Fin.append (fun _ : Fin 1 => a) c)))
  set P : Set M := (s₀ : Set M) ∪ (Set.range c ∪ Set.range d)
  have hsP : (s₀ : Set M) ⊆ P := Set.subset_union_left
  -- the chain up to `j` and the point map are definable over `P`
  have hch : D.TKFunV P (D.chainFun (Tp.take j)) :=
    tkFunV_chainFun_of fun c' hc' => ⟨((hcs c' (List.mem_of_mem_take hc')).1).mono hsP,
      ((hcs c' (List.mem_of_mem_take hc')).2).mono hsP⟩
  have hpt : D.TKFunV P fun x : Fin 1 → M => padPt L (Fin.append x c) := by
    refine (tkFunV_of_coords fun q => ?_).comp (tkFunV_padPt L)
    induction q using Fin.addCases with
    | left i => exact (tkFun1_var i).congr fun x => by simp
    | right k =>
      exact (tkFun1_const (p := c k) (Or.inr (Or.inl ⟨k, rfl⟩))).congr fun x => by simp
  let F : (Fin 1 → M) → (Fin (1 + m + L) → M) := fun x =>
    D.chainFun (Tp.take j) (padPt L (Fin.append x c))
  have hF : D.TKFunV P F := hpt.comp hch
  have hloc := (hcs _ (List.getElem_mem hj)).1.mono hsP
  have hfoc := tkFun1_of_graph ((hcs _ (List.getElem_mem hj)).2.mono hsP)
  have hd : D.TKFunV P fun _ : Fin 1 → M => d :=
    tkFunV_of_coords fun i => tkFun1_const (p := d i) (Or.inr (Or.inr ⟨i, rfl⟩))
  have hdd : D.lgv d = d := D.lgv_lgv _
  -- the set defining `a`
  have hlg : D.TKDef P {x : Fin 1 → M | D.lgv (F x) = d} := by
    refine (tkDef_lgv_eq hF hd).congr ?_
    ext x
    show D.lgv (F x) = D.lgv d ↔ D.lgv (F x) = d
    rw [hdd]
  have hQ : D.TKDef P (Xd ∩ (F ⁻¹' Tp[j].locus ∩
      ({u | F u Tp[j].coord = Tp[j].focus (F u)} ∩ {x | D.lgv (F x) = d}))) :=
    (hXs.mono hsP).inter ((hF.preimage hloc).inter
      ((tkDef_eq (hF.coord _) (hfoc.comp_vecV hF)).inter hlg))
  have hsing : {x : Fin 1 → M | x 0 = a} = Xd ∩ (F ⁻¹' Tp[j].locus ∩
      ({u | F u Tp[j].coord = Tp[j].focus (F u)} ∩ {x | D.lgv (F x) = d})) := by
    ext x
    have hx1 : x = fun _ : Fin 1 => x 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · intro hx
      have hxa : x = fun _ : Fin 1 => a := by rw [hx1, hx]
      subst hxa
      exact ⟨(hXd _).mpr ha, hP.1, hP.2, rfl⟩
    · rintro ⟨hxX, hxl, hxf, hxd⟩
      have hxf' : D.chainFun (Tp.take j) (padPt L (Fin.append (fun _ : Fin 1 => x 0) c))
          Tp[j].coord = Tp[j].focus
            (D.chainFun (Tp.take j) (padPt L (Fin.append (fun _ : Fin 1 => x 0) c))) := by
        rw [← hx1]; exact hxf
      have hxd' : D.lgv (D.chainFun (Tp.take j) (padPt L (Fin.append (fun _ : Fin 1 => x 0) c))) =
          d := by rw [← hx1]; exact hxd
      exact (focus_unique hXd hTp hc hj ha ((hXd x).mp hxX) hP hxf' hxd'.symm).symm
  have hdef : D.TKDef P {x : Fin 1 → M | x 0 = a} := hQ.congr hsing.symm
  have hmem := mem_tkClosure_of_tkDef hTc H.res H.val hdef
  have hc' : Set.range c ⊆ (D.dclKΔ s₀ : Set M) := by
    rintro _ ⟨k, rfl⟩
    refine D.KΔ_subset_dclKΔ _ ?_
    rw [← hc k]
    exact D.lg_mem_KΔ _
  have hd' : Set.range d ⊆ (D.dclKΔ s₀ : Set M) := by
    rintro _ ⟨i, rfl⟩
    exact D.KΔ_subset_dclKΔ _ (D.lg_mem_KΔ _)
  have hPsub : P ⊆ (D.dclKΔ s₀ : Set M) :=
    Set.union_subset (D.subset_dclKΔ _) (Set.union_subset hc' hd')
  have hcl : TKClosed D (D.dclKΔ (s₀ : Set M) : Set M) := tkClosed_dclKΔ _
  have hsub2 : tkClosure D P ⊆ (D.dclKΔ (s₀ : Set M) : Set M) := tkClosure_le hPsub hcl
  exact hsub2 hmem

end TKVFModel

end PseudoExp.Section2
