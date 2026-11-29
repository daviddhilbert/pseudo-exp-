module

public import PseudoExpSection3.KeyLemma

/-!
# The glued chain on one polydisc

On the polydisc `Q_y` of `A` through `y`, the glued chain only regularizes in the blocks whose
domain does not contain `lgv y`, and acts as the scheme of the first block whose domain contains
`lgv y` (`glue_contr`). The scheme alone, run on all of `A` (`Gσ`), acts in the same way on `Q_y`.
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

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M} {N : ℕ}

open Classical

/-! ### The map of a valid chain is definable -/

theorem IsComp.tkFun1_focus {S : Set M} {X : Set (Fin N → M)} {c : SComp M N}
    (hc : D.IsComp S X c) : D.TKFun1 S c.focus := by
  have := hc.def_focus.preimage_comp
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

theorem Valid.tkFunV_chainFun {S : Set M} {X : Set (Fin N → M)} {cs : List (SComp M N)}
    (h : D.Valid S X cs) : D.TKFunV S (D.chainFun cs) := by
  induction cs generalizing X with
  | nil => exact tkFunV_comp_map id
  | cons c cs ih =>
    obtain ⟨hc, hcs⟩ := h
    exact (tkFunV_compFun hc.def_locus hc.tkFun1_focus).comp (ih hcs)

/-! ### Points of a polydisc with constant slot values -/

variable (D) in
/-- `z`, its `lg`-data in the storage coordinates, and slot values `c`. -/
@[expose] def stPadC {Lb : ℕ} (c : Fin Lb → M) (z : Fin N → M) : Fin (N + (N + Lb)) → M :=
  Fin.append z (Fin.append (D.lgv z) c)

theorem stPad_eq_stPadC (Lb : ℕ) (z : Fin N → M) : stPad D Lb z = D.stPadC (0 : Fin Lb → M) z := rfl

@[simp] theorem stPadC_origC {Lb : ℕ} (c : Fin Lb → M) (z : Fin N → M) (i : Fin N) :
    D.stPadC c z (origC N Lb i) = z i := by simp [stPadC, origC]

@[simp] theorem stPadC_storeC {Lb : ℕ} (c : Fin Lb → M) (z : Fin N → M) (i : Fin N) :
    D.stPadC c z (storeC N Lb i) = D.lgv z i := by simp [stPadC, storeC]

@[simp] theorem stPadC_slotC {Lb : ℕ} (c : Fin Lb → M) (z : Fin N → M) (m : Fin Lb) :
    D.stPadC c z (slotC N Lb m) = c m := by simp [stPadC, slotC]

theorem recOf_stPadC {Lb : ℕ} (c : Fin Lb → M) (z : Fin N → M) :
    recOf Lb (D.stPadC c z) = D.lgv z := by
  funext i; simp [recOf]

theorem coord_cases {Lb : ℕ} (q : Fin (N + (N + Lb))) :
    (∃ i, q = origC N Lb i) ∨ (∃ i, q = storeC N Lb i) ∨ ∃ m, q = slotC N Lb m := by
  refine Fin.addCases (fun i => Or.inl ⟨i, rfl⟩) (fun j => ?_) q
  refine Fin.addCases (fun i => Or.inr (Or.inl ⟨i, rfl⟩)) (fun m => Or.inr (Or.inr ⟨m, rfl⟩)) j

/-- The shape of the glued raw components: the slot is a slot coordinate, the targeted coordinate an
original or a slot coordinate. -/
@[expose] def RawShape {Lb : ℕ} (r : RawComp M (N + (N + Lb))) : Prop :=
  (∃ m, r.slot = slotC N Lb m) ∧ ((∃ i, r.coord = origC N Lb i) ∨ ∃ m, r.coord = slotC N Lb m)

theorem embL_cases {ℓ Lb off : ℕ} (h : off + ℓ ≤ Lb) (a : Fin (N + ℓ)) :
    (∃ i, embL ℓ Lb off h a = origC N Lb i) ∨ ∃ m, embL ℓ Lb off h a = slotC N Lb m := by
  refine Fin.addCases (motive := fun a => (∃ i, embL ℓ Lb off h a = origC N Lb i) ∨
    ∃ m, embL ℓ Lb off h a = slotC N Lb m) (fun i => Or.inl ⟨i, by simp [embL]⟩)
    (fun k => Or.inr ⟨⟨off + k, by omega⟩, by simp [embL]⟩) a

theorem rawShape_rawGlobal {S : Set M} {ℓ Lb off : ℕ} (h : off + ℓ ≤ Lb)
    (σ : Scheme (L := L) S N ℓ) (W : Set (Fin N → M)) :
    ∀ r ∈ rawGlobal D σ (embL ℓ Lb off h) (recOf Lb) W, RawShape r := by
  intro r hr
  obtain ⟨k, rfl⟩ := mem_rawGlobal hr
  exact ⟨⟨_, embL_natAdd h k⟩, embL_cases h _⟩

/-- A block that does not handle the polydisc only writes constant values into its slots, on the
points of the polydisc. -/
theorem chainFun_corrChain_idreg {Lb : ℕ} {d : Fin N → M} :
    ∀ (rs : List (RawComp M (N + (N + Lb)))) (X : Set (Fin (N + (N + Lb)) → M)) (c : Fin Lb → M),
    (∀ r ∈ rs, RawShape r) → (∀ r ∈ rs, r.slot ≠ r.coord) →
    (∀ r ∈ rs, ∀ w, recOf Lb w = d → w ∉ r.locus) → (∀ m, D.lg (c m) = c m) →
    (∀ i, D.lg (d i) = d i) →
    ∃ c' : Fin Lb → M, (∀ m, D.lg (c' m) = c' m) ∧
      (∀ m, (∀ r ∈ rs, r.slot ≠ slotC N Lb m) → c' m = c m) ∧
      ∀ z, D.lgv z = d → D.chainFun (D.corrChain X rs) (D.stPadC c z) = D.stPadC c' z
  | [], _, c, _, _, _, hc, _ => ⟨c, hc, fun _ _ => rfl, fun _ _ => rfl⟩
  | r :: rs, X, c, hsh, hsi, hex, hc, hd => by
    have hr : r ∈ r :: rs := List.mem_cons_self ..
    obtain ⟨⟨m, hm⟩, hco⟩ := hsh r hr
    -- the value written into the slot does not depend on the point
    obtain ⟨v, hv, hvz⟩ : ∃ v : M, D.lg v = v ∧ ∀ z, D.lgv z = d → D.lg (D.stPadC c z r.coord) = v := by
      rcases hco with ⟨i, hi⟩ | ⟨m', hm'⟩
      · refine ⟨d i, hd i, fun z hz => ?_⟩
        rw [hi, stPadC_origC, ← hz]; rfl
      · exact ⟨c m', hc m', fun z _ => by rw [hm', stPadC_slotC, hc m']⟩
    set c₁ := Function.update c m v
    have hstep : ∀ z, D.lgv z = d → D.compFun (D.corrComp X r.coord r.slot r.locus r.focus)
        (D.stPadC c z) = D.stPadC c₁ z := by
      intro z hz
      rw [compFun_corrComp_of_not_mem (hsi r hr) (hex r hr _ (by rw [recOf_stPadC, hz]))]
      funext q
      rcases coord_cases q with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨m', rfl⟩
      · rw [Function.update_of_ne (by rw [hm]; exact origC_ne_slotC Lb i m), stPadC_origC,
          stPadC_origC]
      · rw [Function.update_of_ne (by rw [hm]; exact storeC_ne_slotC Lb i m), stPadC_storeC,
          stPadC_storeC]
      · by_cases hmm : m' = m
        · subst hmm
          rw [hm, Function.update_self, hvz z hz, stPadC_slotC]
          simp [c₁]
        · rw [Function.update_of_ne (by rw [hm]; exact fun h' => hmm (slotC_injective Lb h')),
            stPadC_slotC, stPadC_slotC]
          simp [c₁, Function.update_of_ne hmm]
    have hc₁ : ∀ m', D.lg (c₁ m') = c₁ m' := fun m' => by
      by_cases h' : m' = m
      · subst h'; simp [c₁, hv]
      · simp [c₁, Function.update_of_ne h', hc m']
    obtain ⟨c', hc', hc'eq, hc'z⟩ := chainFun_corrChain_idreg rs
      (D.compFun (D.corrComp X r.coord r.slot r.locus r.focus) '' X) c₁
      (fun r' hr' => hsh r' (List.mem_cons_of_mem _ hr'))
      (fun r' hr' => hsi r' (List.mem_cons_of_mem _ hr'))
      (fun r' hr' => hex r' (List.mem_cons_of_mem _ hr')) hc₁ hd
    refine ⟨c', hc', fun m' hm'' => ?_, fun z hz => ?_⟩
    · rw [hc'eq m' (fun r' hr' => hm'' r' (List.mem_cons_of_mem _ hr'))]
      have : m' ≠ m := fun h' => hm'' r hr (by rw [hm, h'])
      simp [c₁, Function.update_of_ne this]
    · simp only [corrChain, chainFun_cons]
      rw [hstep z hz, hc'z z hz]

/-! ### The embedding of a block -/

/-- The ambient arity `N + (N + ℓ)` of a block, embedded at slot offset `off`. -/
@[expose] def eB (ℓ Lb off : ℕ) (h : off + ℓ ≤ Lb) : Fin (N + (N + ℓ)) → Fin (N + (N + Lb)) :=
  Fin.addCases (origC N Lb) (Fin.addCases (storeC N Lb) fun k => slotC N Lb ⟨off + k, by omega⟩)

theorem eB_val {ℓ Lb off : ℕ} (h : off + ℓ ≤ Lb) (a : Fin (N + (N + ℓ))) :
    (eB ℓ Lb off h a : ℕ) = if (a : ℕ) < N + N then (a : ℕ) else (a : ℕ) + off := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · simp [eB, origC_val]; omega
  · refine Fin.addCases (fun i => ?_) (fun k => ?_) j
    · simp [eB, storeC_val]
    · simp [eB, slotC_val]; omega

theorem eB_injective {ℓ Lb off : ℕ} (h : off + ℓ ≤ Lb) : Function.Injective (eB (N := N) ℓ Lb off h) := by
  intro a b hab
  have := congrArg Fin.val hab
  rw [eB_val, eB_val] at this
  apply Fin.ext
  split_ifs at this <;> omega

@[simp] theorem eB_storeC {ℓ Lb off : ℕ} (h : off + ℓ ≤ Lb) (i : Fin N) :
    eB ℓ Lb off h (storeC N ℓ i) = storeC N Lb i := by simp [eB, storeC]

theorem eB_comp_embL {ℓ Lb off : ℕ} (h : off + ℓ ≤ Lb) :
    eB ℓ Lb off h ∘ embL (N := N) ℓ ℓ 0 (by omega) = embL ℓ Lb off h := by
  funext a
  apply Fin.ext
  simp only [Function.comp_apply]
  rw [eB_val, embL_val, embL_val]
  split_ifs <;> omega

theorem recOf_comp_eB {ℓ Lb off : ℕ} (h : off + ℓ ≤ Lb) (z : Fin (N + (N + Lb)) → M) :
    recOf ℓ (z ∘ eB ℓ Lb off h) = recOf Lb z := by
  funext i; simp [recOf]

theorem stPadC_comp_eB {ℓ Lb off : ℕ} (h : off + ℓ ≤ Lb) {c : Fin Lb → M}
    (hc0 : ∀ k : Fin ℓ, c ⟨off + k, by omega⟩ = 0) (z : Fin N → M) :
    D.stPadC c z ∘ eB ℓ Lb off h = stPad D ℓ z := by
  funext a
  rcases coord_cases a with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨k, rfl⟩
  · simp [eB, origC, stPad, stPadC]
  · simp [eB, storeC, stPad, stPadC]
  · simp only [Function.comp_apply, eB, slotC, Fin.addCases_right]
    rw [show (Fin.natAdd N (Fin.natAdd N ⟨off + (k : ℕ), by omega⟩) : Fin (N + (N + Lb))) =
      slotC N Lb ⟨off + k, by omega⟩ from rfl, stPadC_slotC, hc0 k]
    simp [stPad]

/-- The points of a polydisc with constant slot values correspond to the padded polydisc of the
block. -/
theorem corresp_eB {ℓ Lb off : ℕ} (h : off + ℓ ≤ Lb) {c : Fin Lb → M}
    (hc : ∀ m, D.lg (c m) = c m) (hc0 : ∀ k : Fin ℓ, c ⟨off + k, by omega⟩ = 0)
    (Q : Set (Fin N → M)) :
    D.Corresp (eB ℓ Lb off h) (D.stPadC c '' Q) (stPad D ℓ '' Q) where
  inj := eB_injective h
  maps := by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz, (stPadC_comp_eB h hc0 z).symm⟩
  onto := by rintro _ ⟨z, hz, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, stPadC_comp_eB h hc0 z⟩
  extra_kΔ := by
    rintro _ ⟨z, -, rfl⟩ q hq
    rcases coord_cases q with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨m, rfl⟩
    · exact absurd ⟨origC N ℓ i, by simp [eB, origC]⟩ hq
    · exact absurd ⟨storeC N ℓ i, eB_storeC h i⟩ hq
    · rw [stPadC_slotC]; exact hc m
  extra_det := by
    rintro _ ⟨z, -, rfl⟩ _ ⟨z', -, rfl⟩ - q hq
    rcases coord_cases q with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨m, rfl⟩
    · exact absurd ⟨origC N ℓ i, by simp [eB, origC]⟩ hq
    · exact absurd ⟨storeC N ℓ i, eB_storeC h i⟩ hq
    · rw [stPadC_slotC, stPadC_slotC]

/-! ### The block that handles the polydisc -/

theorem rawChainCorresp_ofFn {N₀ N' ℓ : ℕ} {e : Fin N₀ → Fin N'} {H : Set (Fin N' → M)}
    {f' : Fin ℓ → RawComp M N'} {f : Fin ℓ → RawComp M N₀}
    (hrel : ∀ k, (f' k).coord = e (f k).coord ∧ (f' k).slot = e (f k).slot ∧
      ∀ z ∈ H, (z ∈ (f' k).locus ↔ z ∘ e ∈ (f k).locus) ∧ (f' k).focus z = (f k).focus (z ∘ e)) :
    RawChainCorresp e H (List.ofFn f') (List.ofFn f) := by
  induction ℓ with
  | zero => simp [RawChainCorresp]
  | succ ℓ ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact ⟨hrel 0, ih fun k => hrel k.succ⟩

/-- The raw components of a block correspond to those of the scheme run alone. -/
theorem rawChainCorresp_block {S : Set M} {ℓ Lb off : ℕ} (h : off + ℓ ≤ Lb)
    (σ : Scheme (L := L) S N ℓ) {W : Set (Fin N → M)} {d : Fin N → M} (hd : d ∈ W) :
    RawChainCorresp (eB ℓ Lb off h) {z | recOf Lb z = d}
      (rawGlobal D σ (embL ℓ Lb off h) (recOf Lb) W)
      (rawGlobal D σ (embL ℓ ℓ 0 (by omega)) (recOf ℓ) Set.univ) := by
  refine rawChainCorresp_ofFn fun k => ⟨?_, ?_, fun z hz => ⟨?_, ?_⟩⟩
  · show embL ℓ Lb off h (σ.coord k) = eB ℓ Lb off h (embL ℓ ℓ 0 (by omega) (σ.coord k))
    rw [← Function.comp_apply (f := eB ℓ Lb off h), eB_comp_embL]
  · show embL ℓ Lb off h (Fin.natAdd N k) =
      eB ℓ Lb off h (embL ℓ ℓ 0 (by omega) (Fin.natAdd N k))
    rw [← Function.comp_apply (f := eB ℓ Lb off h), eB_comp_embL]
  · simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, recOf_comp_eB]
    rw [Function.comp_assoc, eB_comp_embL]
    rw [Set.mem_ofPred_eq.mp hz]
    simp [hd]
  · simp only [recOf_comp_eB]
    rw [Function.comp_assoc, eB_comp_embL]

/-- On the polydisc it handles, a block acts as the scheme run alone. -/
theorem glue_handle {S : Set M} {ℓ Lb off : ℕ} (h : off + ℓ ≤ Lb) (σ : Scheme (L := L) S N ℓ)
    {W : Set (Fin N → M)} {Q : Set (Fin N → M)} {d : Fin N → M} (hd : d ∈ W)
    (hQ : ∀ z ∈ Q, D.lgv z = d) (X : Set (Fin (N + (N + Lb)) → M)) {c : Fin Lb → M}
    (hc : ∀ m, D.lg (c m) = c m) (hc0 : ∀ k : Fin ℓ, c ⟨off + k, by omega⟩ = 0)
    (hpiece : D.FiberSat X (D.stPadC c '' Q))
    (hX0 : ∀ z ∈ X, ∀ k : Fin ℓ, z (slotC N Lb ⟨off + k, by omega⟩) = 0) :
    ∀ z ∈ Q, D.chainFun (D.corrChain X (rawGlobal D σ (embL ℓ Lb off h) (recOf Lb) W))
        (D.stPadC c z) ∘ eB ℓ Lb off h =
      D.chainFun (D.corrChain (stPad D ℓ '' Q) (rawGlobal D σ (embL ℓ ℓ 0 (by omega)) (recOf ℓ)
        Set.univ)) (stPad D ℓ z) := by
  intro z hz
  set raws := rawGlobal D σ (embL ℓ Lb off h) (recOf Lb) W
  have hnd : (raws.map RawComp.slot).Nodup := by
    have := glueRaws_nodup (D := D) (Lb := Lb) off [⟨ℓ, σ, W⟩] (by simpa using h)
    simpa [glueRaws] using this
  have hsi : ∀ r ∈ raws, r.slot ≠ r.coord := by
    intro r hr
    obtain ⟨k, rfl⟩ := mem_rawGlobal hr
    exact fun h' => σ.coord_ne k ((embL_injective h h'.symm))
  have hz0 : ∀ r ∈ raws, ∀ w ∈ X, w r.slot = 0 := by
    intro r hr w hw
    obtain ⟨k, rfl⟩ := mem_rawGlobal hr
    show w (embL ℓ Lb off h (Fin.natAdd N k)) = 0
    rw [embL_natAdd]
    exact hX0 w hw k
  rw [hpiece.chainFun_corrChain hnd hsi hz0 _ ⟨z, hz, rfl⟩]
  rw [← stPadC_comp_eB h hc0 z]
  refine (corresp_eB h hc hc0 Q).chainFun_corrChain (Q := Set.range (storeC N Lb))
    (d := D.stPadC c z) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ ⟨z, hz, rfl⟩
  · -- the correspondence of the raw data, on the points with the stored data of the polydisc
    have := rawChainCorresp_block (D := D) h σ (d := d) hd
    convert this using 2
    ext w
    constructor
    · intro hw; funext i; exact (hw _ ⟨i, rfl⟩).trans (by rw [stPadC_storeC, hQ z hz])
    · rintro hw _ ⟨i, rfl⟩; rw [stPadC_storeC, hQ z hz, ← hw]; rfl
  · rintro _ ⟨z', hz', rfl⟩ _ ⟨i, rfl⟩
    rw [stPadC_storeC, stPadC_storeC, hQ z hz, hQ z' hz']
  · rintro _ ⟨i, rfl⟩
    rw [stPadC_storeC, lgv, lg_lg]
  · intro r hr ⟨i, hi⟩
    obtain ⟨k, rfl⟩ := mem_rawGlobal hr
    exact embL_ne_storeC h _ i hi.symm
  · have := glueRaws_nodup (D := D) (Lb := ℓ) 0 [⟨ℓ, σ, Set.univ⟩] (by simp)
    simpa [glueRaws] using this
  · intro r hr
    obtain ⟨k, rfl⟩ := mem_rawGlobal hr
    exact fun h' => σ.coord_ne k ((embL_injective (by omega) h'.symm))
  · intro r hr
    obtain ⟨k, rfl⟩ := mem_rawGlobal hr
    rintro _ ⟨z', -, rfl⟩
    show stPad D ℓ z' (embL ℓ ℓ 0 (by omega) (Fin.natAdd N k)) = 0
    rw [embL_natAdd]
    simp [stPad, slotC]

end TKVFModel

end PseudoExp.Section2
