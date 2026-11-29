module

public import PseudoExpSection3.Scheme

/-!
# Gluing schemes: layout and global instances

The chain built "by compactness" lives in the ambient arity `N + N + L`:

* coordinates `origC i` (`i < N`): the original coordinates;
* coordinates `storeC i`: a first round of components stores the original `lg`-data there
  (`storeRaws`), so that later components can read the polydisc a point came from (`recOf`);
* coordinates `slotC m` (`m < L`): the slots of the components of the schemes, one block per scheme.

`rawGlobal σ emb rec W` is the global instance of a scheme `σ`: its `k`-th raw component targets
`emb (σ.coord k)`, writes into `emb (N + k)`, and on a point `z` uses the locus and the focus of `σ`
at the stored `lg`-data `rec z`, restricted to `rec z ∈ W`.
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

/-! ### Corrected chains of concatenated raw lists -/

namespace SignedValuedData

variable {M' : Type*} [Field M'] [LinearOrder M'] [IsStrictOrderedRing M'] {D' : SignedValuedData M'}
  {N : ℕ}

theorem corrChain_append (X : Set (Fin N → M')) (rs rs' : List (RawComp M' N)) :
    D'.corrChain X (rs ++ rs') =
      D'.corrChain X rs ++ D'.corrChain (D'.chainFun (D'.corrChain X rs) '' X) rs' := by
  induction rs generalizing X with
  | nil => simp [corrChain, image_chainFun_nil]
  | cons r rs ih =>
    simp only [List.cons_append, corrChain, ih, chainFun_cons, image_chainFun_cons, Set.image_image]

/-- A corrected component whose raw locus misses `z` only regularizes `z`. -/
theorem compFun_corrComp_of_not_mem {X : Set (Fin N → M')} {i s : Fin N} {Lr : Set (Fin N → M')}
    {F : (Fin N → M') → M'} (hsi : s ≠ i) {z : Fin N → M'} (hz : z ∉ Lr) :
    D'.compFun (D'.corrComp X i s Lr F) z = Function.update z s (D'.lg (z i)) := by
  have hnot : z ∉ (D'.corrComp X i s Lr F).locus := fun h => hz h.1
  funext j
  by_cases hjs : j = s
  · rw [hjs, Function.update_self]
    exact compFun_slot (D := D') (D'.corrComp X i s Lr F) z
  rw [Function.update_of_ne hjs]
  by_cases hji : j = i
  · rw [hji]; exact compFun_coord_of_not_mem _ hsi hnot
  · exact compFun_of_ne _ z hji hjs

/-- The correspondence passes through components that only regularize, writing outside the range
of the embedding. -/
theorem Corresp.update {N₀ : ℕ} {e : Fin N₀ → Fin N} {X' : Set (Fin N → M')}
    {Y' : Set (Fin N₀ → M')} (h : D'.Corresp e X' Y') {i s : Fin N} (hs : s ∉ Set.range e) :
    D'.Corresp e ((fun z => Function.update z s (D'.lg (z i))) '' X') Y' where
  inj := h.inj
  maps := by
    rintro _ ⟨z, hz, rfl⟩
    convert h.maps z hz using 1
    funext j
    simp only [Function.comp_apply]
    rw [Function.update_of_ne (fun h' => hs ⟨j, h'⟩)]
  onto := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := h.onto y hy
    refine ⟨_, ⟨z, hz, rfl⟩, ?_⟩
    funext j
    simp only [Function.comp_apply]
    rw [Function.update_of_ne (fun h' => hs ⟨j, h'⟩)]
  extra_kΔ := by
    rintro _ ⟨z, hz, rfl⟩ q hq
    by_cases hqs : q = s
    · subst hqs; simp [Function.update_self, lg_lg]
    · simp only [Function.update_of_ne hqs]; exact h.extra_kΔ z hz q hq
  extra_det := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ hl q hq
    have hl' : D'.lgv (z ∘ e) = D'.lgv (z' ∘ e) := by
      convert hl using 2 <;> funext j <;> simp only [Function.comp_apply] <;>
        rw [Function.update_of_ne (fun h' => hs ⟨j, h'⟩)]
    by_cases hqs : q = s
    · subst hqs
      simp only [Function.update_self]
      by_cases hie : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hie
        exact congrFun hl' j
      · rw [h.extra_det z hz z' hz' hl' i hie]
    · simp only [Function.update_of_ne hqs]; exact h.extra_det z hz z' hz' hl' q hq

end SignedValuedData

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M} {N : ℕ}

open Classical

/-! ### The layout -/

variable (N) in
/-- The original coordinates. -/
@[expose] def origC (Lb : ℕ) (i : Fin N) : Fin (N + (N + Lb)) := Fin.castAdd (N + Lb) i

variable (N) in
/-- The coordinates storing the original `lg`-data. -/
@[expose] def storeC (Lb : ℕ) (i : Fin N) : Fin (N + (N + Lb)) := Fin.natAdd N (Fin.castAdd Lb i)

variable (N) in
/-- The slots. -/
@[expose] def slotC (Lb : ℕ) (m : Fin Lb) : Fin (N + (N + Lb)) := Fin.natAdd N (Fin.natAdd N m)

/-- The stored `lg`-data. -/
@[expose] def recOf (Lb : ℕ) (z : Fin (N + (N + Lb)) → M) : Fin N → M :=
  fun i => z (storeC N Lb i)

/-- A point with its `lg`-data stored and zero slots. -/
@[expose] def stPad (D : TKVFModel hT hexp M) (Lb : ℕ) (x : Fin N → M) :
    Fin (N + (N + Lb)) → M :=
  Fin.append x (Fin.append (D.lgv x) 0)

/-- Embedding the ambient `N + ℓ` of a local chain at the slot offset `off`. -/
@[expose] def embL (ℓ Lb off : ℕ) (h : off + ℓ ≤ Lb) : Fin (N + ℓ) → Fin (N + (N + Lb)) :=
  Fin.addCases (fun i => origC N Lb i) (fun k => slotC N Lb ⟨off + k, by omega⟩)

theorem origC_val (Lb : ℕ) (i : Fin N) : (origC N Lb i : ℕ) = i := rfl

theorem storeC_val (Lb : ℕ) (i : Fin N) : (storeC N Lb i : ℕ) = N + i := rfl

theorem slotC_val (Lb : ℕ) (m : Fin Lb) : (slotC N Lb m : ℕ) = N + (N + m) := rfl

theorem origC_ne_storeC (Lb : ℕ) (i j : Fin N) : origC N Lb i ≠ storeC N Lb j := by
  intro h; have := congrArg Fin.val h; rw [origC_val, storeC_val] at this; omega

theorem origC_ne_slotC (Lb : ℕ) (i : Fin N) (m : Fin Lb) : origC N Lb i ≠ slotC N Lb m := by
  intro h; have := congrArg Fin.val h; rw [origC_val, slotC_val] at this; omega

theorem storeC_ne_slotC (Lb : ℕ) (i : Fin N) (m : Fin Lb) : storeC N Lb i ≠ slotC N Lb m := by
  intro h; have := congrArg Fin.val h; rw [storeC_val, slotC_val] at this; omega

theorem storeC_injective (Lb : ℕ) : Function.Injective (storeC N Lb) := by
  intro i j h; have := congrArg Fin.val h; rw [storeC_val, storeC_val] at this; exact Fin.ext (by omega)

theorem embL_val {ℓ Lb off : ℕ} (h : off + ℓ ≤ Lb) (a : Fin (N + ℓ)) :
    (embL ℓ Lb off h a : ℕ) = if (a : ℕ) < N then (a : ℕ) else N + (N + (off + ((a : ℕ) - N))) := by
  refine Fin.addCases (fun i => ?_) (fun k => ?_) a
  · simp [embL, Fin.addCases_left, i.2, origC_val]
  · simp only [embL, Fin.addCases_right, slotC_val, Fin.val_natAdd]
    split_ifs with h'
    · omega
    · omega

theorem embL_ne_storeC {ℓ Lb off : ℕ} (h : off + ℓ ≤ Lb) (a : Fin (N + ℓ)) (i : Fin N) :
    embL ℓ Lb off h a ≠ storeC N Lb i := by
  intro h'
  have := congrArg Fin.val h'
  rw [embL_val, storeC_val] at this
  split_ifs at this <;> omega

theorem embL_injective {ℓ Lb off : ℕ} (h : off + ℓ ≤ Lb) :
    Function.Injective (embL (N := N) ℓ Lb off h) := by
  intro a b hab
  have := congrArg Fin.val hab
  rw [embL_val, embL_val] at this
  apply Fin.ext
  split_ifs at this <;> omega

/-! ### The store round -/

variable (N) in
/-- The raw components of the store round: regularize each original coordinate into its storage
coordinate. -/
@[expose] noncomputable def storeRaws (Lb : ℕ) : List (RawComp M (N + (N + Lb))) :=
  List.ofFn fun i : Fin N => ⟨origC N Lb i, storeC N Lb i, ∅, fun _ => 0⟩

/-! ### Global instances of a scheme -/

variable (D) in
/-- The global instance of a scheme: the `k`-th raw component targets `emb (σ.coord k)`, writes into
`emb (N + k)`, and uses the locus and focus of `σ` at the stored `lg`-data, restricted to `W`. -/
@[expose] noncomputable def rawGlobal {S : Set M} {ℓ Ntot : ℕ} (σ : Scheme (L := L) S N ℓ)
    (emb : Fin (N + ℓ) → Fin Ntot) (rec : (Fin Ntot → M) → (Fin N → M)) (W : Set (Fin N → M)) :
    List (RawComp M Ntot) :=
  List.ofFn fun k => ⟨emb (σ.coord k), emb (Fin.natAdd N k),
    {z | rec z ∈ W ∧ z ∘ emb ∈ σ.locSet D k (rec z)}, fun z => σ.focFun D k (rec z) (z ∘ emb)⟩

/-! ### The effect of the store round -/

variable (N) in
/-- One raw component of the store round. -/
@[expose] def storeRaw (Lb : ℕ) (i : Fin N) : RawComp M (N + (N + Lb)) :=
  ⟨origC N Lb i, storeC N Lb i, ∅, fun _ => 0⟩

theorem storeRaws_eq (Lb : ℕ) :
    storeRaws (M := M) N Lb = (List.finRange N).map (storeRaw N Lb) := by
  simp [storeRaws, storeRaw, List.ofFn_eq_map]

theorem chainFun_storeRaws_aux (Lb : ℕ) (l : List (Fin N)) (hl : l.Nodup)
    (X : Set (Fin (N + (N + Lb)) → M)) (z : Fin (N + (N + Lb)) → M) :
    (∀ i, D.chainFun (D.corrChain X (l.map (storeRaw N Lb))) z (origC N Lb i) = z (origC N Lb i)) ∧
    (∀ i, D.chainFun (D.corrChain X (l.map (storeRaw N Lb))) z (storeC N Lb i) =
      if i ∈ l then D.lg (z (origC N Lb i)) else z (storeC N Lb i)) ∧
    (∀ m, D.chainFun (D.corrChain X (l.map (storeRaw N Lb))) z (slotC N Lb m) = z (slotC N Lb m)) := by
  induction l generalizing X z with
  | nil => simp [corrChain]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, corrChain, chainFun_cons]
    have hstep := compFun_corrComp_of_not_mem (D' := D.toSignedValuedData) (X := X)
      (i := origC N Lb i) (s := storeC N Lb i) (Lr := ∅) (F := fun _ => 0)
      (origC_ne_storeC Lb i i).symm (z := z) (Set.notMem_empty z)
    simp only [storeRaw] at hstep ⊢
    rw [hstep]
    obtain ⟨h1, h2, h3⟩ := ih hl.2 (D.compFun (D.corrComp X (origC N Lb i) (storeC N Lb i) ∅
      fun _ => 0) '' X) (Function.update z (storeC N Lb i) (D.lg (z (origC N Lb i))))
    refine ⟨fun j => ?_, fun j => ?_, fun m => ?_⟩
    · rw [h1, Function.update_of_ne (origC_ne_storeC Lb j i)]
    · rw [h2, Function.update_of_ne (origC_ne_storeC Lb j i)]
      by_cases hjl : j ∈ l
      · have hji : j ≠ i := fun e => hl.1 (e ▸ hjl)
        simp [hjl]
      · by_cases hji : j = i
        · subst hji; simp [hjl]
        · have : storeC N Lb j ≠ storeC N Lb i := fun e => hji (storeC_injective Lb e)
          simp [hjl, hji, Function.update_of_ne this]
    · rw [h3, Function.update_of_ne (storeC_ne_slotC Lb i m).symm]

/-- The store round sends a padded point `x` to `x` with its `lg`-data stored. -/
theorem chainFun_storeRaws (Lb : ℕ) (X : Set (Fin (N + (N + Lb)) → M)) (x : Fin N → M) :
    D.chainFun (D.corrChain X (storeRaws N Lb)) (padPt (N + Lb) x) = stPad D Lb x := by
  rw [storeRaws_eq]
  obtain ⟨h1, h2, h3⟩ := chainFun_storeRaws_aux (D := D) Lb (List.finRange N)
    (List.nodup_finRange N) X (padPt (N + Lb) x)
  funext q
  refine Fin.addCases (fun i => ?_) (fun j => ?_) q
  · have := h1 i
    simp only [origC] at this
    rw [this]
    simp [padPt, stPad]
  · refine Fin.addCases (fun i => ?_) (fun m => ?_) j
    · have := h2 i
      simp only [storeC, List.mem_finRange, ite_true] at this
      rw [this]
      simp [padPt, stPad, lgv, origC]
    · have := h3 m
      simp only [slotC] at this
      rw [this]
      simp [padPt, stPad]

/-! ### Definability of the global instances -/

section Definability

variable {S : Set M} {ℓ Ntot : ℕ}

theorem tkFun1_zero' {P : Set M} {α : Type*} [Finite α] : D.TKFun1 P fun _ : α → M => (0 : M) := by
  refine (tkFun1_term (zeroT hT.terms)).congr fun u => ?_
  let _ := D.toLTKStructure
  exact realize_zeroT D.interprets_terms _

theorem tkDef_rawGlobal_locus (hS : TKClosed D S) (σ : Scheme (L := L) S N ℓ)
    {emb : Fin (N + ℓ) → Fin Ntot} {rec : (Fin Ntot → M) → (Fin N → M)} (hrec : D.TKFunV S rec)
    {W : Set (Fin N → M)} (hW : D.TKDef S W) (k : Fin ℓ) :
    D.TKDef S {z | rec z ∈ W ∧ z ∘ emb ∈ σ.locSet D k (rec z)} := by
  let Φ : (Fin Ntot → M) → (Fin (σ.locK k) ⊕ Fin (N + ℓ) → M) := fun z =>
    Sum.elim (fun j => Recipe.val D (rec z) (σ.locR k j)) (z ∘ emb)
  have hΦ : D.TKFunV S Φ := tkFunV_of_coords fun a => by
    rcases a with j | a
    · exact (tkFun1_recipe_val hS (σ.locR k j)).comp_vecV hrec
    · exact tkFun1_var (emb a)
  refine ((hrec.preimage hW).inter (hΦ.preimage (tkDef_convexFormula (D := D) (σ.locF k) S))).congr ?_
  ext z
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Scheme.locSet]
  rfl

theorem tkFun1_rawGlobal_focus (hS : TKClosed D S) (σ : Scheme (L := L) S N ℓ)
    {emb : Fin (N + ℓ) → Fin Ntot} {rec : (Fin Ntot → M) → (Fin N → M)} (hrec : D.TKFunV S rec)
    (k : Fin ℓ) : D.TKFun1 S fun z => σ.focFun D k (rec z) (z ∘ emb) := by
  classical
  let Ψ : (Fin Ntot ⊕ Unit → M) → (Fin (σ.focK k) ⊕ Fin (N + ℓ + 1) → M) := fun w =>
    Sum.elim (fun j => Recipe.val D (rec (w ∘ Sum.inl)) (σ.focR k j))
      (Fin.snoc (w ∘ Sum.inl ∘ emb) (w (Sum.inr ())))
  have hrec' : D.TKFunV S fun w : Fin Ntot ⊕ Unit → M => rec (w ∘ Sum.inl) :=
    (tkFunV_comp_map Sum.inl).comp hrec
  have hΨ : D.TKFunV S Ψ := tkFunV_of_coords fun a => by
    rcases a with j | a
    · exact (tkFun1_recipe_val hS (σ.focR k j)).comp_vecV hrec'
    · refine Fin.lastCases ?_ (fun b => ?_) a
      · exact (tkFun1_var (Sum.inr ())).congr fun w => by simp [Ψ]
      · exact (tkFun1_var (Sum.inl (emb b))).congr fun w => by simp [Ψ]
  have hR := hΨ.preimage (tkDef_convexFormula (D := D) (σ.focF k) S)
  let _ := D.toLTKStructure
  have := defFun1_uniqueOrZero hR (tkFun1_zero' (D := D))
  refine TKFun1.congr this fun u => ?_
  simp only [Scheme.focFun, Scheme.focRel, Set.mem_preimage, Set.mem_ofPred_eq, Ψ]
  have e : ∀ v, (Sum.elim u (fun _ => v) : Fin Ntot ⊕ Unit → M) ∘ Sum.inl = u := fun v => rfl
  simp only [e]
  rfl

end Definability

/-! ### The local focus of a global instance -/

theorem CFunV.preimage' {P : Set M} {α β : Type*} [Finite α] [Finite β] {F : (α → M) → (β → M)}
    (hF : D.CFunV P F) {Y : Set (β → M)} (hY : D.CDefOn P Y) : D.CDefOn P (F ⁻¹' Y) := by
  let _ := convexStructure D.valuationSubring L; exact DefFun.preimage hF hY

theorem cFunV_of_coords {P : Set M} {α β : Type*} [Finite α] [Finite β] {F : (α → M) → (β → M)}
    (h : ∀ j, D.CFun1 P fun u => F u j) : D.CFunV P F := by
  let _ := convexStructure D.valuationSubring L; exact defFun_of_coords h

/-- Store coordinates that are `KΔ`-coordinates on `Y` are frozen in the hull of `Y`. -/
theorem storeC_eq_of_mem_rvHull {Lb : ℕ} {Y : Set (Fin (N + (N + Lb)) → M)}
    (hQY : ∀ y ∈ Y, ∀ i, D.lg (y (storeC N Lb i)) = y (storeC N Lb i)) {z : Fin (N + (N + Lb)) → M}
    (hzH : z ∈ D.rvHull Y) {y : Fin (N + (N + Lb)) → M} (hy : y ∈ D.hullPolydisc Y z) (i : Fin N) :
    y (storeC N Lb i) = D.lgv z (storeC N Lb i) := by
  obtain ⟨x, hx, hzx, -⟩ := hzH
  have hfr : storeC N Lb i ∈ D.frozen Y (D.lgv z) := by
    rw [hzx]
    intro y' hy' hyx
    rw [← hQY y' hy' i]
    exact congrFun hyx (storeC N Lb i)
  exact hy.2 _ hfr

theorem localFocus_rawGlobal {S : Set M} (hS : TKClosed D S) {ℓ Lb : ℕ} (σ : Scheme (L := L) S N ℓ)
    {emb : Fin (N + ℓ) → Fin (N + (N + Lb))} (hemb : ∀ a i, emb a ≠ storeC N Lb i) (k : Fin ℓ)
    {Y : Set (Fin (N + (N + Lb)) → M)}
    (hQY : ∀ y ∈ Y, ∀ i, D.lg (y (storeC N Lb i)) = y (storeC N Lb i))
    {z : Fin (N + (N + Lb)) → M} (hzH : z ∈ D.rvHull Y) :
    D.LocalFocus S Y (emb (σ.coord k)) (emb (Fin.natAdd N k))
      (fun z => σ.focFun D k (recOf Lb z) (z ∘ emb)) z := by
  classical
  set d := recOf Lb z
  have hzz : z ∈ D.hullPolydisc Y z := mem_hullPolydisc_of_mem_rvHull hzH
  have hd : ∀ i, d i = D.lgv z (storeC N Lb i) := fun i => storeC_eq_of_mem_rvHull hQY hzH hzz i
  set P := S ∪ D.KΔof S (D.lgv z)
  have hKd : D.KΔof S d ⊆ D.KΔof S (D.lgv z) := KΔof_mono fun i => Or.inr ⟨_, hd i⟩
  set p : Fin (σ.focK k) → M := fun j => Recipe.val D d (σ.focR k j)
  have hp : ∀ j, p j ∈ P := fun j => by
    rcases Recipe.val_mem (D := D) d (σ.focR k j) with h | h
    · exact Or.inl h
    · exact Or.inr (hKd h)
  have h0 : (0 : M) ∈ P := Or.inr (zero_mem_KΔof S _)
  -- the graph of `σ.focFun k d` is definable over `P`
  let Ψ : (Fin (N + ℓ) ⊕ Unit → M) → (Fin (σ.focK k) ⊕ Fin (N + ℓ + 1) → M) := fun w =>
    Sum.elim p (Fin.snoc (w ∘ Sum.inl) (w (Sum.inr ())))
  have hΨ : D.CFunV P Ψ := cFunV_of_coords fun a => by
    rcases a with j | a
    · exact (cFun1_const (hp j)).congr fun w => rfl
    · refine Fin.lastCases ?_ (fun b => ?_) a
      · exact (cFun1_var (Sum.inr ())).congr fun w => by simp [Ψ]
      · exact (cFun1_var (Sum.inl b)).congr fun w => by simp [Ψ]
  have hR : D.CDefOn P (Ψ ⁻¹' {v | (letI := convexStructure D.valuationSubring L;
      (σ.focF k).Realize v)}) :=
    hΨ.preimage' ((cdefOn_iff_exists_params (D := D)).mpr ⟨0, Fin.elim0, fun k => k.elim0,
      (σ.focF k).relabel (Sum.inr), by ext v; simp [Formula.realize_relabel]⟩)
  have hf : D.CFun1 P fun y : Fin (N + ℓ) → M => σ.focFun D k d y := by
    let _ := convexStructure D.valuationSubring L
    have := defFun1_uniqueOrZero hR (cFun1_const (α := Fin (N + ℓ)) h0)
    refine CFun1.congr this fun u => ?_
    simp only [Scheme.focFun, Scheme.focRel, Set.mem_preimage, Set.mem_ofPred_eq, Ψ]
    rfl
  -- the witness graph
  let G : Set (Fin (N + (N + Lb) + 1) → M) :=
    {w | w (Fin.last _) = σ.focFun D k d (Fin.init w ∘ emb)}
  refine ⟨G, ?_, fun y hy v => ?_⟩
  · let Φ : (Fin (N + (N + Lb) + 1) → M) → (Fin (N + ℓ) ⊕ Unit → M) := fun w =>
      Sum.elim (Fin.init w ∘ emb) (fun _ => w (Fin.last _))
    have hΦ : D.CFunV P Φ := cFunV_of_coords fun a => by
      rcases a with a | _
      · exact (cFun1_var (Fin.castSucc (emb a))).congr fun w => rfl
      · exact (cFun1_var (Fin.last _)).congr fun w => rfl
    have hgraph : D.CDefOn P {u : Fin (N + ℓ) ⊕ Unit → M |
        u (Sum.inr ()) = σ.focFun D k d (u ∘ Sum.inl)} := hf
    exact (hΦ.preimage' hgraph).congr (by ext w; simp [G, Φ])
  · simp only [G, Set.mem_ofPred_eq, Fin.snoc_last, Fin.init_snoc]
    have hrec : recOf Lb (D.normz (emb (σ.coord k)) (emb (Fin.natAdd N k)) y) = d := by
      funext i
      simp only [recOf]
      rw [normz_extra _ _ (hemb _ i).symm (hemb _ i).symm, hd i]
      exact storeC_eq_of_mem_rvHull hQY hzH hy i
    rw [hrec]

end TKVFModel

end PseudoExp.Section2
