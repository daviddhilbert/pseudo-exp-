module

public import PseudoExpSection3.Thm38Comp

/-!
# Theorem 3.8: combining schemes

Compactness gives finitely many schemes, each working on a definable part of the `rv`-disc. They
are combined into one scheme working on the union, block by block: the components of the first
scheme, active where it works, followed by those of the second, active where the first does not
work. An inactive component has empty locus; it still writes `lg` of its targeted coordinate into
its slot, which does not disturb the correspondence with the active block (`Corresp.dummy`).

* `Corresp.geoValid_liftChain`: the geometric conditions of Definition 3.2 pass to a lifted chain.
* `Opt.lift`, `optWorks_lift`: options pass to lifted components.
* `Sch.comb`, `Sch.comb_W`: the combination of two schemes.
* `exists_sch_global`: one scheme works on the whole `rv`-disc.
-/

public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] {D : SignedValuedData M}

open Classical

variable {K K' : ℕ} {e : Fin K → Fin K'} {X' : Set (Fin K' → M)} {X : Set (Fin K → M)}

/-- **The geometric conditions pass to a lifted chain.** -/
theorem Corresp.geoValid_liftChain (h : D.Corresp e X' X) {cs : List (SComp M K)}
    (hcs : D.GeoValid X cs) :
    D.GeoValid X' (cs.map (liftComp e)) ∧
      D.Corresp e (D.chainFun (cs.map (liftComp e)) '' X') (D.chainFun cs '' X) ∧
      ∀ z ∈ X', D.chainFun (cs.map (liftComp e)) z ∘ e = D.chainFun cs (z ∘ e) := by
  induction cs generalizing X' X with
  | nil => exact ⟨trivial, by simpa only [List.map_nil, image_chainFun_nil] using h,
      fun z _ => rfl⟩
  | cons c cs ih =>
    obtain ⟨hc, hrest⟩ := hcs
    obtain ⟨hv, hcor, hf⟩ := ih (h.image_liftComp hc) hrest
    refine ⟨⟨h.geoComp_liftComp hc, hv⟩, ?_, fun z hz => ?_⟩
    · simp only [List.map_cons, image_chainFun_cons]
      exact hcor
    · simp only [List.map_cons, chainFun_cons]
      rw [hf _ ⟨z, hz, rfl⟩, compFun_liftComp h.inj]

/-- A component with empty locus satisfies the geometric conditions as soon as its slot is a zero
coordinate and its focus is constant. -/
theorem geoComp_of_empty {A : Set (Fin K → M)} {c : SComp M K} (hloc : c.locus = ∅)
    (hne : c.slot ≠ c.coord) (hz : ∀ z ∈ A, z c.slot = 0) (hf : ∀ z z', c.focus z = c.focus z') :
    D.GeoComp A c where
  slot_ne := hne
  slot_zero := hz
  locus_sat := fun z hz' => by rw [hloc] at hz'; exact absurd hz' (Set.notMem_empty z)
  not_frozen := fun z hz' => by rw [hloc] at hz'; exact absurd hz' (Set.notMem_empty z)
  focus_dep := fun z z' _ _ => hf z z'
  focus_mem := fun z hz' => by rw [hloc] at hz'; exact absurd hz' (Set.notMem_empty z)

theorem compFun_of_empty {c : SComp M K'} (hloc : c.locus = ∅) (hne : c.slot ≠ c.coord)
    (z : Fin K' → M) : D.compFun c z = Function.update z c.slot (D.lg (z c.coord)) := by
  have hz : z ∉ c.locus := by rw [hloc]; exact Set.notMem_empty z
  funext q
  by_cases hqs : q = c.slot
  · subst hqs; rw [compFun_slot, Function.update_self]
  · rw [Function.update_of_ne hqs]
    by_cases hqc : q = c.coord
    · subst hqc; exact compFun_coord_of_not_mem c hne hz
    · exact compFun_of_ne c z hqc hqs

/-- **An inactive component keeps the correspondence**: it writes into a coordinate outside the
lifted block a value determined by the `lg`-data. -/
theorem Corresp.dummy (h : D.Corresp e X' X) {c : SComp M K'} (hloc : c.locus = ∅)
    (hne : c.slot ≠ c.coord) (hs : c.slot ∉ Set.range e) :
    D.Corresp e (D.compFun c '' X') X := by
  have he : ∀ z, D.compFun c z ∘ e = z ∘ e := by
    intro z; funext i
    rw [Function.comp, compFun_of_empty hloc hne, Function.update_of_ne]
    · rfl
    · exact fun h' => hs ⟨i, h'⟩
  refine ⟨h.inj, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [he]; exact h.maps z hz
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := h.onto y hy
    exact ⟨D.compFun c z, ⟨z, hz, rfl⟩, he z⟩
  · rintro _ ⟨z, hz, rfl⟩ q hq
    rw [compFun_of_empty hloc hne]
    by_cases hqs : q = c.slot
    · subst hqs; rw [Function.update_self, D.lg_lg]
    · rw [Function.update_of_ne hqs]; exact h.extra_kΔ z hz q hq
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ hl q hq
    rw [he, he] at hl
    rw [compFun_of_empty hloc hne, compFun_of_empty hloc hne]
    by_cases hqs : q = c.slot
    · subst hqs
      rw [Function.update_self, Function.update_self]
      by_cases hc : c.coord ∈ Set.range e
      · obtain ⟨i, hi⟩ := hc
        have := congrFun hl i
        simp only [Function.comp, lgv] at this
        rw [← hi]; exact this
      · rw [h.extra_det z hz z' hz' hl _ hc]
    · rw [Function.update_of_ne hqs, Function.update_of_ne hqs]
      exact h.extra_det z hz z' hz' hl q hq

/-- A list of inactive components. -/
theorem dummies_geoValid :
    ∀ (ds : List (SComp M K')) {X' : Set (Fin K' → M)}, D.Corresp e X' X →
    (∀ d ∈ ds, d.locus = ∅ ∧ d.slot ≠ d.coord ∧
      d.slot ∉ Set.range e ∧ ∀ z z', d.focus z = d.focus z') →
    (ds.map SComp.slot).Nodup → (∀ d ∈ ds, ∀ z ∈ X', z d.slot = 0) →
    D.GeoValid X' ds ∧ D.Corresp e (D.chainFun ds '' X') X ∧
      ∀ z ∈ X', D.chainFun ds z ∘ e = z ∘ e
  | [], _, h, _, _, _ => ⟨trivial, by simpa using h, fun _ _ => rfl⟩
  | d :: ds, X', h, hds, hnd, hz0 => by
    obtain ⟨hl, hne, hs, hf⟩ := hds d (List.mem_cons_self ..)
    have hd := geoComp_of_empty (D := D) (A := X') hl hne (hz0 d (List.mem_cons_self ..)) hf
    have h₁ := h.dummy hl hne hs
    have hnd' : (ds.map SComp.slot).Nodup := (List.nodup_cons.mp hnd).2
    have hz0' : ∀ d' ∈ ds, ∀ z ∈ D.compFun d '' X', z d'.slot = 0 := by
      rintro d' hd' _ ⟨z, hz, rfl⟩
      have hne' : d'.slot ≠ d.slot := fun h' =>
        (List.nodup_cons.mp hnd).1 (h' ▸ List.mem_map_of_mem hd')
      rw [compFun_of_empty hl hne, Function.update_of_ne hne']
      exact hz0 d' (List.mem_cons_of_mem _ hd') z hz
    obtain ⟨hv, hc, hf'⟩ := dummies_geoValid ds h₁
      (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')) hnd' hz0'
    refine ⟨⟨hd, hv⟩, ?_, fun z hz => ?_⟩
    · rw [image_chainFun_cons]; exact hc
    · rw [chainFun_cons, hf' _ ⟨z, hz, rfl⟩]
      funext i
      rw [Function.comp, compFun_of_empty hl hne, Function.update_of_ne (fun h' => hs ⟨i, h'⟩)]
      rfl

end SignedValuedData

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 Calc

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M}

open Classical

variable {S : Set M}

/-! ### Lifting options -/

/-- The embedding of the graph variables. -/
@[expose] def liftLast {K₀ K : ℕ} (e : Fin K₀ → Fin K) : Fin (K₀ + 1) → Fin (K + 1) :=
  Fin.lastCases (Fin.last K) fun i => (e i).castSucc

theorem snoc_comp_liftLast {K₀ K : ℕ} (e : Fin K₀ → Fin K) (y : Fin K → M) (v : M) :
    (Fin.snoc y v : Fin (K + 1) → M) ∘ liftLast e = Fin.snoc (y ∘ e) v := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [liftLast]
  · simp [liftLast]

/-- An option relabelled along a coordinate embedding. -/
@[expose] def Opt.lift {K₀ K : ℕ} (e : Fin K₀ → Fin K) (o : Opt (L := L) S K₀) : Opt (L := L) S K :=
  ⟨o.r, o.χ.relabel (Sum.map id (liftLast e)), fun j => (o.e j).relabel (Sum.map id (Sum.map id e))⟩

theorem Opt.mem_set_lift {K₀ K : ℕ} (e : Fin K₀ → Fin K) (o : Opt (L := L) S K₀) (a : M)
    (d : Fin K → M) (y : Fin K → M) (v : M) :
    Fin.snoc y v ∈ (o.lift e).set D a d ↔ Fin.snoc (y ∘ e) v ∈ o.set D a (d ∘ e) := by
  simp only [Opt.set, Opt.lift, Set.mem_ofPred_eq, Formula.realize_relabel]
  have hpar : (Opt.par D ⟨o.r, o.χ.relabel (Sum.map id (liftLast e)),
      fun j => (o.e j).relabel (Sum.map id (Sum.map id e))⟩ a d) = o.par D a (d ∘ e) := by
    funext j
    simp only [Opt.par, Term.realize_relabel]
    congr 1
    funext q
    rcases q with s | q | q <;> rfl
  rw [hpar, ← snoc_comp_liftLast]
  apply iff_of_eq
  congr 1
  funext q
  rcases q with j | q <;> rfl

/-- **Options pass to lifted components.** -/
theorem optWorks_lift {K₀ K : ℕ} {e : Fin K₀ → Fin K} {X' : Set (Fin K → M)}
    {X : Set (Fin K₀ → M)} (h : D.Corresp e X' X) {o : Opt (L := L) S K₀} {a : M}
    {c : SComp M K₀} {z : Fin K → M} (hz : z ∈ D.rvHull X')
    (hw : D.OptWorks o a X c (z ∘ e)) : D.OptWorks (o.lift e) a X' (liftComp e c) z := by
  obtain ⟨z₀, hz₀, hl, hfr⟩ := hz
  have hzp : z ∈ D.hullPolydisc X' z₀ := ⟨hl, hfr⟩
  have hH : ∀ y, y ∈ D.hullPolydisc X' z → y ∘ e ∈ D.hullPolydisc X (z ∘ e) := by
    intro y hy
    rw [hullPolydisc_congr X' hl] at hy
    have h1 := ((h.mem_hullPolydisc_iff hz₀ y).mp hy).1
    rwa [hullPolydisc_congr X (show D.lgv (z ∘ e) = D.lgv (z₀ ∘ e) by
      rw [lgv_comp, lgv_comp, hl])]
  have hd : D.lgv z ∘ e = D.lgv (z ∘ e) := (lgv_comp e z).symm
  obtain ⟨w1, w2, w3, w4, w5⟩ := hw
  refine ⟨fun y hy => ?_, fun y hy v v' hv hv' => ?_, fun y hy hyX v hv => ?_,
    fun y hy v hv => ?_, fun y hy y' hy' hyy v v' hv hv' => ?_⟩
  · obtain ⟨v, hv⟩ := w1 _ (hH y hy)
    exact ⟨v, (Opt.mem_set_lift e o a _ y v).mpr (hd ▸ hv)⟩
  · exact w2 _ (hH y hy) v v' (hd ▸ (Opt.mem_set_lift e o a _ y v).mp hv)
      (hd ▸ (Opt.mem_set_lift e o a _ y v').mp hv')
  · exact w3 _ (hH y hy) (h.maps y hyX) v (hd ▸ (Opt.mem_set_lift e o a _ y v).mp hv)
  · exact w4 _ (hH y hy) v (hd ▸ (Opt.mem_set_lift e o a _ y v).mp hv)
  · exact w5 _ (hH y hy) _ (hH y' hy')
      (fun j hj => hyy (e j) (fun h' => hj (h.inj h'))) v v'
      (hd ▸ (Opt.mem_set_lift e o a _ y v).mp hv) (hd ▸ (Opt.mem_set_lift e o a _ y' v').mp hv')

/-! ### Guarded lifted families -/

/-- A family of components lifted along `e`, active only for parameters in `G`. -/
@[expose] noncomputable def guardC {K₀ K : ℕ} (G : Set (Fin 1 → M)) (e : Fin K₀ → Fin K)
    (s : Fin K) (c : FamComp M (Fin 1) K₀) : FamComp M (Fin 1) K :=
  ⟨e c.coord, s, {v | v ∘ Sum.inl ∈ G ∧ Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr ∘ e) ∈ c.loc},
    fun v => if v ∘ Sum.inl ∈ G then c.foc (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr ∘ e)) else 0⟩

theorem guardC_at_mem {K₀ K : ℕ} {G : Set (Fin 1 → M)} {e : Fin K₀ → Fin K} {s : Fin K}
    {c : FamComp M (Fin 1) K₀} {u : Fin 1 → M} (hu : u ∈ G) (hs : s = e c.slot) :
    (guardC G e s c).at' u = liftComp e (c.at' u) := by
  simp only [guardC, FamComp.at', liftComp, hs]
  congr 1
  · ext z
    simp only [Set.mem_ofPred_eq, fib]
    exact ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩
  · funext z
    show (if u ∈ G then _ else 0) = _
    rw [if_pos hu]
    rfl

theorem guardC_at_nmem {K₀ K : ℕ} {G : Set (Fin 1 → M)} {e : Fin K₀ → Fin K} {s : Fin K}
    {c : FamComp M (Fin 1) K₀} {u : Fin 1 → M} (hu : u ∉ G) :
    (guardC G e s c).at' u = ⟨e c.coord, s, ∅, fun _ => 0⟩ := by
  simp only [guardC, FamComp.at']
  congr 1
  · ext z
    simp only [Set.mem_empty_iff_false, iff_false]
    exact fun h => hu h.1
  · funext z
    show (if u ∈ G then _ else 0) = 0
    rw [if_neg hu]

theorem tkDef_guardC_loc {K₀ K : ℕ} {G : Set (Fin 1 → M)} (hG : D.TKDef S G)
    (e : Fin K₀ → Fin K) (s : Fin K) {c : FamComp M (Fin 1) K₀} (hc : D.TKDef S c.loc) :
    D.TKDef S (guardC G e s c).loc := by
  have hu : D.TKFunV S fun v : Fin 1 ⊕ Fin K → M => v ∘ Sum.inl := tkFunV_comp_map _
  have hz : D.TKFunV S fun v : Fin 1 ⊕ Fin K → M => v ∘ Sum.inr ∘ e := tkFunV_comp_map _
  exact ((hu.preimage hG).inter ((tkFunV_elim hu hz).preimage hc)).congr rfl

theorem tkFun1_guardC_foc {K₀ K : ℕ} {G : Set (Fin 1 → M)} (hG : D.TKDef S G)
    (e : Fin K₀ → Fin K) (s : Fin K) {c : FamComp M (Fin 1) K₀} (hc : D.TKFun1 S c.foc) :
    D.TKFun1 S (guardC G e s c).foc := by
  have hu : D.TKFunV S fun v : Fin 1 ⊕ Fin K → M => v ∘ Sum.inl := tkFunV_comp_map _
  have hz : D.TKFunV S fun v : Fin 1 ⊕ Fin K → M => v ∘ Sum.inr ∘ e := tkFunV_comp_map _
  let _ := D.toLTKStructure
  exact DefFun1.ite (hu.preimage hG) (hc.comp_fun (tkFunV_elim hu hz)) (tkFun1_zero' (D := D))

/-! ### The two blocks -/

/-- The first block. -/
@[expose] def eL (N ℓ₁ ℓ₂ : ℕ) : Fin (N + ℓ₁) → Fin (N + (ℓ₁ + ℓ₂)) :=
  Fin.addCases (fun i => Fin.castAdd (ℓ₁ + ℓ₂) i) (fun k => Fin.natAdd N (Fin.castAdd ℓ₂ k))

/-- The second block. -/
@[expose] def eR (N ℓ₁ ℓ₂ : ℕ) : Fin (N + ℓ₂) → Fin (N + (ℓ₁ + ℓ₂)) :=
  Fin.addCases (fun i => Fin.castAdd (ℓ₁ + ℓ₂) i) (fun k => Fin.natAdd N (Fin.natAdd ℓ₁ k))

theorem eL_injective (N ℓ₁ ℓ₂ : ℕ) : Function.Injective (eL N ℓ₁ ℓ₂) := by
  intro x y h
  have hv : ∀ q, (eL N ℓ₁ ℓ₂ q).val = q.val := by
    intro q; refine Fin.addCases (fun i => ?_) (fun k => ?_) q <;> simp [eL]
  exact Fin.ext (by rw [← hv x, ← hv y, h])

theorem eR_val (N ℓ₁ ℓ₂ : ℕ) (q : Fin (N + ℓ₂)) :
    (eR N ℓ₁ ℓ₂ q).val = if q.val < N then q.val else q.val + ℓ₁ := by
  refine Fin.addCases (fun i => ?_) (fun k => ?_) q
  · simp [eR, i.isLt]
  · simp [eR]; omega

theorem eR_injective (N ℓ₁ ℓ₂ : ℕ) : Function.Injective (eR N ℓ₁ ℓ₂) := by
  intro x y h
  have := congrArg Fin.val h
  rw [eR_val, eR_val] at this
  exact Fin.ext (by split_ifs at this <;> omega)

@[simp] theorem eL_castAdd (N ℓ₁ ℓ₂ : ℕ) (i : Fin N) :
    eL N ℓ₁ ℓ₂ (Fin.castAdd ℓ₁ i) = Fin.castAdd (ℓ₁ + ℓ₂) i := by simp [eL]

@[simp] theorem eL_natAdd (N ℓ₁ ℓ₂ : ℕ) (k : Fin ℓ₁) :
    eL N ℓ₁ ℓ₂ (Fin.natAdd N k) = Fin.natAdd N (Fin.castAdd ℓ₂ k) := by simp [eL]

@[simp] theorem eR_castAdd (N ℓ₁ ℓ₂ : ℕ) (i : Fin N) :
    eR N ℓ₁ ℓ₂ (Fin.castAdd ℓ₂ i) = Fin.castAdd (ℓ₁ + ℓ₂) i := by simp [eR]

@[simp] theorem eR_natAdd (N ℓ₁ ℓ₂ : ℕ) (k : Fin ℓ₂) :
    eR N ℓ₁ ℓ₂ (Fin.natAdd N k) = Fin.natAdd N (Fin.natAdd ℓ₁ k) := by simp [eR]

theorem natAdd_natAdd_not_mem_eL (N ℓ₁ ℓ₂ : ℕ) (k : Fin ℓ₂) :
    Fin.natAdd N (Fin.natAdd ℓ₁ k) ∉ Set.range (eL N ℓ₁ ℓ₂) := by
  rintro ⟨q, hq⟩
  have := congrArg Fin.val hq
  revert this
  refine Fin.addCases (fun i => ?_) (fun j => ?_) q <;> simp [eL] <;> omega

theorem natAdd_castAdd_not_mem_eR (N ℓ₁ ℓ₂ : ℕ) (k : Fin ℓ₁) :
    Fin.natAdd N (Fin.castAdd ℓ₂ k) ∉ Set.range (eR N ℓ₁ ℓ₂) := by
  rintro ⟨q, hq⟩
  have := congrArg Fin.val hq
  rw [eR_val] at this
  simp at this
  split_ifs at this <;> omega

theorem padPt_comp_eL {N ℓ₁ ℓ₂ : ℕ} (y : Fin N → M) :
    padPt (ℓ₁ + ℓ₂) y ∘ eL N ℓ₁ ℓ₂ = padPt ℓ₁ y := by
  funext q
  refine Fin.addCases (fun i => ?_) (fun k => ?_) q <;> simp [padPt]

theorem padPt_comp_eR {N ℓ₁ ℓ₂ : ℕ} (y : Fin N → M) :
    padPt (ℓ₁ + ℓ₂) y ∘ eR N ℓ₁ ℓ₂ = padPt ℓ₂ y := by
  funext q
  refine Fin.addCases (fun i => ?_) (fun k => ?_) q
  · simp [padPt]
  · simp only [Function.comp, eR_natAdd]
    rw [show Fin.natAdd N (Fin.natAdd ℓ₁ k) = Fin.natAdd N (Fin.natAdd ℓ₁ k) from rfl]
    simp [padPt]

/-- The padded set corresponds to each block. -/
theorem corresp_pad_block {N ℓ ℓ' : ℕ} {e : Fin (N + ℓ) → Fin (N + ℓ')} (he : Function.Injective e)
    (P' : Set (Fin N → M)) (hpe : ∀ y : Fin N → M, padPt ℓ' y ∘ e = padPt ℓ y)
    (hrange : ∀ q, q ∉ Set.range e → ∀ y : Fin N → M, padPt ℓ' y q = 0) :
    D.Corresp e (padTo ℓ' P') (padTo ℓ P') where
  inj := he
  maps := by rintro _ ⟨y, hy, rfl⟩; rw [hpe]; exact ⟨y, hy, rfl⟩
  onto := by rintro _ ⟨y, hy, rfl⟩; exact ⟨padPt ℓ' y, ⟨y, hy, rfl⟩, hpe y⟩
  extra_kΔ := by
    rintro _ ⟨y, -, rfl⟩ q hq
    rw [hrange q hq y, D.toSignedValuedData.lg_zero]
  extra_det := by
    rintro _ ⟨y, -, rfl⟩ _ ⟨y', -, rfl⟩ - q hq
    rw [hrange q hq y, hrange q hq y']

theorem padPt_not_range_eL {N ℓ₁ ℓ₂ : ℕ} (q : Fin (N + (ℓ₁ + ℓ₂)))
    (hq : q ∉ Set.range (eL N ℓ₁ ℓ₂)) (y : Fin N → M) : padPt (ℓ₁ + ℓ₂) y q = 0 := by
  revert hq
  refine Fin.addCases (fun i => ?_) (fun k => ?_) q
  · intro hq; exact absurd ⟨Fin.castAdd ℓ₁ i, by simp⟩ hq
  · intro _; simp [padPt]

theorem padPt_not_range_eR {N ℓ₁ ℓ₂ : ℕ} (q : Fin (N + (ℓ₁ + ℓ₂)))
    (hq : q ∉ Set.range (eR N ℓ₁ ℓ₂)) (y : Fin N → M) : padPt (ℓ₁ + ℓ₂) y q = 0 := by
  revert hq
  refine Fin.addCases (fun i => ?_) (fun k => ?_) q
  · intro hq; exact absurd ⟨Fin.castAdd ℓ₂ i, by simp⟩ hq
  · intro _; simp [padPt]

/-! ### Combining two schemes -/

namespace Sch

variable {N ℓ₁ ℓ₂ m : ℕ}

/-- **The combination of two schemes**: the first where it works (`W₁`), the second where the first
does not work and the second does (`W₂ \ W₁`). -/
@[expose] noncomputable def comb (ρ₁ : D.Sch S N ℓ₁) (ρ₂ : D.Sch S N ℓ₂) (W₁ W₂ : Set (Fin 1 → M))
    (hW₁ : D.TKDef S W₁) (hW₂ : D.TKDef S W₂) : D.Sch S N (ℓ₁ + ℓ₂) where
  comps := Fin.append
    (fun k => guardC W₁ (eL N ℓ₁ ℓ₂) (Fin.natAdd N (Fin.castAdd ℓ₂ k)) (ρ₁.comps k))
    (fun k => guardC (W₂ \ W₁) (eR N ℓ₁ ℓ₂) (Fin.natAdd N (Fin.natAdd ℓ₁ k)) (ρ₂.comps k))
  slot_eq := by
    intro q
    refine Fin.addCases (fun k => ?_) (fun k => ?_) q
    · simp only [Fin.append_left, guardC]
    · simp only [Fin.append_right, guardC]
  hne := by
    intro q
    refine Fin.addCases (fun k => ?_) (fun k => ?_) q
    · simp only [Fin.append_left, guardC]
      intro h
      apply ρ₁.hne k
      apply eL_injective N ℓ₁ ℓ₂
      rw [h, eL_natAdd]
    · simp only [Fin.append_right, guardC]
      intro h
      apply ρ₂.hne k
      apply eR_injective N ℓ₁ ℓ₂
      rw [h, eR_natAdd]
  loc_def := by
    intro q
    refine Fin.addCases (fun k => ?_) (fun k => ?_) q
    · simp only [Fin.append_left]; exact tkDef_guardC_loc hW₁ _ _ (ρ₁.loc_def k)
    · simp only [Fin.append_right]; exact tkDef_guardC_loc (hW₂.diff hW₁) _ _ (ρ₂.loc_def k)
  foc_def := by
    intro q
    refine Fin.addCases (fun k => ?_) (fun k => ?_) q
    · simp only [Fin.append_left]; exact tkFun1_guardC_foc hW₁ _ _ (ρ₁.foc_def k)
    · simp only [Fin.append_right]; exact tkFun1_guardC_foc (hW₂.diff hW₁) _ _ (ρ₂.foc_def k)
  opts := Fin.append (fun k => (ρ₁.opts k).map (Opt.lift (eL N ℓ₁ ℓ₂)))
    (fun k => (ρ₂.opts k).map (Opt.lift (eR N ℓ₁ ℓ₂)))

variable {ρ₁ : D.Sch S N ℓ₁} {ρ₂ : D.Sch S N ℓ₂} {W₁ W₂ : Set (Fin 1 → M)}
  {hW₁ : D.TKDef S W₁} {hW₂ : D.TKDef S W₂}

theorem comb_inst (u : Fin 1 → M) :
    (comb ρ₁ ρ₂ W₁ W₂ hW₁ hW₂).inst u =
      List.ofFn (fun k => (guardC W₁ (eL N ℓ₁ ℓ₂) (Fin.natAdd N (Fin.castAdd ℓ₂ k))
        (ρ₁.comps k)).at' u) ++
      List.ofFn (fun k => (guardC (W₂ \ W₁) (eR N ℓ₁ ℓ₂) (Fin.natAdd N (Fin.natAdd ℓ₁ k))
        (ρ₂.comps k)).at' u) := by
  simp only [inst, list, comb, List.map_ofFn]
  rw [← List.ofFn_fin_append]
  congr 1
  funext q
  refine Fin.addCases (fun k => ?_) (fun k => ?_) q <;> simp

theorem fib_comb_img (P' : Set (Fin N → M)) (q : ℕ) (u : Fin 1 → M) :
    fib ((comb ρ₁ ρ₂ W₁ W₂ hW₁ hW₂).img P' q) u =
      D.chainFun (((comb ρ₁ ρ₂ W₁ W₂ hW₁ hW₂).inst u).take q) '' padTo (ℓ₁ + ℓ₂) P' :=
  fib_img _ P' q u

theorem comb_W_left {P' : Set (Fin N → M)} {τ' : M → (Fin N → M) → (Fin m → M) → M} {w0 : M}
    {u : Fin 1 → M} (hu : u ∈ W₁) (h₁ : ρ₁.W P' τ' w0 u) :
    (comb ρ₁ ρ₂ W₁ W₂ hW₁ hW₂).W P' τ' w0 u := by
  obtain ⟨hlg, hgeo0, hcov, hcontr⟩ := h₁
  rw [famGeoValid_iff, fib_fam0] at hgeo0
  have hgeo : D.GeoValid (padTo ℓ₁ P') (ρ₁.inst u) := hgeo0
  have hu' : u ∉ W₂ \ W₁ := fun h => h.2 hu
  -- the two blocks at `u`
  set B₁ := (ρ₁.inst u).map (liftComp (eL N ℓ₁ ℓ₂)) with hB₁
  set ds : List (SComp M (N + (ℓ₁ + ℓ₂))) := List.ofFn fun k : Fin ℓ₂ =>
    ⟨eR N ℓ₁ ℓ₂ (ρ₂.comps k).coord, Fin.natAdd N (Fin.natAdd ℓ₁ k), ∅, fun _ => 0⟩ with hds
  have hinst : (comb ρ₁ ρ₂ W₁ W₂ hW₁ hW₂).inst u = B₁ ++ ds := by
    rw [comb_inst]
    congr 1
    · rw [hB₁, inst, list, List.map_ofFn, List.map_ofFn]
      congr 1
      funext k
      exact guardC_at_mem hu (by rw [ρ₁.slot_eq, eL_natAdd])
    · rw [hds]
      congr 1
      funext k
      exact guardC_at_nmem hu'
  have hcorr0 : D.Corresp (eL N ℓ₁ ℓ₂) (padTo (ℓ₁ + ℓ₂) P') (padTo ℓ₁ P') :=
    corresp_pad_block (eL_injective N ℓ₁ ℓ₂) P' padPt_comp_eL padPt_not_range_eL
  obtain ⟨hv1, hc1, hf1⟩ := hcorr0.geoValid_liftChain hgeo
  have hdsc : ∀ d ∈ ds, d.locus = ∅ ∧ d.slot ≠ d.coord ∧
      d.slot ∉ Set.range (eL N ℓ₁ ℓ₂) ∧ ∀ z z', d.focus z = d.focus z' := by
    intro d hd
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hd
    refine ⟨rfl, fun h => ρ₂.hne k ?_, natAdd_natAdd_not_mem_eL N ℓ₁ ℓ₂ k, fun _ _ => rfl⟩
    apply eR_injective N ℓ₁ ℓ₂
    rw [eR_natAdd]; exact h.symm
  have hdnd : (ds.map SComp.slot).Nodup := by
    rw [hds, List.map_ofFn]
    refine List.nodup_ofFn.mpr fun a b h => ?_
    simpa [Fin.ext_iff] using h
  have hdz : ∀ d ∈ ds, ∀ z ∈ D.chainFun B₁ '' padTo (ℓ₁ + ℓ₂) P', z d.slot = 0 := by
    rintro d hd _ ⟨_, ⟨y, -, rfl⟩, rfl⟩
    rw [hB₁, chainFun_liftComp_extra (D := D.toSignedValuedData) _ _ (hdsc d hd).2.2.1]
    exact padPt_not_range_eL _ (hdsc d hd).2.2.1 y
  have hd := dummies_geoValid ds hc1 hdsc hdnd hdz
  have hgeoC : D.GeoValid (padTo (ℓ₁ + ℓ₂) P') ((comb ρ₁ ρ₂ W₁ W₂ hW₁ hW₂).inst u) := by
    rw [hinst, geoValid_append]; exact ⟨hv1, hd.1⟩
  refine ⟨hlg, ?_, ?_, ?_⟩
  · rw [famGeoValid_iff, fib_fam0]; exact hgeoC
  · -- the options
    intro q z hz hzH
    revert hz hzH
    refine Fin.addCases (fun k => ?_) (fun k => ?_) q
    · intro hz hzH
      have hc : (comb ρ₁ ρ₂ W₁ W₂ hW₁ hW₂).comps (Fin.castAdd ℓ₂ k) =
          guardC W₁ (eL N ℓ₁ ℓ₂) (Fin.natAdd N (Fin.castAdd ℓ₂ k)) (ρ₁.comps k) := by
        simp [comb]
      have hat : ((comb ρ₁ ρ₂ W₁ W₂ hW₁ hW₂).comps (Fin.castAdd ℓ₂ k)).at' u =
          liftComp (eL N ℓ₁ ℓ₂) ((ρ₁.comps k).at' u) := by
        rw [hc]; exact guardC_at_mem hu (by rw [ρ₁.slot_eq, eL_natAdd])
      have himg : fib ((comb ρ₁ ρ₂ W₁ W₂ hW₁ hW₂).img P' (Fin.castAdd ℓ₂ k : ℕ)) u =
          D.chainFun (((ρ₁.inst u).take k).map (liftComp (eL N ℓ₁ ℓ₂))) ''
            padTo (ℓ₁ + ℓ₂) P' := by
        rw [fib_comb_img, hinst, Fin.coe_castAdd, List.take_append_of_le_length
          (by rw [hB₁, List.length_map]; simp [inst, list]), hB₁, List.map_take]
      have hcorr := (hcorr0.geoValid_liftChain (hgeo.take k)).2.1
      rw [himg] at hzH
      have hzl : z ∘ eL N ℓ₁ ℓ₂ ∈ fib (ρ₁.comps k).loc u := by
        have := hz
        rw [hc] at this
        exact this.2
      have hzH' : z ∘ eL N ℓ₁ ℓ₂ ∈ D.rvHull (fib (ρ₁.img P' k) u) := by
        rw [fib_img]
        obtain ⟨x, hx, -, hze⟩ := hcorr.mem_rvHull_comp hzH
        exact hullPolydisc_subset (hcorr.maps x hx) hze
      obtain ⟨o, ho, hw⟩ := hcov k _ hzl hzH'
      refine ⟨o.lift (eL N ℓ₁ ℓ₂), ?_, ?_⟩
      · simp only [comb, Fin.append_left]; exact List.mem_map_of_mem ho
      · rw [hat, himg]
        rw [fib_img] at hw
        exact optWorks_lift hcorr hzH hw
    · intro hz
      have hc : (comb ρ₁ ρ₂ W₁ W₂ hW₁ hW₂).comps (Fin.natAdd ℓ₁ k) =
          guardC (W₂ \ W₁) (eR N ℓ₁ ℓ₂) (Fin.natAdd N (Fin.natAdd ℓ₁ k)) (ρ₂.comps k) := by
        simp [comb]
      rw [hc] at hz
      exact absurd hz.1 hu'
  · -- the contraction
    intro c hc y hy y' hy' hl
    rw [hinst, chainFun_append, chainFun_append] at hl
    have hm : ∀ y ∈ P', D.chainFun B₁ (padPt (ℓ₁ + ℓ₂) y) ∈ D.chainFun B₁ '' padTo (ℓ₁ + ℓ₂) P' :=
      fun y hy => ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hl1 := hd.1.lgv_eq_of_lgv_eq (hm y hy) (hm y' hy') hl
    have hf : ∀ y ∈ P', D.chainFun B₁ (padPt (ℓ₁ + ℓ₂) y) ∘ eL N ℓ₁ ℓ₂ =
        D.chainFun (ρ₁.inst u) (padPt ℓ₁ y) := fun y hy => by
      rw [hf1 _ ⟨y, hy, rfl⟩, padPt_comp_eL]
    have hl2 : D.lgv (D.chainFun (ρ₁.inst u) (padPt ℓ₁ y)) =
        D.lgv (D.chainFun (ρ₁.inst u) (padPt ℓ₁ y')) := by
      rw [← hf y hy, ← hf y' hy', lgv_comp, lgv_comp, hl1]
    exact hcontr c hc y hy y' hy' hl2

theorem comb_W_right {P' : Set (Fin N → M)} {τ' : M → (Fin N → M) → (Fin m → M) → M} {w0 : M}
    {u : Fin 1 → M} (hu₁ : u ∉ W₁) (hu₂ : u ∈ W₂) (h₂ : ρ₂.W P' τ' w0 u) :
    (comb ρ₁ ρ₂ W₁ W₂ hW₁ hW₂).W P' τ' w0 u := by
  obtain ⟨hlg, hgeo0, hcov, hcontr⟩ := h₂
  rw [famGeoValid_iff, fib_fam0] at hgeo0
  have hgeo : D.GeoValid (padTo ℓ₂ P') (ρ₂.inst u) := hgeo0
  have hu : u ∈ W₂ \ W₁ := ⟨hu₂, hu₁⟩
  set ds : List (SComp M (N + (ℓ₁ + ℓ₂))) := List.ofFn fun k : Fin ℓ₁ =>
    ⟨eL N ℓ₁ ℓ₂ (ρ₁.comps k).coord, Fin.natAdd N (Fin.castAdd ℓ₂ k), ∅, fun _ => 0⟩ with hds
  set B₂ := (ρ₂.inst u).map (liftComp (eR N ℓ₁ ℓ₂)) with hB₂
  have hinst : (comb ρ₁ ρ₂ W₁ W₂ hW₁ hW₂).inst u = ds ++ B₂ := by
    rw [comb_inst]
    congr 1
    · rw [hds]
      congr 1
      funext k
      exact guardC_at_nmem hu₁
    · rw [hB₂, inst, list, List.map_ofFn, List.map_ofFn]
      congr 1
      funext k
      exact guardC_at_mem hu (by rw [ρ₂.slot_eq, eR_natAdd])
  have hcorr0 : D.Corresp (eR N ℓ₁ ℓ₂) (padTo (ℓ₁ + ℓ₂) P') (padTo ℓ₂ P') :=
    corresp_pad_block (eR_injective N ℓ₁ ℓ₂) P' padPt_comp_eR padPt_not_range_eR
  have hdsc : ∀ d ∈ ds, d.locus = ∅ ∧ d.slot ≠ d.coord ∧
      d.slot ∉ Set.range (eR N ℓ₁ ℓ₂) ∧ ∀ z z', d.focus z = d.focus z' := by
    intro d hd
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hd
    refine ⟨rfl, fun h => ρ₁.hne k ?_, natAdd_castAdd_not_mem_eR N ℓ₁ ℓ₂ k, fun _ _ => rfl⟩
    apply eL_injective N ℓ₁ ℓ₂
    rw [eL_natAdd]; exact h.symm
  have hdnd : (ds.map SComp.slot).Nodup := by
    rw [hds, List.map_ofFn]
    refine List.nodup_ofFn.mpr fun a b h => ?_
    simpa [Fin.ext_iff] using h
  have hdz : ∀ d ∈ ds, ∀ z ∈ padTo (ℓ₁ + ℓ₂) P', z d.slot = 0 := by
    rintro d hd _ ⟨y, -, rfl⟩
    exact padPt_not_range_eR _ (hdsc d hd).2.2.1 y
  obtain ⟨hvd, hcd, hfd⟩ := dummies_geoValid ds hcorr0 hdsc hdnd hdz
  obtain ⟨hv2, -, hf2⟩ := hcd.geoValid_liftChain hgeo
  have hgeoC : D.GeoValid (padTo (ℓ₁ + ℓ₂) P') ((comb ρ₁ ρ₂ W₁ W₂ hW₁ hW₂).inst u) := by
    rw [hinst, geoValid_append]; exact ⟨hvd, hv2⟩
  have hlen : ds.length = ℓ₁ := by rw [hds, List.length_ofFn]
  refine ⟨hlg, ?_, ?_, ?_⟩
  · rw [famGeoValid_iff, fib_fam0]; exact hgeoC
  · intro q z hz hzH
    revert hz hzH
    refine Fin.addCases (fun k => ?_) (fun k => ?_) q
    · intro hz
      have hc : (comb ρ₁ ρ₂ W₁ W₂ hW₁ hW₂).comps (Fin.castAdd ℓ₂ k) =
          guardC W₁ (eL N ℓ₁ ℓ₂) (Fin.natAdd N (Fin.castAdd ℓ₂ k)) (ρ₁.comps k) := by
        simp [comb]
      rw [hc] at hz
      exact absurd hz.1 hu₁
    · intro hz hzH
      have hc : (comb ρ₁ ρ₂ W₁ W₂ hW₁ hW₂).comps (Fin.natAdd ℓ₁ k) =
          guardC (W₂ \ W₁) (eR N ℓ₁ ℓ₂) (Fin.natAdd N (Fin.natAdd ℓ₁ k)) (ρ₂.comps k) := by
        simp [comb]
      have hat : ((comb ρ₁ ρ₂ W₁ W₂ hW₁ hW₂).comps (Fin.natAdd ℓ₁ k)).at' u =
          liftComp (eR N ℓ₁ ℓ₂) ((ρ₂.comps k).at' u) := by
        rw [hc]; exact guardC_at_mem hu (by rw [ρ₂.slot_eq, eR_natAdd])
      have himg : fib ((comb ρ₁ ρ₂ W₁ W₂ hW₁ hW₂).img P' (Fin.natAdd ℓ₁ k : ℕ)) u =
          D.chainFun (((ρ₂.inst u).take k).map (liftComp (eR N ℓ₁ ℓ₂))) ''
            (D.chainFun ds '' padTo (ℓ₁ + ℓ₂) P') := by
        rw [fib_comb_img, hinst, Fin.val_natAdd, List.take_append,
          List.take_of_length_le (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left, hB₂,
          List.map_take, Set.image_image]
        congr 1
        funext z
        rw [chainFun_append]
      have hcorr := (hcd.geoValid_liftChain (hgeo.take k)).2.1
      rw [himg] at hzH
      have hzl : z ∘ eR N ℓ₁ ℓ₂ ∈ fib (ρ₂.comps k).loc u := by
        have := hz
        rw [hc] at this
        exact this.2
      have hzH' : z ∘ eR N ℓ₁ ℓ₂ ∈ D.rvHull (fib (ρ₂.img P' k) u) := by
        rw [fib_img]
        obtain ⟨x, hx, -, hze⟩ := hcorr.mem_rvHull_comp hzH
        exact hullPolydisc_subset (hcorr.maps x hx) hze
      obtain ⟨o, ho, hw⟩ := hcov k _ hzl hzH'
      refine ⟨o.lift (eR N ℓ₁ ℓ₂), ?_, ?_⟩
      · simp only [comb, Fin.append_right]; exact List.mem_map_of_mem ho
      · rw [hat, himg]
        rw [fib_img] at hw
        exact optWorks_lift hcorr hzH hw
  · intro c hc y hy y' hy' hl
    rw [hinst, chainFun_append, chainFun_append] at hl
    have hm : ∀ y ∈ P', D.chainFun ds (padPt (ℓ₁ + ℓ₂) y) ∈ D.chainFun ds '' padTo (ℓ₁ + ℓ₂) P' :=
      fun y hy => ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hf : ∀ y ∈ P', D.chainFun B₂ (D.chainFun ds (padPt (ℓ₁ + ℓ₂) y)) ∘ eR N ℓ₁ ℓ₂ =
        D.chainFun (ρ₂.inst u) (padPt ℓ₂ y) := fun y hy => by
      rw [hB₂, hf2 _ (hm y hy), hfd _ ⟨y, hy, rfl⟩, padPt_comp_eR]
    have hl2 : D.lgv (D.chainFun (ρ₂.inst u) (padPt ℓ₂ y)) =
        D.lgv (D.chainFun (ρ₂.inst u) (padPt ℓ₂ y')) := by
      rw [← hf y hy, ← hf y' hy', lgv_comp, lgv_comp, hl]
    exact hcontr c hc y hy y' hy' hl2

theorem comb_W {P' : Set (Fin N → M)} {τ' : M → (Fin N → M) → (Fin m → M) → M} {w0 : M}
    (h₁ : ∀ u ∈ W₁, ρ₁.W P' τ' w0 u) (h₂ : ∀ u ∈ W₂, ρ₂.W P' τ' w0 u) :
    ∀ u ∈ W₁ ∪ W₂, (comb ρ₁ ρ₂ W₁ W₂ hW₁ hW₂).W P' τ' w0 u := by
  rintro u (hu | hu)
  · exact comb_W_left hu (h₁ u hu)
  · by_cases hu₁ : u ∈ W₁
    · exact comb_W_left hu₁ (h₁ u hu₁)
    · exact comb_W_right hu₁ hu (h₂ u hu)

end Sch

/-- The scheme of length `0`. -/
@[expose] def Sch.empty (N : ℕ) : D.Sch S N 0 :=
  ⟨Fin.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0,
    Fin.elim0⟩

/-- **One scheme works on the whole `rv`-disc.** -/
theorem exists_sch_global (H : D.Hyp38 S) {N m : ℕ} {P' : Set (Fin N → M)}
    (hP' : D.TKDef S P') {τ' : M → (Fin N → M) → (Fin m → M) → M}
    (hτ' : D.TKFun1 S fun v : (Fin 1 ⊕ Fin N) ⊕ Fin m → M =>
      τ' (v (Sum.inl (Sum.inl 0))) (v ∘ Sum.inl ∘ Sum.inr) (v ∘ Sum.inr))
    {w0 : M} (hdisc : D.TKDef S {v : Fin 1 → M | D.lg (v 0) = w0})
    (hex : ∀ a, D.lg a = w0 → ∃ ℓ, ∃ ρ : D.Sch S N ℓ, ρ.W P' τ' w0 (fun _ => a)) :
    ∃ ℓ, ∃ ρ : D.Sch S N ℓ, ∀ a, D.lg a = w0 → ρ.W P' τ' w0 (fun _ => a) := by
  obtain ⟨p, ℓs, ρs, hcov⟩ := exists_finite_schs H hP' hτ' hdisc hex
  -- combine the schemes of a list one by one
  have key : ∀ l : List (Σ ℓ, D.Sch S N ℓ), ∃ ℓ, ∃ ρ : D.Sch S N ℓ,
      ∀ u, (∃ x ∈ l, x.2.W P' τ' w0 u) → ρ.W P' τ' w0 u := by
    intro l
    induction l with
    | nil => exact ⟨0, Sch.empty N, fun u ⟨x, hx, _⟩ => absurd hx List.not_mem_nil⟩
    | cons x l ih =>
      obtain ⟨ℓ', ρ', hρ'⟩ := ih
      refine ⟨x.1 + ℓ', Sch.comb x.2 ρ' {u | x.2.W P' τ' w0 u} {u | ρ'.W P' τ' w0 u}
        (x.2.tkDef_W hP' hτ' hdisc) (ρ'.tkDef_W hP' hτ' hdisc), fun u ⟨y, hy, hw⟩ => ?_⟩
      refine Sch.comb_W (fun u h => h) (fun u h => h) u ?_
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inl hw
      · exact Or.inr (hρ' u ⟨y, hy, hw⟩)
  obtain ⟨ℓ, ρ, hρ⟩ := key (List.ofFn fun j => ⟨ℓs j, ρs j⟩)
  refine ⟨ℓ, ρ, fun a ha => hρ _ ?_⟩
  obtain ⟨j, hj⟩ := hcov a ha
  exact ⟨⟨ℓs j, ρs j⟩, List.mem_ofFn.mpr ⟨j, rfl⟩, hj⟩

end TKVFModel

end PseudoExp.Section2
