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

end TKVFModel

end PseudoExp.Section2
