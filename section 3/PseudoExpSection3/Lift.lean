module

public import PseudoExpSection3.KeyLemma4

/-!
# Lifting special bijections to a larger ambient arity

A special bijection of length `ℓ` on `A ⊆ VF^K` acts on `A × {0}^ℓ`. To compose it with a special
bijection on its image, which needs further slots, it is lifted to `A × {0}^{ℓ + t}`: each
component is relabelled along the embedding `Fin K → Fin (K + t)`, and the new coordinates stay `0`.

* `liftComp e c`: the component `c` relabelled along `e`; its locus and focus read the `e`-part.
* `Corresp.geoComp_liftComp`, `Corresp.isComp_liftComp`: the conditions of Definition 3.2 pass to
  the lifted component on a corresponding piece.
* `valid_liftPad`: a chain valid on `X` lifts to a chain valid on `padTo t X`, acting in the same
  way on the first `K` coordinates.
-/

public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 Calc

universe u

/-- A component relabelled along a coordinate embedding. -/
@[expose] def liftComp {M : Type*} {K K' : ℕ} (e : Fin K → Fin K') (c : SComp M K) : SComp M K' where
  coord := e c.coord
  slot := e c.slot
  locus := {z | z ∘ e ∈ c.locus}
  focus := fun z => c.focus (z ∘ e)

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] {D : SignedValuedData M}

open Classical

variable {K K' : ℕ} {e : Fin K → Fin K'} {X' : Set (Fin K' → M)} {X : Set (Fin K → M)}

theorem Corresp.mem_rvHull_comp (h : D.Corresp e X' X) {z : Fin K' → M} (hz : z ∈ D.rvHull X') :
    ∃ x ∈ X', z ∈ D.hullPolydisc X' x ∧ z ∘ e ∈ D.hullPolydisc X (x ∘ e) := by
  obtain ⟨x, hx, hzx, hfr⟩ := hz
  have hzp : z ∈ D.hullPolydisc X' x := ⟨hzx, hfr⟩
  exact ⟨x, hx, hzp, ((h.mem_hullPolydisc_iff hx z).mp hzp).1⟩

theorem compFun_liftComp (he : Function.Injective e) (c : SComp M K) (z : Fin K' → M) :
    D.compFun (liftComp e c) z ∘ e = D.compFun c (z ∘ e) := by
  funext j
  simp only [Function.comp_apply, compFun, liftComp]
  by_cases hjs : j = c.slot
  · subst hjs; simp
  rw [Function.update_of_ne (fun h' => hjs (he h')), Function.update_of_ne hjs]
  by_cases hjc : j = c.coord
  · subst hjc
    simp only [Function.update_self]
    split_ifs <;> rfl
  · rw [Function.update_of_ne (fun h' => hjc (he h')), Function.update_of_ne hjc]; rfl

theorem compFun_liftComp_extra (c : SComp M K) (z : Fin K' → M) {q : Fin K'}
    (hq : q ∉ Set.range e) : D.compFun (liftComp e c) z q = z q := by
  have hqc : q ≠ (liftComp e c).coord := fun h' => hq ⟨_, h'.symm⟩
  have hqs : q ≠ (liftComp e c).slot := fun h' => hq ⟨_, h'.symm⟩
  exact compFun_of_ne _ z hqc hqs

theorem chainFun_liftComp_extra (cs : List (SComp M K)) (z : Fin K' → M) {q : Fin K'}
    (hq : q ∉ Set.range e) : D.chainFun (cs.map (liftComp e)) z q = z q := by
  induction cs generalizing z with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, chainFun_cons]
    rw [ih, compFun_liftComp_extra c z hq]

/-- The geometric conditions of Definition 3.2 pass to the lifted component. -/
theorem Corresp.geoComp_liftComp (h : D.Corresp e X' X) {c : SComp M K} (hc : D.GeoComp X c) :
    D.GeoComp X' (liftComp e c) where
  slot_ne := fun h' => hc.slot_ne (h.inj h')
  slot_zero := fun z hz => hc.slot_zero (z ∘ e) (h.maps z hz)
  locus_sat := by
    intro z hz hzH z' hz'
    obtain ⟨x, hx, hzp, hze⟩ := h.mem_rvHull_comp hzH
    have hzeH : z ∘ e ∈ D.rvHull X := hullPolydisc_subset (h.maps x hx) hze
    have hpe : D.hullPolydisc X' z = D.hullPolydisc X' x := hullPolydisc_congr X' hzp.1
    rw [hpe] at hz'
    have hz'e := ((h.mem_hullPolydisc_iff hx z').mp hz').1
    have := hc.locus_sat _ hz hzeH
    rw [hullPolydisc_congr X ((h.mem_hullPolydisc_iff hx z).mp hzp).1.1] at this
    exact this hz'e
  not_frozen := by
    intro z hz hzH hfr
    obtain ⟨x, hx, hzp, hze⟩ := h.mem_rvHull_comp hzH
    have hzeH : z ∘ e ∈ D.rvHull X := hullPolydisc_subset (h.maps x hx) hze
    apply hc.not_frozen _ hz hzeH
    have e1 : D.lgv (z ∘ e) = D.lgv (x ∘ e) := ((h.mem_hullPolydisc_iff hx z).mp hzp).1.1
    rw [e1, ← h.frozen_iff hx]
    rwa [← hzp.1]
  focus_dep := by
    intro z z' hzz hl
    refine hc.focus_dep _ _ (fun j hj hs => hzz (e j) (fun h' => hj (h.inj h'))
      (fun h' => hs (h.inj h'))) hl
  focus_mem := by
    intro z hz hzH
    obtain ⟨x, hx, -, hze⟩ := h.mem_rvHull_comp hzH
    exact hc.focus_mem _ hz (hullPolydisc_subset (h.maps x hx) hze)

/-- The correspondence passes to the images under a lifted component. -/
theorem Corresp.image_liftComp (h : D.Corresp e X' X) {c : SComp M K} (hc : D.GeoComp X c) :
    D.Corresp e (D.compFun (liftComp e c) '' X') (D.compFun c '' X) where
  inj := h.inj
  maps := by
    rintro _ ⟨z, hz, rfl⟩
    rw [compFun_liftComp h.inj]; exact Set.mem_image_of_mem _ (h.maps z hz)
  onto := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := h.onto y hy
    exact ⟨_, Set.mem_image_of_mem _ hz, compFun_liftComp h.inj c z⟩
  extra_kΔ := by
    rintro _ ⟨z, hz, rfl⟩ q hq
    rw [compFun_liftComp_extra c z hq]; exact h.extra_kΔ z hz q hq
  extra_det := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ hl q hq
    rw [compFun_liftComp_extra c z hq, compFun_liftComp_extra c z' hq]
    rw [compFun_liftComp h.inj, compFun_liftComp h.inj] at hl
    exact h.extra_det z hz z' hz' (hc.lgv_eq_of_lgv_compFun_eq (h.maps z hz) (h.maps z' hz') hl)
      q hq

end SignedValuedData

namespace TKVFModel

open SignedValuedData

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M] {D : TKVFModel hT hexp M}

open Classical

variable {K K' : ℕ} {e : Fin K → Fin K'} {X' : Set (Fin K' → M)} {X : Set (Fin K → M)}

/-- The conditions of Definition 3.2 over `S` pass to the lifted component. -/
theorem Corresp.isComp_liftComp {S : Set M} (h : D.Corresp e X' X) {c : SComp M K}
    (hc : D.IsComp S X c) : D.IsComp S X' (liftComp e c) where
  toGeoComp := h.geoComp_liftComp hc.toGeoComp
  def_locus := hc.def_locus.preimage_comp e
  def_focus := by
    let f : Fin (K + 1) → Fin (K' + 1) := Fin.lastCases (Fin.last K') (fun i => Fin.castSucc (e i))
    refine (hc.def_focus.preimage_comp f).congr ?_
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, liftComp]
    have e1 : (w ∘ f) (Fin.last K) = w (Fin.last K') := by simp [f]
    have e2 : Fin.init (w ∘ f) = Fin.init w ∘ e := by funext i; simp [f, Fin.init]
    rw [e1, e2]
  local_def := by
    intro z hz hzH
    obtain ⟨x, hx, hzp, hze⟩ := h.mem_rvHull_comp hzH
    have hzeH : z ∘ e ∈ D.rvHull X := hullPolydisc_subset (h.maps x hx) hze
    obtain ⟨μ, h1, h2, h3, h4⟩ := hc.local_def (z ∘ e) hz hzeH
    have hpz : D.hullPolydisc X' z = D.hullPolydisc X' x := hullPolydisc_congr X' hzp.1
    have hpze : D.hullPolydisc X (z ∘ e) = D.hullPolydisc X (x ∘ e) :=
      hullPolydisc_congr X ((h.mem_hullPolydisc_iff hx z).mp hzp).1.1
    -- membership in the polydisc of `z`, through the correspondence
    have hmem : ∀ y, y ∈ D.hullPolydisc X' z ↔
        y ∘ e ∈ D.hullPolydisc X (z ∘ e) ∧ ∀ q, q ∉ Set.range e → y q = z q := by
      intro y
      rw [hpz, hpze, h.mem_hullPolydisc_iff hx y]
      refine and_congr_right fun _ => forall_congr' fun q => imp_congr_right fun hq => ?_
      rw [((h.mem_hullPolydisc_iff hx z).mp hzp).2 q hq]
    refine ⟨fun y => μ (y ∘ e), fun y hy => ?_, fun y hy => ?_, fun y hy y' hy' hyy' => ?_, ?_⟩
    · exact h1 (y ∘ e) ⟨((hmem y).mp hy.1).1, h.maps y hy.2⟩
    · exact h2 (y ∘ e) ((hmem y).mp hy).1
    · exact h3 _ ((hmem y).mp hy).1 _ ((hmem y').mp hy').1
        (fun j hj => hyy' (e j) (fun h' => hj (h.inj h')))
    · -- the graph, through the correspondence
      set P := S ∪ D.KΔof S (D.lgv z)
      have hmono : D.KΔof S (D.lgv (z ∘ e)) ⊆ D.KΔof S (D.lgv z) :=
        KΔof_mono fun i => Or.inr ⟨e i, rfl⟩
      have h4' := h4.mono (Set.union_subset_union_right S hmono)
      let Φ : (Fin (K' + 1) → M) → (Fin (K + 1) → M) := fun w =>
        Fin.snoc (Fin.init w ∘ e) (w (Fin.last K'))
      have hΦ : D.CFunV P Φ := cFunV_of_coords fun a => by
        refine Fin.lastCases ?_ (fun b => ?_) a
        · exact (cFun1_var (Fin.last K')).congr fun w => by simp [Φ]
        · exact (cFun1_var (Fin.castSucc (e b))).congr fun w => by simp [Φ, Fin.init]
      have hext : D.CDefOn P (⋂ q : {q : Fin K' // q ∉ Set.range e},
          {w : Fin (K' + 1) → M | w (Fin.castSucc q.1) = z q.1}) := by
        let _ := convexStructure D.valuationSubring L
        refine Set.definable_iInter_of_finite fun q => ?_
        have hzq : z q.1 ∈ P := by
          refine Or.inr ?_
          have hk : D.lg (z q.1) = z q.1 := by
            rw [((h.mem_hullPolydisc_iff hx z).mp hzp).2 q.1 q.2]
            exact h.extra_kΔ x hx q.1 q.2
          rw [← hk]; exact mem_KΔof (D.lgv_mem_KΔ z) q.1
        exact definable_eq_const _ hzq
      refine ((hΦ.preimage' h4').inter hext).congr ?_
      ext w
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter, Φ,
        Fin.init_snoc, Fin.snoc_last, hmem]
      constructor
      · rintro ⟨⟨h5, h6⟩, h7⟩; exact ⟨⟨h5, fun q hq => h7 ⟨q, hq⟩⟩, h6⟩
      · rintro ⟨⟨h5, h7⟩, h6⟩; exact ⟨⟨h5, h6⟩, fun q => h7 q.1 q.2⟩

/-- A chain valid on `X` lifts along a correspondence. -/
theorem Corresp.valid_liftChain {S : Set M} (h : D.Corresp e X' X) {cs : List (SComp M K)}
    (hcs : D.Valid S X cs) :
    D.Valid S X' (cs.map (liftComp e)) ∧
      ∀ z ∈ X', D.chainFun (cs.map (liftComp e)) z ∘ e = D.chainFun cs (z ∘ e) := by
  induction cs generalizing X' X with
  | nil => exact ⟨trivial, fun z _ => rfl⟩
  | cons c cs ih =>
    obtain ⟨hc, hrest⟩ := hcs
    obtain ⟨hv, hf⟩ := ih (h.image_liftComp hc.toGeoComp) hrest
    refine ⟨⟨Corresp.isComp_liftComp h hc, hv⟩, fun z hz => ?_⟩
    simp only [List.map_cons, chainFun_cons]
    rw [hf _ ⟨z, hz, rfl⟩, compFun_liftComp h.inj]

/-! ### Padding with zero coordinates -/

theorem corresp_padTo (X : Set (Fin K → M)) (t : ℕ) :
    D.Corresp (Fin.castAdd t) (padTo t X) X where
  inj := Fin.castAdd_injective K t
  maps := by rintro _ ⟨x, hx, rfl⟩; convert hx using 1; funext i; simp [padPt]
  onto := by
    intro x hx
    exact ⟨padPt t x, ⟨x, hx, rfl⟩, by funext i; simp [padPt]⟩
  extra_kΔ := by
    rintro _ ⟨x, -, rfl⟩ q hq
    refine Fin.addCases (motive := fun q => q ∉ Set.range (Fin.castAdd t) →
      D.lg (padPt t x q) = padPt t x q) (fun i hi => absurd ⟨i, rfl⟩ hi) (fun k _ => ?_) q hq
    simp [padPt, D.lg_zero]
  extra_det := by
    rintro _ ⟨x, -, rfl⟩ _ ⟨x', -, rfl⟩ - q hq
    refine Fin.addCases (motive := fun q => q ∉ Set.range (Fin.castAdd t) →
      padPt t x q = padPt t x' q) (fun i hi => absurd ⟨i, rfl⟩ hi) (fun k _ => ?_) q hq
    simp [padPt]

/-- **Lifting a special bijection to a larger ambient arity**: a chain valid on `X` gives a chain
valid on `X × {0}^t`, acting in the same way on the first coordinates. -/
theorem valid_liftPad {S : Set M} {cs : List (SComp M K)} (hcs : D.Valid S X cs) (t : ℕ) :
    D.Valid S (padTo t X) (cs.map (liftComp (Fin.castAdd t))) ∧
      ∀ x ∈ X, D.chainFun (cs.map (liftComp (Fin.castAdd t))) (padPt t x) =
        padPt t (D.chainFun cs x) := by
  obtain ⟨hv, hf⟩ := Corresp.valid_liftChain (corresp_padTo (D := D) X t) hcs
  refine ⟨hv, fun x hx => ?_⟩
  have h1 := hf (padPt t x) ⟨x, hx, rfl⟩
  have hpx : padPt t x ∘ Fin.castAdd t = x := by funext i; simp [padPt]
  rw [hpx] at h1
  funext q
  refine Fin.addCases (fun i => ?_) (fun k => ?_) q
  · have := congrFun h1 i
    simpa [padPt] using this
  · -- the new coordinates are never written
    rw [chainFun_liftComp_extra (D := D.toSignedValuedData) cs _ (q := Fin.natAdd K k)
      (fun ⟨i, hi⟩ => by
        have := congrArg Fin.val hi
        simp at this
        omega)]
    simp [padPt]

end TKVFModel

end PseudoExp.Section2
