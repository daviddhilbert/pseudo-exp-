module

public import PseudoExpSection3.GeoDef
public import PseudoExpSection3.Remark33

/-!
# Corrected components are valid over the base

A corrected component (`corrComp`) satisfies all conditions of Definition 3.2 over `S`, as soon as
the current image, the raw locus and the raw focus are definable over `S`, and the raw focus is,
on each polydisc, `L_TRV`-definable over `S ∪ KΔ` of that polydisc (`isComp_corrComp`). The same
holds for corrected chains (`valid_corrChain`).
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

/-- The local condition on a raw focus: on the polydisc of the hull of `X` through `z`, the
normalized focus is `L_TRV`-definable over `S ∪ KΔ` of that polydisc. -/
@[expose] def LocalFocus (S : Set M) (X : Set (Fin N → M)) (i s : Fin N)
    (F : (Fin N → M) → M) (z : Fin N → M) : Prop :=
  ∃ G : Set (Fin (N + 1) → M), D.CDefOn (S ∪ D.KΔof S (D.lgv z)) G ∧
    ∀ y ∈ D.hullPolydisc X z, ∀ v, (Fin.snoc (D.normz i s y) v : Fin (N + 1) → M) ∈ G ↔
      v = F (D.normz i s y)

/-- **A corrected component is valid** in the sense of Definition 3.2 over `S`. -/
theorem isComp_corrComp {S : Set M} {X : Set (Fin N → M)} {i s : Fin N}
    {Lr : Set (Fin N → M)} {F : (Fin N → M) → M} (hsi : s ≠ i) (hsz : ∀ z ∈ X, z s = 0)
    (hX : D.TKDef S X) (hL : D.TKDef S Lr) (hF : D.TKFun1 S F)
    (hFloc : ∀ z ∈ Lr, z ∈ D.rvHull X → D.LocalFocus S X i s F z) :
    D.IsComp S X (D.corrComp X i s Lr F) where
  toGeoComp := geoComp_corrComp hsi hsz
  def_locus := by
    have hid : D.TKFunV S fun z : Fin N → M => z := tkFunV_comp_map id
    have hl : D.TKFunV S fun v : Fin N ⊕ Fin N → M => v ∘ Sum.inl := tkFunV_comp_map Sum.inl
    have hr : D.TKFunV S fun v : Fin N ⊕ Fin N → M => v ∘ Sum.inr := tkFunV_comp_map Sum.inr
    have hpd := tkDef_mem_hullPolydisc hX hl hr
    have h1 : D.TKDef S {z : Fin N → M | ∀ z', z' ∈ D.hullPolydisc X z → z' ∈ Lr} :=
      tkDef_forall (R := fun z z' => z' ∈ D.hullPolydisc X z → z' ∈ Lr) (hpd.imp (hr.preimage hL))
    have h2 : D.TKDef S {z : Fin N → M | i ∉ D.frozen X (D.lgv z)} :=
      (tkDef_mem_frozen hX i hid.lgv).compl
    have hFn : D.TKFun1 S fun v : Fin N ⊕ Fin N → M => F (D.normz i s (v ∘ Sum.inr)) :=
      hF.comp_vecV ((hr).comp (tkFunV_normz i s))
    have h3 : D.TKDef S {z : Fin N → M | ∀ z', z' ∈ D.hullPolydisc X z →
        D.lg (F (D.normz i s z')) = D.lg (z' i)} :=
      tkDef_forall (R := fun z z' => z' ∈ D.hullPolydisc X z →
        D.lg (F (D.normz i s z')) = D.lg (z' i))
        (hpd.imp (tkDef_eq hFn.lg (tkFun1_var (Sum.inr i)).lg))
    refine (hL.inter ((tkDef_rvHull hX).imp ((h1.inter h2).inter h3))).congr ?_
    ext z
    simp only [corrComp, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc, Set.subset_def]
  def_focus := by
    have hinit : D.TKFunV S fun w : Fin (N + 1) → M => Fin.init w :=
      tkFunV_comp_map Fin.castSucc
    exact tkDef_eq (tkFun1_var (Fin.last N)) (hF.comp_vecV (hinit.comp (tkFunV_normz i s)))
  local_def := by
    rintro z ⟨hzL, hcond⟩ hzH
    obtain ⟨hsub, hnf, hfoc⟩ := hcond hzH
    obtain ⟨G, hG, hGspec⟩ := hFloc z hzL hzH
    set P := S ∪ D.KΔof S (D.lgv z)
    refine ⟨fun y => F (D.normz i s y), fun _ _ => rfl, fun y hy => hfoc y hy,
      fun y hy y' hy' hyy' => ?_, ?_⟩
    · have hl : D.lg (y i) = D.lg (y' i) := (congrFun hy.1 i).trans (congrFun hy'.1 i).symm
      exact congrArg F (normz_eq_of_agree (fun j hj _ => hyy' j hj) hl)
    · -- through the graph `G`
      have hP : ∀ j, D.lgv z j ∈ P := fun j => Or.inr (mem_KΔof (D.lgv_mem_KΔ z) j)
      have h0 : (0 : M) ∈ P := Or.inr (zero_mem_KΔof S _)
      let nz : (Fin N → M) → (Fin N → M) := fun y =>
        Function.update (Function.update y i (D.lgv z i)) s 0
      have hnz : ∀ y ∈ D.hullPolydisc X z, D.normz i s y = nz y := by
        intro y hy
        simp only [normz, nz]
        rw [show D.lg (y i) = D.lgv z i from congrFun hy.1 i]
      let Φ : (Fin (N + 1) → M) → (Fin (N + 1) → M) := fun w => Fin.snoc (nz (Fin.init w)) (w (Fin.last N))
      have hΦ : D.CFunV P Φ := by
        let _ := convexStructure D.valuationSubring L
        refine defFun_of_coords fun j => ?_
        refine Fin.lastCases ?_ (fun j => ?_) j
        · exact (cFun1_var (Fin.last N)).congr fun w => by simp [Φ]
        · by_cases hjs : j = s
          · exact (cFun1_const h0).congr fun w => by
              simp only [Φ, Fin.snoc_castSucc, nz, hjs, Function.update_self]
          by_cases hji : j = i
          · exact (cFun1_const (hP j)).congr fun w => by
              simp only [Φ, Fin.snoc_castSucc, nz]
              rw [Function.update_of_ne hjs, hji, Function.update_self]
          · exact (cFun1_var (Fin.castSucc j)).congr fun w => by
              simp only [Φ, Fin.snoc_castSucc, nz]
              rw [Function.update_of_ne hjs, Function.update_of_ne hji]
              rfl
      have hpd : D.CDefOn P {w : Fin (N + 1) → M | Fin.init w ∈ D.hullPolydisc X z} :=
        (cDefOn_rvPolydisc (fun j => D.lgv_mem_KΔ z j) hP _).preimage_comp Fin.castSucc
      have hGΦ : D.CDefOn P (Φ ⁻¹' G) := by
        let _ := convexStructure D.valuationSubring L
        exact DefFun.preimage hΦ hG
      refine (hpd.inter hGΦ).congr ?_
      ext w
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have := (hGspec _ h1 (w (Fin.last N))).mp (by simpa [Φ, hnz _ h1] using h2)
        exact this
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have := (hGspec _ h1 (w (Fin.last N))).mpr h2
        simpa [Φ, hnz _ h1] using this

/-! ### Corrected chains -/

/-- Coordinates in `Q` carry their own `lg` (they are `KΔ`-coordinates). This is kept by any
component whose slot is outside `Q`. -/
theorem GeoComp.kΔ_coords {A : Set (Fin N → M)} {c : SComp M N} (hc : D.GeoComp A c)
    {Q : Set (Fin N)} (hQ : ∀ y ∈ A, ∀ q ∈ Q, D.lg (y q) = y q) (hs : c.slot ∉ Q) :
    ∀ y ∈ D.compFun c '' A, ∀ q ∈ Q, D.lg (y q) = y q := by
  rintro _ ⟨y, hy, rfl⟩ q hq
  have hqs : q ≠ c.slot := fun h => hs (h ▸ hq)
  by_cases hqc : q = c.coord
  · have hnot : y ∉ c.locus := by
      intro hyc
      apply hc.not_frozen y hyc (D.subset_rvHull A hy)
      intro y' hy' hyy'
      rw [← hqc]
      have h1 := hQ y' hy' q hq
      have h2 : D.lgv y' q = D.lgv y q := congrFun hyy' q
      simp only [lgv] at h2 ⊢
      rw [← h1, h2]
    have := hQ y hy q hq
    rw [hqc] at this
    rw [hqc, compFun_coord_of_not_mem c hc.slot_ne hnot]
    exact this
  · rw [compFun_of_ne c y hqc hqs]
    exact hQ y hy q hq

/-- **A corrected chain is valid** over `S`, given definable raw data whose foci are locally
`L_TRV`-definable on every stage set whose `Q`-coordinates are `KΔ`-coordinates. -/
theorem valid_corrChain {S : Set M} {X : Set (Fin N → M)} {rs : List (RawComp M N)}
    {Q : Set (Fin N)} (hnd : (rs.map RawComp.slot).Nodup) (hsi : ∀ r ∈ rs, r.slot ≠ r.coord)
    (hz : ∀ r ∈ rs, ∀ z ∈ X, z r.slot = 0) (hX : D.TKDef S X)
    (hQX : ∀ y ∈ X, ∀ q ∈ Q, D.lg (y q) = y q) (hQs : ∀ r ∈ rs, r.slot ∉ Q)
    (hdef : ∀ r ∈ rs, D.TKDef S r.locus ∧ D.TKFun1 S r.focus)
    (hloc : ∀ r ∈ rs, ∀ Y : Set (Fin N → M), (∀ y ∈ Y, ∀ q ∈ Q, D.lg (y q) = y q) →
      ∀ z ∈ r.locus, z ∈ D.rvHull Y → D.LocalFocus S Y r.coord r.slot r.focus z) :
    D.Valid S X (D.corrChain X rs) := by
  induction rs generalizing X with
  | nil => trivial
  | cons r rs ih =>
    have hr : r ∈ r :: rs := List.mem_cons_self ..
    have hc := isComp_corrComp (hsi r hr) (hz r hr) hX (hdef r hr).1 (hdef r hr).2
      (fun z hz' hzH => hloc r hr X hQX z hz' hzH)
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    refine ⟨hc, ih hnd.2 (fun r' hr' => hsi r' (List.mem_cons_of_mem _ hr'))
      (fun r' hr' => compFun_corrComp_zero (hz r' (List.mem_cons_of_mem _ hr'))
        (fun h => hnd.1 ⟨r', hr', h⟩))
      ((tkFunV_compFun hc.def_locus ?_).image hX)
      (GeoComp.kΔ_coords hc.toGeoComp hQX (hQs r hr))
      (fun r' hr' => hQs r' (List.mem_cons_of_mem _ hr'))
      (fun r' hr' => hdef r' (List.mem_cons_of_mem _ hr'))
      (fun r' hr' => hloc r' (List.mem_cons_of_mem _ hr'))⟩
    -- the focus of the corrected component is definable
    exact (hdef r hr).2.comp_vecV (tkFunV_normz r.coord r.slot)

end TKVFModel

end PseudoExp.Section2
