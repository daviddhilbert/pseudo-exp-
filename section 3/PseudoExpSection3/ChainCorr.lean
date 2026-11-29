module

public import PseudoExpSection3.Correspond

/-!
# Corrected chains: invariance and correspondence

* `corrChain_eqOn_of_geoValid`: correcting the components of a chain that is already valid changes
  nothing on its domain.
* `FiberSat.chainFun_corrChain`: a corrected chain acts on a union of fibers as the chain corrected
  against that union.
* `Corresp.chainFun_corrChain`: corrected chains with corresponding raw data act the same on
  corresponding pieces.
-/

public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

/-- The raw data of a component. -/
@[expose] def SComp.toRaw {M : Type*} {N : ℕ} (c : SComp M N) : RawComp M N :=
  ⟨c.coord, c.slot, c.locus, c.focus⟩

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] {D : SignedValuedData M}

open Classical

/-! ### A valid chain is unchanged by correction -/

theorem corrChain_eqOn_of_geoValid {N : ℕ} {Y : Set (Fin N → M)} {cs : List (SComp M N)}
    (h : D.GeoValid Y cs) :
    ∀ z ∈ Y, D.chainFun (D.corrChain Y (cs.map SComp.toRaw)) z = D.chainFun cs z := by
  induction cs generalizing Y with
  | nil => intro z _; rfl
  | cons c cs ih =>
    obtain ⟨hc, hcs⟩ := h
    have heq := compFun_corrComp_eqOn (L := c.locus) (F := c.focus) hc
      (fun _ _ => Iff.rfl) (fun _ _ _ => rfl)
    have himg : D.compFun (D.corrComp Y c.coord c.slot c.locus c.focus) '' Y =
        D.compFun c '' Y := Set.image_congr heq
    intro z hz
    simp only [List.map_cons, corrChain, chainFun_cons, SComp.toRaw]
    rw [heq hz]
    rw [himg]
    exact ih hcs _ (Set.mem_image_of_mem _ hz)

/-! ### Unions of fibers along corrected chains -/

theorem FiberSat.image_compFun {N : ℕ} {X X' : Set (Fin N → M)} (h : D.FiberSat X X')
    {c : SComp M N} (hc : D.GeoComp X c) :
    D.FiberSat (D.compFun c '' X) (D.compFun c '' X') := by
  refine ⟨Set.image_mono h.1, ?_⟩
  rintro _ ⟨z, hz, rfl⟩ _ ⟨x, hx, rfl⟩ hl
  have := hc.lgv_eq_of_lgv_compFun_eq hz (h.1 hx) hl
  exact Set.mem_image_of_mem _ (h.2 z hz x hx this)

/-- A corrected chain acts on a union of fibers as the chain corrected against it. -/
theorem FiberSat.chainFun_corrChain {N : ℕ} {X X' : Set (Fin N → M)} (h : D.FiberSat X X')
    {rs : List (RawComp M N)} (hnd : (rs.map RawComp.slot).Nodup)
    (hsi : ∀ r ∈ rs, r.slot ≠ r.coord) (hz : ∀ r ∈ rs, ∀ z ∈ X, z r.slot = 0) :
    ∀ z ∈ X', D.chainFun (D.corrChain X rs) z = D.chainFun (D.corrChain X' rs) z := by
  induction rs generalizing X X' with
  | nil => intro z _; rfl
  | cons r rs ih =>
    intro z hz'
    simp only [corrChain, chainFun_cons]
    have hstep := h.compFun_corrComp r.coord r.slot r.locus r.focus hz'
    rw [hstep]
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have hr : r ∈ r :: rs := List.mem_cons_self ..
    have hc : D.GeoComp X (D.corrComp X r.coord r.slot r.locus r.focus) :=
      geoComp_corrComp (hsi r hr) (hz r hr)
    -- the images of the two corrected components agree on `X'`
    have himg : D.compFun (D.corrComp X r.coord r.slot r.locus r.focus) '' X' =
        D.compFun (D.corrComp X' r.coord r.slot r.locus r.focus) '' X' :=
      Set.image_congr fun y hy => h.compFun_corrComp r.coord r.slot r.locus r.focus hy
    have h' : D.FiberSat (D.compFun (D.corrComp X r.coord r.slot r.locus r.focus) '' X)
        (D.compFun (D.corrComp X' r.coord r.slot r.locus r.focus) '' X') := by
      rw [← himg]; exact h.image_compFun hc
    exact ih h' hnd.2 (fun r' hr' => hsi r' (List.mem_cons_of_mem _ hr'))
      (fun r' hr' => compFun_corrComp_zero (hz r' (List.mem_cons_of_mem _ hr'))
        (fun h'' => hnd.1 ⟨r', hr', h''⟩)) _ ⟨z, hz', rfl⟩

/-! ### Corresponding raw chains -/

variable {N₀ N : ℕ} {e : Fin N₀ → Fin N}

/-- Raw chains corresponding through `e` on the points of `H`. -/
@[expose] def RawChainCorresp (e : Fin N₀ → Fin N) (H : Set (Fin N → M)) :
    List (RawComp M N) → List (RawComp M N₀) → Prop
  | [], [] => True
  | r' :: rs', r :: rs => (r'.coord = e r.coord ∧ r'.slot = e r.slot ∧
      ∀ z ∈ H, (z ∈ r'.locus ↔ z ∘ e ∈ r.locus) ∧ r'.focus z = r.focus (z ∘ e)) ∧
      RawChainCorresp e H rs' rs
  | _, _ => False

/-- **Corrected chains with corresponding raw data act the same on corresponding pieces**, as long
as the hulls of the stage sets stay inside `H`. Here this is guaranteed by coordinates `Q` that are
constant `KΔ`-coordinates on `X'`, are never written, and define `H`. -/
theorem Corresp.chainFun_corrChain {X' : Set (Fin N → M)} {Y' : Set (Fin N₀ → M)}
    (h : D.Corresp e X' Y') {Q : Set (Fin N)} {d : Fin N → M}
    {rs' : List (RawComp M N)} {rs : List (RawComp M N₀)}
    (hcor : RawChainCorresp e {z | ∀ q ∈ Q, z q = d q} rs' rs)
    (hQ : ∀ z ∈ X', ∀ q ∈ Q, z q = d q) (hQd : ∀ q ∈ Q, D.lg (d q) = d q)
    (hQs : ∀ r ∈ rs', r.slot ∉ Q)
    (hnd : (rs.map RawComp.slot).Nodup) (hsi : ∀ r ∈ rs, r.slot ≠ r.coord)
    (hz : ∀ r ∈ rs, ∀ y ∈ Y', y r.slot = 0) :
    ∀ z ∈ X', D.chainFun (D.corrChain X' rs') z ∘ e = D.chainFun (D.corrChain Y' rs) (z ∘ e) := by
  induction rs generalizing rs' X' Y' with
  | nil =>
    cases rs' with
    | nil => intro z _; rfl
    | cons _ _ => exact absurd hcor (by simp [RawChainCorresp])
  | cons r rs ih =>
    cases rs' with
    | nil => exact absurd hcor (by simp [RawChainCorresp])
    | cons r' rs' =>
      obtain ⟨⟨hco, hsl, hlf⟩, hrest⟩ := hcor
      have hr : r ∈ r :: rs := List.mem_cons_self ..
      have hr' : r' ∈ r' :: rs' := List.mem_cons_self ..
      -- the hull of `X'` lies in `H`
      have hH : ∀ z ∈ D.rvHull X', ∀ q ∈ Q, z q = d q := by
        rintro z ⟨x, hx, hzx, hfr⟩ q hq
        have hqf : q ∈ D.frozen X' (D.lgv x) := by
          intro y hy _
          rw [hQ y hy q hq]
          show d q = D.lg (x q); rw [hQ x hx q hq, hQd q hq]
        rw [hfr q hqf]; show D.lg (x q) = d q; rw [hQ x hx q hq, hQd q hq]
      have hraw : D.RawCorresp e X' r' r :=
        ⟨hco, hsl, fun z hzH => (hlf z (hH z hzH)).1, fun z hzH => (hlf z (hH z hzH)).2⟩
      have hs' : ∀ z ∈ X', z r'.slot = 0 := by
        intro z hz'
        rw [hsl]
        exact hz r hr _ (h.maps z hz')
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      have hstep := fun {z} (hz' : z ∈ X') => h.compFun_corrComp hraw hs' (hz r hr) (hsi r hr) hz'
      have himg := h.image_corrComp hraw hs' (hz r hr) (hsi r hr)
      intro z hz'
      simp only [corrChain, chainFun_cons]
      rw [← (hstep hz').1]
      refine ih himg hrest ?_ (fun r'' hr'' => hQs r'' (List.mem_cons_of_mem _ hr'')) hnd.2
        (fun r'' hr'' => hsi r'' (List.mem_cons_of_mem _ hr''))
        (fun r'' hr'' => compFun_corrComp_zero (hz r'' (List.mem_cons_of_mem _ hr''))
          (fun h'' => hnd.1 ⟨r'', hr'', h''⟩)) _ (Set.mem_image_of_mem _ hz')
      rintro _ ⟨y, hy, rfl⟩ q hq
      have hqs : q ≠ r'.slot := fun h'' => hQs r' hr' (h'' ▸ hq)
      by_cases hqc : q = r'.coord
      · -- a constant `KΔ`-coordinate is frozen, so it is not moved
        have hnot : y ∉ (D.corrComp X' r'.coord r'.slot r'.locus r'.focus).locus := by
          rintro ⟨-, hcond⟩
          apply (hcond (D.subset_rvHull X' hy)).2.1
          rw [← hqc]
          intro y' hy' _
          rw [hQ y' hy' q hq]
          show d q = D.lg (y q); rw [hQ y hy q hq, hQd q hq]
        have hsl' : (D.corrComp X' r'.coord r'.slot r'.locus r'.focus).slot ≠
            (D.corrComp X' r'.coord r'.slot r'.locus r'.focus).coord := fun h'' => hqs (hqc.trans h''.symm)
        have := compFun_coord_of_not_mem (D := D) _ hsl' hnot
        rw [hqc]
        refine this.trans ?_
        show y r'.coord = d r'.coord
        rw [← hqc]
        exact hQ y hy q hq
      · rw [compFun_of_ne _ y hqc hqs]
        exact hQ y hy q hq

end SignedValuedData

end PseudoExp.Section2
