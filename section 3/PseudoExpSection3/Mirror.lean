module

public import PseudoExpSection3.Disc

/-!
# The construction in the proof of Lemma 3.9

[Yin I, Lemma 5.10], reproduced in the present setting. Let `f : A → B` be a bijection between
`RV`-pullbacks with one `VF`-coordinate each (coordinate `0`; the others are `KΔ`-coordinates),
`rv`-contractible, with the disc-to-disc property on each polydisc (`MirrorData`), and let `T` be a
special bijection on `B` such that `(T ∘ f)⁻¹` is `rv`-contractible. Then there is a special
bijection `T_A` on `A`, built component by component from `T`, such that `T ∘ f ∘ T_A⁻¹` is
`rv`-contractible in both directions (`mirror`).

The component mirroring a component `η` of `T` has as locus the polydiscs of `A` that contain the
preimage `a_t` of a focus point of `η` (and are not a single point), and as focus `a_t`. The
focus is definable over `S` and the `lg`-data of its polydisc, hence `L_T`-definable over `S` and
`KΔ` of the polydisc (`cFun1_const_of_mem_tkClosure`), as Definition 3.2 requires.

The disc-to-disc property enters as two conditions on each polydisc `𝔭` of `A` that is not a
point: `f(𝔭)` is an open disc (in coordinate `0`, inside the polydisc of `B` that contains it),
and `f` preserves `rv` of differences on `𝔭`, in both directions.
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

variable {D : TKVFModel hT hexp M}

open Classical

variable {S : Set M} {p q : ℕ}

/-! ### Polydiscs of a set with one `VF`-coordinate -/

theorem OneVF.polyd_iff {A : Set (Fin (p + 1) → M)} (hA : D.OneVF A) (hApb : D.IsRVPullback A)
    {a : Fin (p + 1) → M} (ha : a ∈ A) (hnf : (0 : Fin (p + 1)) ∉ D.frozen A (D.lgv a))
    (y : Fin (p + 1) → M) :
    (y ∈ A ∧ D.lgv y = D.lgv a) ↔ (D.lg (y 0) = D.lg (a 0) ∧ ∀ j, j ≠ 0 → y j = a j) := by
  obtain ⟨F, hF⟩ := hApb a ha
  have h0F : (0 : Fin (p + 1)) ∉ F := by
    intro h0
    apply hnf
    intro y hy hl
    have : y ∈ D.rvPolydisc (D.lgv a) F := hF ▸ ⟨hy, hl⟩
    exact this.2 0 h0
  constructor
  · rintro ⟨hy, hl⟩
    exact ⟨congrFun hl 0, fun j hj => hA.eq_of_lgv_eq hy ha hl hj⟩
  · rintro ⟨h0, hj⟩
    have hl : D.lgv y = D.lgv a := by
      funext j
      by_cases hj0 : j = 0
      · subst hj0; exact h0
      · simp only [lgv, hj j hj0]
    have : y ∈ D.rvPolydisc (D.lgv a) F := ⟨hl, fun i hi => by
      have hi0 : i ≠ 0 := fun e => h0F (e ▸ hi)
      rw [hj i hi0]
      exact hA a ha i hi0⟩
    rw [← hF] at this
    exact this

theorem OneVF.eq_of_frozen {A : Set (Fin (p + 1) → M)} (hA : D.OneVF A) {a y : Fin (p + 1) → M}
    (ha : a ∈ A) (hy : y ∈ A) (hl : D.lgv y = D.lgv a)
    (h0 : (0 : Fin (p + 1)) ∈ D.frozen A (D.lgv a)) : y = a := by
  funext j
  by_cases hj : j = 0
  · subst hj; rw [h0 y hy hl, h0 a ha rfl]
  · exact hA.eq_of_lgv_eq hy ha hl hj

/-- For a component whose targeted coordinate is `i` on its locus, the `lg`-data of an image
point are the `lg`-data of the point together with `lg` of coordinate `i` of the image. -/
theorem lgv_compFun_eq_iff_of_geoComp {N : ℕ} {X : Set (Fin N → M)} {c : SComp M N}
    (hc : D.GeoComp X c) {i : Fin N} (hi : i ≠ c.slot) (hci : ∀ z ∈ X, z ∈ c.locus → c.coord = i)
    {z z' : Fin N → M} (hz : z ∈ X) (hz' : z' ∈ X) :
    D.lgv (D.compFun c z) = D.lgv (D.compFun c z') ↔
      D.lgv z = D.lgv z' ∧ D.lg (D.compFun c z i) = D.lg (D.compFun c z' i) := by
  refine ⟨fun h => ⟨hc.lgv_eq_of_lgv_compFun_eq hz hz' h, congrFun h i⟩, fun ⟨hl, h0⟩ => ?_⟩
  funext j
  simp only [lgv]
  by_cases hjs : j = c.slot
  · subst hjs
    rw [compFun_slot, compFun_slot, D.lg_lg, D.lg_lg]
    exact congrFun hl c.coord
  by_cases hji : j = i
  · subst hji; exact h0
  by_cases hjc : j = c.coord
  · subst hjc
    have hzl : z ∉ c.locus := fun h => hji (hci z hz h)
    have hz'l : z' ∉ c.locus := fun h => hji (hci z' hz' h)
    rw [compFun_coord_of_not_mem c hc.slot_ne hzl, compFun_coord_of_not_mem c hc.slot_ne hz'l]
    exact congrFun hl _
  · rw [compFun_of_ne c _ hjc hjs, compFun_of_ne c _ hjc hjs]
    exact congrFun hl j

variable (D) in
/-- All coordinates other than `o` are `KΔ`-coordinates. (`OneVFAt A 0` is `OneVF A`.) -/
@[expose] def OneVFAt {K : ℕ} (A : Set (Fin K → M)) (o : Fin K) : Prop :=
  ∀ x ∈ A, ∀ j : Fin K, j ≠ o → x j = D.lg (x j)

/-- The data of Lemma 3.9 after its reductions: `f` is a bijection between `RV`-pullbacks with
one `VF`-coordinate (`o`, resp. `o'`), definable, `rv`-contractible, and on each polydisc that is
not a point it has the disc-to-disc property: its image is an open disc, and `rv` of differences is
preserved in both directions. -/
structure MirrorData (S : Set M) {K K' : ℕ} (o : Fin K) (o' : Fin K') (A : Set (Fin K → M))
    (B : Set (Fin K' → M)) (F : (Fin K → M) → (Fin K' → M)) : Prop where
  oneA : D.OneVFAt A o
  oneB : D.OneVFAt B o'
  pbA : D.IsRVPullback A
  pbB : D.IsRVPullback B
  defA : D.TKDef S A
  defB : D.TKDef S B
  defF : D.TKFunV S F
  bij : Set.BijOn F A B
  contr : ∀ a ∈ A, ∀ a' ∈ A, D.lgv a = D.lgv a' → D.lgv (F a) = D.lgv (F a')
  disc : ∀ a ∈ A, o ∉ D.frozen A (D.lgv a) → ∃ c r : M, r ≠ 0 ∧
    ∀ b ∈ B, D.lgv b = D.lgv (F a) →
      (b ∈ F '' {a' | a' ∈ A ∧ D.lgv a' = D.lgv a} ↔ b o' ∈ D.oDisc c r)
  rvaff : ∀ a ∈ A, o ∉ D.frozen A (D.lgv a) →
    ∀ u ∈ A, ∀ u' ∈ A, ∀ x ∈ A, D.lgv u = D.lgv a → D.lgv u' = D.lgv a → D.lgv x = D.lgv a →
      (D.lg (u o - x o) = D.lg (u' o - x o) ↔ D.lg (F u o' - F x o') = D.lg (F u' o' - F x o'))

/-- **[Yin I, Lemma 5.10], the construction of `T_A`.** -/
theorem mirror (H : D.Hyp34 S) {K K' : ℕ} {o : Fin K} {o' : Fin K'} (ho : o.val = 0)
    (ho' : o'.val = 0) : ∀ (Tl : List (SComp M K')) {A : Set (Fin K → M)}
    {B : Set (Fin K' → M)} {F : (Fin K → M) → (Fin K' → M)}
    (slotsA : List (Fin K)), D.MirrorData S o o' A B F → D.Valid S B Tl →
    (∀ c ∈ Tl, c.slot ≠ o') → slotsA.length = Tl.length → (∀ s ∈ slotsA, s ≠ o) → slotsA.Nodup →
    (∀ a ∈ A, ∀ s ∈ slotsA, a s = 0) →
    (∀ a ∈ A, ∀ a' ∈ A, D.lgv (D.chainFun Tl (F a)) = D.lgv (D.chainFun Tl (F a')) →
      D.lgv a = D.lgv a') →
    ∃ TA : List (SComp M K), TA.map SComp.slot = slotsA ∧ D.Valid S A TA ∧
      ∀ a ∈ A, ∀ a' ∈ A, (D.lgv (D.chainFun TA a) = D.lgv (D.chainFun TA a') ↔
        D.lgv (D.chainFun Tl (F a)) = D.lgv (D.chainFun Tl (F a'))) := by
  obtain ⟨p, rfl⟩ : ∃ p, K = p + 1 := ⟨K - 1, by have := o.isLt; omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, K' = q + 1 := ⟨K' - 1, by have := o'.isLt; omega⟩
  obtain rfl : o = 0 := Fin.ext (by simp [ho])
  obtain rfl : o' = 0 := Fin.ext (by simp [ho'])
  obtain ⟨Tc, hTc⟩ := H.tconvex
  intro Tl
  induction Tl with
  | nil =>
    intro A B F slotsA hMD _ _ hlen _ _ _ hinv
    have : slotsA = [] := List.eq_nil_of_length_eq_zero hlen
    subst this
    exact ⟨[], rfl, trivial, fun a ha a' ha' =>
      ⟨fun h => hMD.contr a ha a' ha' h, fun h => hinv a ha a' ha' h⟩⟩
  | cons η T' ih =>
    intro A B F slotsA hMD hT hTslot hlen hs0 hnd hzero hinv
    obtain ⟨hη, hT'⟩ := hT
    have hηs : η.slot ≠ 0 := hTslot η (List.mem_cons_self ..)
    have hoA : D.OneVF A := hMD.oneA
    have hoB : D.OneVF B := hMD.oneB
    obtain ⟨s₀, slotsA', rfl⟩ : ∃ s₀ slotsA', slotsA = s₀ :: slotsA' := by
      cases slotsA with
      | nil => simp at hlen
      | cons s₀ slotsA' => exact ⟨s₀, slotsA', rfl⟩
    have hs₀0 : s₀ ≠ 0 := hs0 s₀ (List.mem_cons_self ..)
    have hzero₀ : ∀ a ∈ A, a s₀ = 0 := fun a ha => hzero a ha s₀ (List.mem_cons_self ..)
    have hηgeo := hη.toGeoComp
    have hBmem : ∀ a ∈ A, F a ∈ B := fun a ha => hMD.bij.mapsTo ha
    -- the focus points of `η` and their preimages
    have hcoord : ∀ b ∈ B, b ∈ η.locus → η.coord = 0 :=
      fun b hb hbl => hηgeo.coord_eq_zero hoB hbl hb
    have hfoc_eq : ∀ b ∈ B, ∀ b' ∈ B, b ∈ η.locus → D.lgv b = D.lgv b' →
        η.focus b = η.focus b' := by
      intro b hb b' hb' hbl hl
      have h0 := hcoord b hb hbl
      exact hηgeo.focus_dep b b' (fun j hj _ => hoB.eq_of_lgv_eq hb hb' hl (h0 ▸ hj))
        (congrFun hl _)
    let Gs : Set (Fin (p + 1) → M) := {g | g ∈ A ∧ F g ∈ η.locus ∧ F g η.coord = η.focus (F g)}
    have hGsdef : D.TKDef S Gs :=
      (hMD.defA.inter ((hMD.defF.preimage hη.def_locus).inter
        (tkDef_eq (hMD.defF.coord _) (hη.tkFun1_focus.comp_vecV hMD.defF)))).congr rfl
    have hGuniq : ∀ g ∈ Gs, ∀ g' ∈ Gs, D.lgv g = D.lgv g' → g = g' := by
      rintro g ⟨hgA, hgl, hgf⟩ g' ⟨hg'A, hg'l, hg'f⟩ hl
      have hlF := hMD.contr g hgA g' hg'A hl
      have h0 := hcoord _ (hBmem g hgA) hgl
      apply hMD.bij.injOn hgA hg'A
      funext j
      by_cases hj : j = 0
      · subst hj
        rw [h0] at hgf hg'f
        rw [hgf, hg'f, hfoc_eq _ (hBmem g hgA) _ (hBmem g' hg'A) hgl hlF]
      · exact hoB.eq_of_lgv_eq (hBmem g hgA) (hBmem g' hg'A) hlF hj
    -- the focus of the mirrored component
    let upd : (Fin (p + 1) → M) → (Fin (p + 1) → M) := fun x => Function.update x s₀ 0
    have hupd : D.TKFunV S upd := by
      refine tkFunV_of_coords fun j => ?_
      by_cases hj : j = s₀
      · subst hj
        exact (tkFun1_zero' (D := D)).congr fun x => by simp [upd]
      · exact (tkFun1_var j).congr fun x => by simp [upd, Function.update_of_ne hj]
    let R : Set (Fin (p + 1) ⊕ Unit → M) :=
      {w | ∃ g, g ∈ Gs ∧ D.lgv g = D.lgv (upd (w ∘ Sum.inl)) ∧ w (Sum.inr ()) = g 0}
    have hR : D.TKDef S R := by
      refine tkDef_exists (R := fun (w : Fin (p + 1) ⊕ Unit → M) (g : Fin (p + 1) → M) =>
        g ∈ Gs ∧ D.lgv g = D.lgv (upd (w ∘ Sum.inl)) ∧ w (Sum.inr ()) = g 0) ?_
      have h1 : D.TKDef S {v : (Fin (p + 1) ⊕ Unit) ⊕ Fin (p + 1) → M | v ∘ Sum.inr ∈ Gs} :=
        hGsdef.preimage_comp Sum.inr
      have h2 : D.TKDef S {v : (Fin (p + 1) ⊕ Unit) ⊕ Fin (p + 1) → M |
          D.lgv (v ∘ Sum.inr) = D.lgv (upd (v ∘ Sum.inl ∘ Sum.inl))} :=
        tkDef_lgv_eq (tkFunV_comp_map Sum.inr) ((tkFunV_comp_map (Sum.inl ∘ Sum.inl)).comp hupd)
      have h3 : D.TKDef S {v : (Fin (p + 1) ⊕ Unit) ⊕ Fin (p + 1) → M |
          v (Sum.inl (Sum.inr ())) = (v ∘ Sum.inr) 0} :=
        tkDef_eq (tkFun1_var _) (tkFun1_var (Sum.inr 0))
      exact (h1.inter (h2.inter h3)).congr rfl
    let uoz : (M → Prop) → M := fun P => if h : ∃! v, P v then h.exists.choose else 0
    let κ : (Fin (p + 1) → M) → M := fun x => uoz fun v => Sum.elim x (fun _ => v) ∈ R
    have hκdef : D.TKFun1 S κ := by
      let _ := D.toLTKStructure
      exact defFun1_uniqueOrZero hR (tkFun1_zero' (D := D))
    have hκval : ∀ x, ∀ g ∈ Gs, D.lgv g = D.lgv (upd x) → κ x = g 0 := by
      intro x g hg hl
      have hex : ∃! v, Sum.elim x (fun _ => v) ∈ R := by
        refine ⟨g 0, ⟨g, hg, hl, rfl⟩, fun v hv => ?_⟩
        obtain ⟨g', hg', hl', hv'⟩ := hv
        have hl'' : D.lgv g' = D.lgv (upd x) := hl'
        have hv'' : v = g' 0 := hv'
        rw [hv'', hGuniq g' hg' g hg (hl''.trans hl.symm)]
      show (if h : ∃! v, Sum.elim x (fun _ => v) ∈ R then h.exists.choose else 0) = g 0
      rw [dif_pos hex]
      obtain ⟨g', hg', hl', hv⟩ := hex.exists.choose_spec
      have hl'' : D.lgv g' = D.lgv (upd x) := hl'
      have hv'' : hex.exists.choose = g' 0 := hv
      rw [hv'', hGuniq g' hg' g hg (hl''.trans hl.symm)]
    have hupdA : ∀ x ∈ A, upd x = x := fun x hx => by
      simp only [upd]; rw [← hzero₀ x hx]; exact Function.update_eq_self _ _
    have hs₀hull : ∀ x ∈ D.rvHull A, x s₀ = 0 := by
      rintro x ⟨a, ha, hl, hfr⟩
      have hfr₀ : s₀ ∈ D.frozen A (D.lgv a) := fun y hy _ => by
        show y s₀ = D.lg (a s₀)
        rw [hzero₀ y hy, hzero₀ a ha, D.lg_zero]
      rw [hfr s₀ hfr₀]
      show D.lg (a s₀) = 0
      rw [hzero₀ a ha, D.lg_zero]
    have hupdH : ∀ x ∈ D.rvHull A, upd x = x := fun x hx => by
      simp only [upd]; rw [← hs₀hull x hx]; exact Function.update_eq_self _ _
    -- the mirrored component
    let ζ : SComp M (p + 1) :=
      ⟨0, s₀, {x | x ∈ D.rvHull A ∧ (0 : Fin (p + 1)) ∉ D.frozen A (D.lgv x) ∧
        ∃ g ∈ Gs, D.lgv g = D.lgv x}, κ⟩
    have hζgeo : D.GeoComp A ζ := by
      refine ⟨hs₀0, hzero₀, fun z hz hzH y hy => ?_, fun z hz _ => hz.2.1, fun z z' hzz' hl => ?_,
        fun z hz hzH => ?_⟩
      · have hyl : D.lgv y = D.lgv z := hy.1
        refine ⟨mem_rvHull_of_mem_hullPolydisc hzH hy, by rw [hyl]; exact hz.2.1, ?_⟩
        obtain ⟨g, hg, hgl⟩ := hz.2.2
        exact ⟨g, hg, hgl.trans hyl.symm⟩
      · -- the focus depends only on the other coordinates and on `lg` of coordinate `0`
        have e : D.lgv (upd z) = D.lgv (upd z') := by
          funext j
          by_cases hjs : j = s₀
          · subst hjs; simp [upd, lgv]
          by_cases hj0 : j = 0
          · subst hj0
            simp only [upd, lgv, Function.update_of_ne (Ne.symm hs₀0)]
            exact hl
          · simp only [upd, lgv, Function.update_of_ne hjs, hzz' j hj0 hjs]
        have hRe : (fun v => Sum.elim z (fun _ => v) ∈ R) =
            (fun v => Sum.elim z' (fun _ => v) ∈ R) := by
          funext v
          apply propext
          constructor
          · rintro ⟨g, hg, hgl, hv⟩; exact ⟨g, hg, hgl.trans e, hv⟩
          · rintro ⟨g, hg, hgl, hv⟩; exact ⟨g, hg, hgl.trans e.symm, hv⟩
        show uoz (fun v => Sum.elim z (fun _ => v) ∈ R) = uoz (fun v => Sum.elim z' (fun _ => v) ∈ R)
        rw [hRe]
      · obtain ⟨g, hg, hgl⟩ := hz.2.2
        show D.lg (κ z) = D.lg (z 0)
        rw [hκval z g hg (by rw [hupdH z hzH]; exact hgl)]
        exact congrFun hgl 0
    have hζ : D.IsComp S A ζ := by
      refine ⟨hζgeo, ?_, ?_, fun z hz hzH => ?_⟩
      · have hid : D.TKFunV S fun z : Fin (p + 1) → M => z := tkFunV_comp_map id
        have h1 := tkDef_rvHull hMD.defA
        have h2 : D.TKDef S {x : Fin (p + 1) → M | (0 : Fin (p + 1)) ∉ D.frozen A (D.lgv x)} :=
          (tkDef_mem_frozen hMD.defA 0 hid.lgv).compl
        have h3 : D.TKDef S {x : Fin (p + 1) → M | ∃ g, g ∈ Gs ∧ D.lgv g = D.lgv x} := by
          refine tkDef_exists (R := fun (x g : Fin (p + 1) → M) => g ∈ Gs ∧ D.lgv g = D.lgv x) ?_
          exact ((hGsdef.preimage_comp Sum.inr).inter
            (tkDef_lgv_eq (tkFunV_comp_map Sum.inr) (tkFunV_comp_map Sum.inl))).congr rfl
        exact (h1.inter (h2.inter h3)).congr rfl
      · have := TKDef.preimage_comp (Sum.elim Fin.castSucc (fun _ => Fin.last (p + 1)) :
          Fin (p + 1) ⊕ Unit → Fin (p + 1 + 1)) hκdef
        exact TKDef.congr this rfl
      · -- the focus is constant on the polydisc, with a value definable over `S` and `lg`-data
        obtain ⟨g, hg, hgl⟩ := hz.2.2
        have hgz : ∀ y ∈ D.hullPolydisc A z, κ y = g 0 := fun y hy =>
          hκval y g hg (by rw [hupdH y (mem_rvHull_of_mem_hullPolydisc hzH hy), hy.1]; exact hgl)
        refine ⟨fun _ => g 0, fun y hy => (hgz y hy.1).symm, fun y hy => ?_, fun _ _ _ _ _ => rfl,
          ?_⟩
        · show D.lg (g 0) = D.lg (y 0)
          exact (congrFun hgl 0).trans (congrFun hy.1 0).symm
        · -- `g 0` lies in the substructure generated by `S` and the `lg`-data of `z`
          have hsing : D.TKDef (S ∪ Set.range (D.lgv z)) {v : Fin 1 → M | v 0 = g 0} := by
            have hlz : D.TKFunV (S ∪ Set.range (D.lgv z)) fun _ : Fin (p + 1) → M => D.lgv z :=
              tkFunV_of_coords fun i => tkFun1_const (Or.inr ⟨i, rfl⟩)
            have hset : {v : Fin 1 → M | v 0 = g 0} =
                {v | ∃ g' : Fin (p + 1) → M, (g' ∈ Gs ∧ D.lgv g' = D.lgv z) ∧ v 0 = g' 0} := by
              ext v
              simp only [Set.mem_ofPred_eq]
              constructor
              · intro hv; exact ⟨g, ⟨hg, hgl⟩, hv⟩
              · rintro ⟨g', ⟨hg', hg'l⟩, hv⟩
                rw [hv, hGuniq g' hg' g hg (hg'l.trans hgl.symm)]
            rw [hset]
            refine tkDef_exists (R := fun (v : Fin 1 → M) (g' : Fin (p + 1) → M) =>
              (g' ∈ Gs ∧ D.lgv g' = D.lgv z) ∧ v 0 = g' 0) ?_
            have hS' : S ⊆ S ∪ Set.range (D.lgv z) := Set.subset_union_left
            have hb : D.TKDef (S ∪ Set.range (D.lgv z)) {g' : Fin (p + 1) → M | D.lgv g' = D.lgv z} :=
              (tkDef_lgv_eq (tkFunV_comp_map id) hlz).congr (by ext g'; simp [D.lgv_lgv])
            exact ((((hGsdef.mono hS').inter hb).preimage_comp Sum.inr).inter
              (tkDef_eq (tkFun1_var (Sum.inl 0)) (tkFun1_var (Sum.inr 0)))).congr rfl
          have hmem := mem_tkClosure_of_tkDef hTc H.res H.val hsing
          have hc := cFun1_const_of_mem_tkClosure (α := Fin (p + 1)) H.res H.val H.closed
            (D.lgv_mem_KΔ z) hmem
          have hP : ∀ i, D.lgv z i ∈ S ∪ D.KΔof S (D.lgv z) :=
            fun i => Or.inr (mem_KΔof (D.lgv_mem_KΔ z) i)
          have h2 : D.CDefOn (S ∪ D.KΔof S (D.lgv z))
              {v : Fin (p + 1 + 1) → M | v (Fin.last _) = g 0} :=
            (CDefOn.preimage_comp (Sum.elim Fin.castSucc (fun _ => Fin.last _) :
              Fin (p + 1) ⊕ Unit → Fin (p + 1 + 1)) hc).congr rfl
          exact ((cDefOn_hullPolydisc (A := A) hP Fin.castSucc).inter h2).congr rfl
    -- how `ζ` acts
    have hmoveA : ∀ a ∈ A, (a ∈ ζ.locus ↔ ((0 : Fin (p + 1)) ∉ D.frozen A (D.lgv a) ∧
        ∃ g ∈ Gs, D.lgv g = D.lgv a)) :=
      fun a ha => ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨D.subset_rvHull A ha, h⟩⟩
    have hζ0m : ∀ a ∈ A, ∀ g ∈ Gs, D.lgv g = D.lgv a → (0 : Fin (p + 1)) ∉ D.frozen A (D.lgv a) →
        D.compFun ζ a 0 = a 0 - g 0 := by
      intro a ha g hg hgl hnf
      have hloc : a ∈ ζ.locus := (hmoveA a ha).mpr ⟨hnf, g, hg, hgl⟩
      rw [show (0 : Fin (p + 1)) = ζ.coord from rfl, compFun_coord_of_mem ζ hs₀0 hloc]
      show a 0 - κ a = a 0 - g 0
      rw [hκval a g hg (by rw [hupdA a ha]; exact hgl)]
    have hζ0i : ∀ a, a ∉ ζ.locus → D.compFun ζ a 0 = a 0 := fun a ha =>
      compFun_coord_of_not_mem ζ hs₀0 ha
    have hζj : ∀ a, ∀ j, j ≠ 0 → j ≠ s₀ → D.compFun ζ a j = a j :=
      fun a j hj hjs => compFun_of_ne ζ a hj hjs
    -- the next stage
    set A' := D.compFun ζ '' A with hA'def
    set B' := D.compFun η '' B with hB'def
    have hηinj : Set.InjOn (D.compFun η) B := hηgeo.injOn
    have hζinj : Set.InjOn (D.compFun ζ) A := hζgeo.injOn
    -- the bijection at the next stage
    have hcomp : ∀ j, D.TKFun1 S fun a => D.compFun η (F a) j := fun j =>
      ((tkFunV_compFun hη.def_locus hη.tkFun1_focus).coord j).comp_vecV hMD.defF
    choose g' hg' hg'v using fun j => tkFun1_transport hMD.defA
      (tkFunV_compFun hζ.def_locus hζ.tkFun1_focus) hζinj (hcomp j)
    let F' : (Fin (p + 1) → M) → (Fin (q + 1) → M) := fun x j => g' j x
    have hF'v : ∀ a ∈ A, F' (D.compFun ζ a) = D.compFun η (F a) :=
      fun a ha => funext fun j => hg'v j a ha
    -- the polydisc of a point of `A`, and the three cases
    have hpolydA : ∀ a ∈ A, ∀ a' ∈ A, D.lgv (D.compFun ζ a') = D.lgv (D.compFun ζ a) →
        D.lgv a' = D.lgv a := fun a ha a' ha' h => hζgeo.lgv_eq_of_lgv_compFun_eq ha' ha h
    have hGl : ∀ a ∈ A, (∃ g ∈ Gs, D.lgv g = D.lgv a) → F a ∈ η.locus := by
      rintro a ha ⟨g, ⟨hgA, hgl, _⟩, hgal⟩
      exact hηgeo.mem_locus_of_lgv_eq hgl (D.subset_rvHull B (hBmem g hgA))
        (D.subset_rvHull B (hBmem a ha)) (hMD.contr g hgA a ha hgal).symm
    -- the focus value on a polydisc of `B` in the locus of `η`
    have hfocv : ∀ a ∈ A, ∀ g ∈ Gs, D.lgv g = D.lgv a → η.focus (F a) = F g 0 := by
      rintro a ha g ⟨hgA, hgl, hgf⟩ hgal
      rw [hcoord _ (hBmem g hgA) hgl] at hgf
      rw [hgf, hfoc_eq _ (hBmem g hgA) _ (hBmem a ha) hgl (hMD.contr g hgA a ha hgal)]
    -- outside the polydiscs with a focus preimage, the focus value is outside the image disc
    have hnotin : ∀ a ∈ A, (0 : Fin (p + 1)) ∉ D.frozen A (D.lgv a) → F a ∈ η.locus →
        ¬ (∃ g ∈ Gs, D.lgv g = D.lgv a) → ∀ c r, r ≠ 0 →
        (∀ b ∈ B, D.lgv b = D.lgv (F a) →
          (b ∈ F '' {a' | a' ∈ A ∧ D.lgv a' = D.lgv a} ↔ b 0 ∈ D.oDisc c r)) →
        η.focus (F a) ∉ D.oDisc c r := by
      intro a ha hnf hFl hnG c r _ hdisc hin
      have h0 := hcoord _ (hBmem a ha) hFl
      have hnfB : (0 : Fin (q + 1)) ∉ D.frozen B (D.lgv (F a)) := by
        have := hηgeo.not_frozen _ hFl (D.subset_rvHull B (hBmem a ha))
        rwa [h0] at this
      let bl := Function.update (F a) 0 (η.focus (F a))
      have hbl : bl ∈ B ∧ D.lgv bl = D.lgv (F a) := by
        refine (OneVF.polyd_iff hoB hMD.pbB (hBmem a ha) hnfB bl).mpr ⟨?_, fun j hj => ?_⟩
        · simp only [bl, Function.update_self]
          have := hηgeo.focus_mem _ hFl (D.subset_rvHull B (hBmem a ha))
          rw [h0] at this
          exact this
        · simp [bl, Function.update_of_ne hj]
      obtain ⟨a', ⟨ha', ha'l⟩, he⟩ := (hdisc bl hbl.1 hbl.2).mpr (by
        simp only [bl, Function.update_self]; exact hin)
      apply hnG
      refine ⟨a', ⟨ha', ?_, ?_⟩, ha'l⟩
      · rw [he]
        exact hηgeo.mem_locus_of_lgv_eq hFl (D.subset_rvHull B (hBmem a ha))
          (D.subset_rvHull B hbl.1) hbl.2
      · rw [he, h0]
        simp only [bl, Function.update_self]
        exact hfoc_eq _ (hBmem a ha) _ hbl.1 hFl hbl.2.symm
    -- non-degenerate polydiscs of `A'` come from non-degenerate polydiscs of `A`
    have hnfA : ∀ u ∈ A, (0 : Fin (p + 1)) ∉ D.frozen A' (D.lgv (D.compFun ζ u)) →
        (0 : Fin (p + 1)) ∉ D.frozen A (D.lgv u) :=
      fun u hu h h' => h (hζgeo.frozen_image hu h')
    -- the coordinate `0` under `ζ`, on a polydisc with a focus preimage
    have hζ0g : ∀ u ∈ A, ∀ g ∈ Gs, D.lgv g = D.lgv u → (0 : Fin (p + 1)) ∉ D.frozen A (D.lgv u) →
        ∀ u' ∈ A, D.lgv u' = D.lgv u → D.compFun ζ u' 0 = u' 0 - g 0 :=
      fun u _ g hg hgl hnf u' hu' hl => hζ0m u' hu' g hg (hgl.trans hl.symm) (by rwa [hl])
    -- the coordinate `0` under `ζ`, on a polydisc without one
    have hζ0n : ∀ u ∈ A, ¬ (∃ g ∈ Gs, D.lgv g = D.lgv u) → ∀ u' ∈ A, D.lgv u' = D.lgv u →
        D.compFun ζ u' 0 = u' 0 := by
      intro u _ hG u' hu' hl
      refine hζ0i u' fun h => hG ?_
      obtain ⟨g, hg, hgl⟩ := ((hmoveA u' hu').mp h).2
      exact ⟨g, hg, hgl.trans hl⟩
    -- the coordinate `0` under `η`
    have hη0l : ∀ b ∈ B, b ∈ η.locus → D.compFun η b 0 = b 0 - η.focus b := by
      intro b hb hbl
      have h0 := hcoord b hb hbl
      rw [← h0, compFun_coord_of_mem η hηgeo.slot_ne hbl]
    have hη0n : ∀ b, b ∉ η.locus → D.compFun η b 0 = b 0 := by
      intro b hbl
      by_cases h0 : η.coord = 0
      · rw [← h0, compFun_coord_of_not_mem η hηgeo.slot_ne hbl]
      · exact compFun_of_ne η b (Ne.symm h0) (Ne.symm hηs)
    -- `lg`-data at both stages
    have hAiff : ∀ v ∈ A, ∀ v' ∈ A, (D.lgv (D.compFun ζ v) = D.lgv (D.compFun ζ v') ↔
        D.lgv v = D.lgv v' ∧ D.lg (D.compFun ζ v 0) = D.lg (D.compFun ζ v' 0)) :=
      fun v hv v' hv' => lgv_compFun_eq_iff_of_geoComp hζgeo (i := 0) (Ne.symm hs₀0) (fun _ _ _ => rfl) hv hv'
    have hBiff : ∀ b ∈ B, ∀ b' ∈ B, (D.lgv (D.compFun η b) = D.lgv (D.compFun η b') ↔
        D.lgv b = D.lgv b' ∧ D.lg (D.compFun η b 0) = D.lg (D.compFun η b' 0)) :=
      fun b hb b' hb' => lgv_compFun_eq_iff_of_geoComp hηgeo (i := 0) (Ne.symm hηs) hcoord hb hb'
    -- on a polydisc that is not a point, both components are translations in coordinate `0`
    have hαβ : ∀ u ∈ A, (0 : Fin (p + 1)) ∉ D.frozen A (D.lgv u) → ∃ α β : M,
        (∀ v ∈ A, D.lgv v = D.lgv u → D.compFun ζ v 0 = v 0 - α) ∧
        (∀ b ∈ B, D.lgv b = D.lgv (F u) → D.compFun η b 0 = b 0 - β) ∧
        (∀ v ∈ A, D.lgv v = D.lgv u →
          (D.lg (v 0 - α) = D.lg (u 0 - α) ↔ D.lg (F v 0 - β) = D.lg (F u 0 - β))) := by
      intro u hu hnf
      by_cases hG : ∃ g ∈ Gs, D.lgv g = D.lgv u
      · obtain ⟨g, hg, hgl⟩ := hG
        have hFl : F u ∈ η.locus := hGl u hu ⟨g, hg, hgl⟩
        refine ⟨g 0, F g 0, fun v hv hvl => hζ0g u hu g hg hgl hnf v hv hvl,
          fun b hb hbl => ?_, fun v hv hvl => hMD.rvaff u hu hnf v hv u hu g hg.1 hvl rfl hgl⟩
        have hbL : b ∈ η.locus := hηgeo.mem_locus_of_lgv_eq hFl (D.subset_rvHull B (hBmem u hu))
          (D.subset_rvHull B hb) hbl
        rw [hη0l b hb hbL, hfoc_eq _ hb _ (hBmem u hu) hbL hbl, hfocv u hu g hg hgl]
      · obtain ⟨c, r, hr, hdisc⟩ := hMD.disc u hu hnf
        have himg : ∀ v ∈ A, D.lgv v = D.lgv u → F v 0 ∈ D.oDisc c r := fun v hv hvl =>
          (hdisc (F v) (hBmem v hv) (hMD.contr v hv u hu hvl)).mp ⟨v, ⟨hv, hvl⟩, rfl⟩
        have hζ' : ∀ v ∈ A, D.lgv v = D.lgv u → D.compFun ζ v 0 = v 0 - 0 := fun v hv hvl => by
          rw [sub_zero]; exact hζ0n u hu hG v hv hvl
        have hA0 : ∀ v ∈ A, D.lgv v = D.lgv u → D.lg (v 0 - 0) = D.lg (u 0 - 0) :=
          fun v _ hvl => by rw [sub_zero, sub_zero]; exact congrFun hvl 0
        by_cases hFl : F u ∈ η.locus
        · refine ⟨0, η.focus (F u), hζ', fun b hb hbl => ?_, fun v hv hvl =>
            iff_of_true (hA0 v hv hvl) ?_⟩
          · have hbL : b ∈ η.locus := hηgeo.mem_locus_of_lgv_eq hFl
              (D.subset_rvHull B (hBmem u hu)) (D.subset_rvHull B hb) hbl
            rw [hη0l b hb hbL, hfoc_eq _ hb _ (hBmem u hu) hbL hbl]
          · exact lg_sub_eq_of_not_mem (himg u hu rfl) (himg v hv hvl)
              (hnotin u hu hnf hFl hG c r hr hdisc)
        · refine ⟨0, 0, hζ', fun b hb hbl => ?_, fun v hv hvl =>
            iff_of_true (hA0 v hv hvl) ?_⟩
          · have hbL : b ∉ η.locus := fun h => hFl (hηgeo.mem_locus_of_lgv_eq h
              (D.subset_rvHull B hb) (D.subset_rvHull B (hBmem u hu)) hbl.symm)
            rw [sub_zero]; exact hη0n b hbL
          · rw [sub_zero, sub_zero]; exact congrFun (hMD.contr v hv u hu hvl) 0
    -- the key equivalence: `lg` of coordinate `0` at the next stage, in `A` and in `B`
    have hkey : ∀ u ∈ A, ∀ v ∈ A, D.lgv v = D.lgv u →
        (D.lg (D.compFun ζ v 0) = D.lg (D.compFun ζ u 0) ↔
          D.lg (D.compFun η (F v) 0) = D.lg (D.compFun η (F u) 0)) := by
      intro u hu v hv hvl
      by_cases hnf : (0 : Fin (p + 1)) ∈ D.frozen A (D.lgv u)
      · obtain rfl := OneVF.eq_of_frozen hoA hu hv hvl hnf
        exact iff_of_true rfl rfl
      · obtain ⟨α, β, h1, h2, h3⟩ := hαβ u hu hnf
        rw [h1 v hv hvl, h1 u hu rfl, h2 (F v) (hBmem v hv) (hMD.contr v hv u hu hvl),
          h2 (F u) (hBmem u hu) rfl]
        exact h3 v hv hvl
    -- the data at the next stage
    have hMD' : D.MirrorData S (0 : Fin (p + 1)) (0 : Fin (q + 1)) A' B' F' := by
      refine ⟨hζgeo.oneVF_image hoA, hηgeo.oneVF_image hoB,
        hζgeo.isRVPullback_image hMD.pbA, hηgeo.isRVPullback_image hMD.pbB,
        (tkFunV_compFun hζ.def_locus hζ.tkFun1_focus).image hMD.defA,
        (tkFunV_compFun hη.def_locus hη.tkFun1_focus).image hMD.defB,
        tkFunV_of_coords hg', ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · rintro _ ⟨u, hu, rfl⟩
        rw [hF'v u hu]; exact ⟨F u, hBmem u hu, rfl⟩
      · rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ h
        rw [hF'v u₁ hu₁, hF'v u₂ hu₂] at h
        rw [hMD.bij.injOn hu₁ hu₂ (hηinj (hBmem u₁ hu₁) (hBmem u₂ hu₂) h)]
      · rintro _ ⟨b, hb, rfl⟩
        obtain ⟨u, hu, rfl⟩ := hMD.bij.surjOn hb
        exact ⟨D.compFun ζ u, ⟨u, hu, rfl⟩, hF'v u hu⟩
      · rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ h
        rw [hF'v u₁ hu₁, hF'v u₂ hu₂]
        obtain ⟨hl, h0⟩ := (hAiff u₁ hu₁ u₂ hu₂).mp h
        exact (hBiff _ (hBmem u₁ hu₁) _ (hBmem u₂ hu₂)).mpr
          ⟨hMD.contr u₁ hu₁ u₂ hu₂ hl, (hkey u₂ hu₂ u₁ hu₁ hl).mp h0⟩
      · rintro _ ⟨u, hu, rfl⟩ hnf'
        have hnf := hnfA u hu hnf'
        obtain ⟨c, r, hr, hdisc⟩ := hMD.disc u hu hnf
        obtain ⟨α, β, h1, h2, h3⟩ := hαβ u hu hnf
        refine ⟨c - β, r, hr, ?_⟩
        rintro _ ⟨b, hb, rfl⟩ hbl
        rw [hF'v u hu] at hbl
        obtain ⟨hbl1, hbl2⟩ := (hBiff b hb (F u) (hBmem u hu)).mp hbl
        have hb0 : D.compFun η b 0 = b 0 - β := h2 b hb hbl1
        have e1 : (D.compFun η b ∈ F' '' {a' | a' ∈ A' ∧ D.lgv a' = D.lgv (D.compFun ζ u)}) ↔
            b ∈ F '' {a' | a' ∈ A ∧ D.lgv a' = D.lgv u} := by
          constructor
          · rintro ⟨_, ⟨⟨v, hv, rfl⟩, hvl⟩, he⟩
            rw [hF'v v hv] at he
            exact ⟨v, ⟨hv, ((hAiff v hv u hu).mp hvl).1⟩, hηinj (hBmem v hv) hb he⟩
          · rintro ⟨v, ⟨hv, hvl⟩, rfl⟩
            refine ⟨D.compFun ζ v, ⟨⟨v, hv, rfl⟩, (hAiff v hv u hu).mpr ⟨hvl, ?_⟩⟩, hF'v v hv⟩
            exact (hkey u hu v hv hvl).mpr hbl2
        rw [e1, hdisc b hb hbl1, hb0]
        show |D.vv (b 0 - c)| < _ ↔ |D.vv (b 0 - β - (c - β))| < _
        rw [sub_sub_sub_cancel_right]
      · rintro _ ⟨a, ha, rfl⟩ hnf' _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩ _ ⟨x, hx, rfl⟩ hul hu'l hxl
        have hnf := hnfA a ha hnf'
        have hul0 := ((hAiff u hu a ha).mp hul).1
        have hu'l0 := ((hAiff u' hu' a ha).mp hu'l).1
        have hxl0 := ((hAiff x hx a ha).mp hxl).1
        obtain ⟨α, β, h1, h2, -⟩ := hαβ a ha hnf
        rw [hF'v u hu, hF'v u' hu', hF'v x hx, h1 u hu hul0, h1 u' hu' hu'l0, h1 x hx hxl0,
          h2 (F u) (hBmem u hu) (hMD.contr u hu a ha hul0),
          h2 (F u') (hBmem u' hu') (hMD.contr u' hu' a ha hu'l0),
          h2 (F x) (hBmem x hx) (hMD.contr x hx a ha hxl0),
          sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
          sub_sub_sub_cancel_right]
        exact hMD.rvaff a ha hnf u hu u' hu' x hx hul0 hu'l0 hxl0
    -- the hypotheses of the induction at the next stage
    have hinv' : ∀ a ∈ A', ∀ a' ∈ A', D.lgv (D.chainFun T' (F' a)) = D.lgv (D.chainFun T' (F' a')) →
        D.lgv a = D.lgv a' := by
      rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ h
      rw [hF'v u₁ hu₁, hF'v u₂ hu₂] at h
      have hl : D.lgv u₁ = D.lgv u₂ := hinv u₁ hu₁ u₂ hu₂ h
      have hlB := hT'.geoValid.lgv_eq_of_lgv_eq (Set.mem_image_of_mem _ (hBmem u₁ hu₁))
        (Set.mem_image_of_mem _ (hBmem u₂ hu₂)) h
      have h0 := ((hBiff _ (hBmem u₁ hu₁) _ (hBmem u₂ hu₂)).mp hlB).2
      exact (hAiff u₁ hu₁ u₂ hu₂).mpr ⟨hl, (hkey u₂ hu₂ u₁ hu₁ hl).mpr h0⟩
    have hzero' : ∀ a ∈ A', ∀ s ∈ slotsA', a s = 0 := by
      rintro _ ⟨u, hu, rfl⟩ s hs
      have hs1 : s ≠ s₀ := fun e => (List.nodup_cons.mp hnd).1 (e ▸ hs)
      rw [hζj u s (hs0 s (List.mem_cons_of_mem _ hs)) hs1]
      exact hzero u hu s (List.mem_cons_of_mem _ hs)
    obtain ⟨TA', hslots, hvalid, hiff⟩ := ih slotsA' hMD' hT'
      (fun c hc => hTslot c (List.mem_cons_of_mem _ hc)) (by simpa using hlen)
      (fun s hs => hs0 s (List.mem_cons_of_mem _ hs)) (List.nodup_cons.mp hnd).2 hzero' hinv'
    refine ⟨ζ :: TA', by simp [hslots, ζ], ⟨hζ, hvalid⟩, fun a ha a' ha' => ?_⟩
    show D.lgv (D.chainFun TA' (D.compFun ζ a)) = D.lgv (D.chainFun TA' (D.compFun ζ a')) ↔
      D.lgv (D.chainFun T' (D.compFun η (F a))) = D.lgv (D.chainFun T' (D.compFun η (F a')))
    rw [← hF'v a ha, ← hF'v a' ha']
    exact hiff _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩

end TKVFModel

end PseudoExp.Section2
