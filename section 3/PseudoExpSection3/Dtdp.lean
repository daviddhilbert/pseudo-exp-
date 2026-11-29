module

public import PseudoExpSection3.Mirror

/-!
# The disc-to-disc property

[Yin I, Definition 3.23] and the cited [Yin I, Lemma 3.24], as used in the proof of Lemma 3.9.

* `Dtdp C h`: the restriction of `h` to `C` has the disc-to-disc property: the image of every open
  disc contained in `C` is an open disc, and the preimage in `C` of every open disc contained in
  `h(C)` is an open disc.
* `Dtdp.lg_sub_iff`: on an open disc inside `C`, an injective `h` with the disc-to-disc property
  preserves `rv` of differences, in both directions.
* `YinLemma324` (cited): a bijection between subsets of `VF`, definable in the `T_convex`-reduct over
  `P`, has the disc-to-disc property on the pieces of a finite partition definable over `P`.
* `tkDef_dtdp`: for a definable family, the disc-to-disc property is a definable condition on the
  parameter.
-/

public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

namespace SignedValuedData

variable {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M] {D : SignedValuedData M}

variable (D) in
/-- **The disc-to-disc property** [Yin I, Definition 3.23] of the restriction of `h` to `C`: the
image of every open disc contained in `C` is an open disc, and the preimage in `C` of every open
disc contained in `h(C)` is an open disc. -/
@[expose] def Dtdp (C : Set M) (h : M → M) : Prop :=
  (∀ c r : M, r ≠ 0 → D.oDisc c r ⊆ C → ∃ c' r' : M, r' ≠ 0 ∧ h '' D.oDisc c r = D.oDisc c' r') ∧
  (∀ c r : M, r ≠ 0 → D.oDisc c r ⊆ h '' C →
    ∃ c' r' : M, r' ≠ 0 ∧ C ∩ h ⁻¹' D.oDisc c r = D.oDisc c' r')

theorem Dtdp.congr {C : Set M} {h h' : M → M} (hd : D.Dtdp C h) (e : ∀ t ∈ C, h t = h' t) :
    D.Dtdp C h' := by
  have himg : ∀ X ⊆ C, h '' X = h' '' X := fun X hX => Set.image_congr fun t ht => e t (hX ht)
  refine ⟨fun c r hr hs => ?_, fun c r hr hs => ?_⟩
  · obtain ⟨c', r', hr', he⟩ := hd.1 c r hr hs
    exact ⟨c', r', hr', (himg _ hs).symm.trans he⟩
  · rw [← himg C le_rfl] at hs
    obtain ⟨c', r', hr', he⟩ := hd.2 c r hr hs
    refine ⟨c', r', hr', Eq.trans ?_ he⟩
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [e t h1]; exact h2
    · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [← e t h1]; exact h2

/-- Two points of an open disc are closer to each other than its radius. -/
theorem abs_vv_sub_lt_of_mem {c r x y : M} (hx : x ∈ D.oDisc c r) (hy : y ∈ D.oDisc c r) :
    |D.vv (x - y)| < |D.vv r| := by
  have : x - y = (x - c) + -(y - c) := by ring
  rw [this]
  refine lt_of_le_of_lt (D.abs_vv_add_le _ _) (max_lt hx ?_)
  rw [D.vv_neg, abs_neg]
  exact hy

theorem not_mem_oDisc_sub {u x : M} : x ∉ D.oDisc u (u - x) := by
  intro h
  rw [mem_oDisc, abs_vv_sub_comm] at h
  exact lt_irrefl _ h

/-- **`rv` of differences under the disc-to-disc property.** On an open disc inside `C`, an
injective `h` with the disc-to-disc property on `C` preserves `rv` of differences from a point,
in both directions. -/
theorem Dtdp.lg_sub_iff {C : Set M} {h : M → M} (hd : D.Dtdp C h) (hinj : Set.InjOn h C)
    {c r : M} (hr : r ≠ 0) (hsub : D.oDisc c r ⊆ C) {u u' x : M} (hu : u ∈ D.oDisc c r)
    (hu' : u' ∈ D.oDisc c r) (hx : x ∈ D.oDisc c r) :
    D.lg (u - x) = D.lg (u' - x) ↔ D.lg (h u - h x) = D.lg (h u' - h x) := by
  by_cases hux : u = x
  · subst hux
    have e1 : (D.lg (u - u) = D.lg (u' - u)) ↔ u' = u := by
      rw [sub_self, D.lg_zero, eq_comm, D.lg_eq_zero_iff, sub_eq_zero]
    have e2 : (D.lg (h u - h u) = D.lg (h u' - h u)) ↔ h u' = h u := by
      rw [sub_self, D.lg_zero, eq_comm, D.lg_eq_zero_iff, sub_eq_zero]
    rw [e1, e2]
    exact ⟨fun e => by rw [e], fun e => hinj (hsub hu') (hsub hu) e⟩
  have hhux : h u ≠ h x := fun e => hux (hinj (hsub hu) (hsub hx) e)
  have hux' : u - x ≠ 0 := sub_ne_zero.mpr hux
  have hhux' : h u - h x ≠ 0 := sub_ne_zero.mpr hhux
  have hsub' : D.oDisc u (u - x) ⊆ C :=
    (oDisc_subset hu (abs_vv_sub_lt_of_mem hu hx).le).trans hsub
  have hxC := hsub hx
  -- the image of the largest open disc around `u` without `x`
  have key : h '' D.oDisc u (u - x) = D.oDisc (h u) (h u - h x) := by
    apply Set.Subset.antisymm
    · obtain ⟨c₁, r₁, _, he₁⟩ := hd.1 u (u - x) hux' hsub'
      have hu₁ : h u ∈ D.oDisc c₁ r₁ := by rw [← he₁]; exact ⟨u, center_mem_oDisc hux', rfl⟩
      have hx₁ : h x ∉ D.oDisc c₁ r₁ := by
        rw [← he₁]
        rintro ⟨v, hv, he⟩
        apply not_mem_oDisc_sub (D := D) (u := u) (x := x)
        have e : v = x := hinj (hsub' hv) hxC he
        rw [e] at hv
        exact hv
      rw [he₁, ← oDisc_eq_of_mem hu₁]
      rw [← oDisc_eq_of_mem hu₁] at hx₁
      refine oDisc_subset (center_mem_oDisc hhux') ?_
      have := not_lt.mp hx₁
      rwa [abs_vv_sub_comm (h x)] at this
    · intro s hs
      obtain ⟨c₂, r₂, _, he₂⟩ := hd.1 c r hr hsub
      have hu₂ : h u ∈ D.oDisc c₂ r₂ := by rw [← he₂]; exact ⟨u, hu, rfl⟩
      have hx₂ : h x ∈ D.oDisc c₂ r₂ := by rw [← he₂]; exact ⟨x, hx, rfl⟩
      have hsub₂ : D.oDisc (h u) (h u - h x) ⊆ h '' C := by
        refine (oDisc_subset hu₂ (abs_vv_sub_lt_of_mem hu₂ hx₂).le).trans ?_
        rw [← he₂]
        exact Set.image_mono hsub
      obtain ⟨c₃, r₃, _, he₃⟩ := hd.2 (h u) (h u - h x) hhux' hsub₂
      have hu₃ : u ∈ D.oDisc c₃ r₃ := by
        rw [← he₃]; exact ⟨hsub hu, center_mem_oDisc hhux'⟩
      have hx₃ : x ∉ D.oDisc c₃ r₃ := by
        rw [← he₃]
        rintro ⟨_, h'⟩
        rw [Set.mem_preimage, mem_oDisc, abs_vv_sub_comm] at h'
        exact lt_irrefl _ h'
      rw [← oDisc_eq_of_mem hu₃] at he₃ hx₃
      have hsub₃ : D.oDisc u r₃ ⊆ D.oDisc u (u - x) := by
        refine oDisc_subset (center_mem_oDisc hux') ?_
        have := not_lt.mp hx₃
        rwa [abs_vv_sub_comm x] at this
      obtain ⟨v, hvC, rfl⟩ := hsub₂ hs
      have hv : v ∈ C ∩ h ⁻¹' D.oDisc (h u) (h u - h x) := ⟨hvC, hs⟩
      rw [he₃] at hv
      exact ⟨v, hsub₃ hv, rfl⟩
  have e1 : D.lg (u - x) = D.lg (u' - x) ↔ u' ∈ D.oDisc u (u - x) := by
    rw [eq_comm, D.lg_eq_lg_iff hux', mem_oDisc, show u' - x - (u - x) = u' - u by ring]
  have e2 : D.lg (h u - h x) = D.lg (h u' - h x) ↔ h u' ∈ D.oDisc (h u) (h u - h x) := by
    rw [eq_comm, D.lg_eq_lg_iff hhux', mem_oDisc,
      show h u' - h x - (h u - h x) = h u' - h u by ring]
  rw [e1, e2, ← key]
  refine ⟨fun h1 => ⟨u', h1, rfl⟩, fun ⟨v, hv, he⟩ => ?_⟩
  rw [hinj (hsub hu') (hsub' hv) he.symm]
  exact hv

/-- The disc-to-disc property with the discs given by their centers and radii as vectors, the
form used to see that it is a definable condition. -/
theorem dtdp_iff_vec {C : Set M} {h : M → M} : D.Dtdp C h ↔
    (∀ w : Fin 2 → M, w 1 ≠ 0 → (∀ t, |D.vv (t - w 0)| < |D.vv (w 1)| → t ∈ C) →
      ∃ w' : Fin 2 → M, w' 1 ≠ 0 ∧ ∀ s, (|D.vv (s - w' 0)| < |D.vv (w' 1)| ↔
        ∃ t, |D.vv (t - w 0)| < |D.vv (w 1)| ∧ h t = s)) ∧
    (∀ w : Fin 2 → M, w 1 ≠ 0 → (∀ s, |D.vv (s - w 0)| < |D.vv (w 1)| → ∃ t, t ∈ C ∧ h t = s) →
      ∃ w' : Fin 2 → M, w' 1 ≠ 0 ∧ ∀ t, ((t ∈ C ∧ |D.vv (h t - w 0)| < |D.vv (w 1)|) ↔
        |D.vv (t - w' 0)| < |D.vv (w' 1)|)) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun w hw hs => ?_, fun w hw hs => ?_⟩
    · obtain ⟨c', r', hr', he⟩ := h1 (w 0) (w 1) hw fun t ht => hs t ht
      refine ⟨![c', r'], by simpa using hr', fun s => ?_⟩
      have := Set.ext_iff.mp he s
      simp only [Set.mem_image, mem_oDisc] at this
      simpa using this.symm
    · obtain ⟨c', r', hr', he⟩ := h2 (w 0) (w 1) hw fun s hs' => hs s hs'
      refine ⟨![c', r'], by simpa using hr', fun t => ?_⟩
      have := Set.ext_iff.mp he t
      simp only [Set.mem_inter_iff, Set.mem_preimage, mem_oDisc] at this
      simpa using this
  · rintro ⟨h1, h2⟩
    refine ⟨fun c r hr hs => ?_, fun c r hr hs => ?_⟩
    · obtain ⟨w', hw', he⟩ := h1 ![c, r] (by simpa using hr) fun t ht => hs (by rw [mem_oDisc]; simpa using ht)
      refine ⟨w' 0, w' 1, hw', ?_⟩
      ext s
      simp only [Set.mem_image, mem_oDisc]
      have := he s
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      exact this.symm
    · obtain ⟨w', hw', he⟩ := h2 ![c, r] (by simpa using hr) fun s hs' => hs (by rw [mem_oDisc]; simpa using hs')
      refine ⟨w' 0, w' 1, hw', ?_⟩
      ext t
      simp only [Set.mem_inter_iff, Set.mem_preimage, mem_oDisc]
      have := he t
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      exact this

end SignedValuedData

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 Calc

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

open SignedValuedData

variable (D : TKVFModel hT hexp M)

/-- **Cited: [Yin I, Lemma 3.24]**, for a bijection between subsets of `VF` (the case to which its
proof reduces), in the `T_convex`-reduct over a set of parameters `P` with `Γ(P)` nontrivial: there
is a finite partition of the domain, definable over `P`, such that the restriction to each piece
has the disc-to-disc property [Yin I, Definition 3.23]. -/
@[expose] def YinLemma324 : Prop :=
  ∀ (P : Set M), (∃ p ∈ P, p ≠ 0 ∧ |D.vv p| ≠ 1) →
  ∀ (A : Set M) (h : M → M), D.CDefOn P {v : Fin 2 → M | v 0 ∈ A ∧ v 1 = h (v 0)} →
    Set.InjOn h A →
    ∃ (n : ℕ) (C : Fin n → Set M), (∀ i, D.CDefOn P {v : Fin 1 → M | v 0 ∈ C i}) ∧
      (⋃ i, C i) = A ∧ (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      ∀ i, D.Dtdp (C i) h

variable {D} {P : Set M} {α β : Type*} [Finite α] [Finite β]

/-! ### The disc-to-disc property of a definable family is definable -/

theorem TKFun1.comp_fun {F : (α → M) → (β → M)} (hF : D.TKFunV P F) {f : (β → M) → M}
    (hf : D.TKFun1 P f) : D.TKFun1 P fun u => f (F u) := by
  let _ := D.toLTKStructure
  have hf' : FirstOrder.Language.Calc.DefFun (LTK L) P fun w : β → M => fun _ : Unit => f w :=
    FirstOrder.Language.Calc.defFun_of_coords fun _ => hf
  exact FirstOrder.Language.Calc.definable_congr
    ((FirstOrder.Language.Calc.DefFun.comp hF hf').coord ()) fun v => Iff.rfl

theorem tkDef_forall1 {R : (β → M) → M → Prop}
    (h : D.TKDef P {v : β ⊕ Fin 1 → M | R (v ∘ Sum.inl) (v (Sum.inr 0))}) :
    D.TKDef P {u | ∀ t, R u t} := by
  refine (tkDef_forall (R := fun u (w : Fin 1 → M) => R u (w 0)) h).congr ?_
  ext u
  exact ⟨fun H t => H fun _ => t, fun H w => H (w 0)⟩

theorem tkDef_exists1 {R : (β → M) → M → Prop}
    (h : D.TKDef P {v : β ⊕ Fin 1 → M | R (v ∘ Sum.inl) (v (Sum.inr 0))}) :
    D.TKDef P {u | ∃ t, R u t} := by
  refine (tkDef_exists (R := fun u (w : Fin 1 → M) => R u (w 0)) h).congr ?_
  ext u
  exact ⟨fun ⟨w, hw⟩ => ⟨w 0, hw⟩, fun ⟨t, ht⟩ => ⟨fun _ => t, ht⟩⟩

theorem TKDef.iff {X Y : Set (β → M)} (hX : D.TKDef P X) (hY : D.TKDef P Y) :
    D.TKDef P {v | v ∈ X ↔ v ∈ Y} :=
  ((hX.imp hY).inter (hY.imp hX)).congr (by
    ext v
    exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩)

theorem tkDef_inDisc {T C R : (β → M) → M} (hT : D.TKFun1 P T) (hC : D.TKFun1 P C)
    (hR : D.TKFun1 P R) : D.TKDef P {v | |D.vv (T v - C v)| < |D.vv (R v)|} :=
  tkDef_lt (hT.sub hC).vv.abs hR.vv.abs

theorem tkDef_ne_zero {R : (β → M) → M} (hR : D.TKFun1 P R) : D.TKDef P {v | R v ≠ 0} :=
  (tkDef_eq hR tkFun1_zero').compl

theorem tkFunV_elimPt :
    D.TKFunV P fun x : β ⊕ Fin 1 → M => Sum.elim (x ∘ Sum.inl) fun _ : Fin 1 => x (Sum.inr 0) :=
  tkFunV_of_coords fun j => by
    rcases j with b | i
    · exact tkFun1_var (Sum.inl b)
    · exact tkFun1_var (Sum.inr 0)

theorem tkFunV_inl : D.TKFunV P fun x : β ⊕ Fin 1 → M => x ∘ Sum.inl := tkFunV_comp_map Sum.inl

/-- `∃ t` in an open disc with a prescribed value. -/
theorem tkDef_exists_disc {C R V : (β → M) → M} (hC : D.TKFun1 P C) (hR : D.TKFun1 P R)
    (hV : D.TKFun1 P V) {G : (β ⊕ Fin 1 → M) → M} (hG : D.TKFun1 P G) :
    D.TKDef P {v | ∃ t, |D.vv (t - C v)| < |D.vv (R v)| ∧ G (Sum.elim v fun _ => t) = V v} :=
  tkDef_exists1 (R := fun v t => |D.vv (t - C v)| < |D.vv (R v)| ∧ G (Sum.elim v fun _ => t) = V v)
    ((tkDef_inDisc (tkFun1_var (Sum.inr 0)) (hC.comp_fun tkFunV_inl)
      (hR.comp_fun tkFunV_inl)).inter (tkDef_eq (hG.comp_fun tkFunV_elimPt) (hV.comp_fun tkFunV_inl)))

/-- An open disc contained in a definable family of sets. -/
theorem tkDef_disc_subset {C R : (β → M) → M} (hC : D.TKFun1 P C) (hR : D.TKFun1 P R)
    {X : Set (β ⊕ Fin 1 → M)} (hX : D.TKDef P X) :
    D.TKDef P {v | ∀ t, |D.vv (t - C v)| < |D.vv (R v)| → (Sum.elim v fun _ => t) ∈ X} :=
  tkDef_forall1 (R := fun v t => |D.vv (t - C v)| < |D.vv (R v)| → (Sum.elim v fun _ => t) ∈ X)
    ((tkDef_inDisc (tkFun1_var (Sum.inr 0)) (hC.comp_fun tkFunV_inl)
      (hR.comp_fun tkFunV_inl)).imp (tkFunV_elimPt.preimage hX))

/-- An open disc contained in the image of a definable family of sets. -/
theorem tkDef_disc_subset_image {C R : (β → M) → M} (hC : D.TKFun1 P C) (hR : D.TKFun1 P R)
    {X : Set (β ⊕ Fin 1 → M)} (hX : D.TKDef P X) {G : (β ⊕ Fin 1 → M) → M} (hG : D.TKFun1 P G) :
    D.TKDef P {v | ∀ s, |D.vv (s - C v)| < |D.vv (R v)| →
      ∃ t, (Sum.elim v fun _ => t) ∈ X ∧ G (Sum.elim v fun _ => t) = s} := by
  refine tkDef_forall1 (R := fun v s => |D.vv (s - C v)| < |D.vv (R v)| →
    ∃ t, (Sum.elim v fun _ => t) ∈ X ∧ G (Sum.elim v fun _ => t) = s) ?_
  refine (tkDef_inDisc (tkFun1_var (Sum.inr 0)) (hC.comp_fun tkFunV_inl)
    (hR.comp_fun tkFunV_inl)).imp ?_
  -- the inner `∃ t`
  have hl : D.TKFunV P fun y : (β ⊕ Fin 1) ⊕ Fin 1 → M =>
      Sum.elim (y ∘ Sum.inl ∘ Sum.inl) fun _ : Fin 1 => y (Sum.inr 0) :=
    tkFunV_of_coords fun j => by
      rcases j with b | i
      · exact tkFun1_var (Sum.inl (Sum.inl b))
      · exact tkFun1_var (Sum.inr 0)
  exact tkDef_exists1 (R := fun x t => (Sum.elim (x ∘ Sum.inl) fun _ => t) ∈ X ∧
      G (Sum.elim (x ∘ Sum.inl) fun _ => t) = x (Sum.inr 0))
    ((hl.preimage hX).inter (tkDef_eq (hG.comp_fun hl) (tkFun1_var (Sum.inl (Sum.inr 0)))))

/-- The image of an open disc is a given open disc. -/
theorem tkDef_image_disc {C R C' R' : (β → M) → M} (hC : D.TKFun1 P C) (hR : D.TKFun1 P R)
    (hC' : D.TKFun1 P C') (hR' : D.TKFun1 P R') {G : (β ⊕ Fin 1 → M) → M} (hG : D.TKFun1 P G) :
    D.TKDef P {v | ∀ s, (|D.vv (s - C' v)| < |D.vv (R' v)| ↔
      ∃ t, |D.vv (t - C v)| < |D.vv (R v)| ∧ G (Sum.elim v fun _ => t) = s)} := by
  refine tkDef_forall1 (R := fun v s => (|D.vv (s - C' v)| < |D.vv (R' v)| ↔
    ∃ t, |D.vv (t - C v)| < |D.vv (R v)| ∧ G (Sum.elim v fun _ => t) = s)) ?_
  have hl : D.TKFunV P fun y : (β ⊕ Fin 1) ⊕ Fin 1 → M =>
      Sum.elim (y ∘ Sum.inl ∘ Sum.inl) fun _ : Fin 1 => y (Sum.inr 0) :=
    tkFunV_of_coords fun j => by
      rcases j with b | i
      · exact tkFun1_var (Sum.inl (Sum.inl b))
      · exact tkFun1_var (Sum.inr 0)
  exact (tkDef_inDisc (tkFun1_var (Sum.inr 0)) (hC'.comp_fun tkFunV_inl)
    (hR'.comp_fun tkFunV_inl)).iff
    (tkDef_exists_disc (hC.comp_fun tkFunV_inl) (hR.comp_fun tkFunV_inl) (tkFun1_var (Sum.inr 0))
      (hG.comp_fun hl))

/-- The preimage of an open disc in a definable family of sets is a given open disc. -/
theorem tkDef_preimage_disc {C R C' R' : (β → M) → M} (hC : D.TKFun1 P C) (hR : D.TKFun1 P R)
    (hC' : D.TKFun1 P C') (hR' : D.TKFun1 P R') {X : Set (β ⊕ Fin 1 → M)} (hX : D.TKDef P X)
    {G : (β ⊕ Fin 1 → M) → M} (hG : D.TKFun1 P G) :
    D.TKDef P {v | ∀ t, (((Sum.elim v fun _ => t) ∈ X ∧
      |D.vv (G (Sum.elim v fun _ => t) - C v)| < |D.vv (R v)|) ↔
        |D.vv (t - C' v)| < |D.vv (R' v)|)} := by
  refine tkDef_forall1 (R := fun v t => (((Sum.elim v fun _ => t) ∈ X ∧
      |D.vv (G (Sum.elim v fun _ => t) - C v)| < |D.vv (R v)|) ↔
        |D.vv (t - C' v)| < |D.vv (R' v)|)) ?_
  exact ((tkFunV_elimPt.preimage hX).inter (tkDef_inDisc (hG.comp_fun tkFunV_elimPt)
    (hC.comp_fun tkFunV_inl) (hR.comp_fun tkFunV_inl))).iff
    (tkDef_inDisc (tkFun1_var (Sum.inr 0)) (hC'.comp_fun tkFunV_inl) (hR'.comp_fun tkFunV_inl))

/-- **The disc-to-disc property of a definable family is a definable condition on the
parameter.** -/
theorem tkDef_dtdp {C : Set (α ⊕ Fin 1 → M)} (hC : D.TKDef P C) {H : (α ⊕ Fin 1 → M) → M}
    (hH : D.TKFun1 P H) :
    D.TKDef P {u : α → M | D.Dtdp {t | (Sum.elim u fun _ => t) ∈ C}
      (fun t => H (Sum.elim u fun _ => t))} := by
  -- coordinates
  have v0 : D.TKFun1 P fun x : α ⊕ Fin 2 → M => x (Sum.inr 0) := tkFun1_var _
  have v1 : D.TKFun1 P fun x : α ⊕ Fin 2 → M => x (Sum.inr 1) := tkFun1_var _
  have y00 : D.TKFun1 P fun y : (α ⊕ Fin 2) ⊕ Fin 2 → M => y (Sum.inl (Sum.inr 0)) :=
    tkFun1_var _
  have y01 : D.TKFun1 P fun y : (α ⊕ Fin 2) ⊕ Fin 2 → M => y (Sum.inl (Sum.inr 1)) :=
    tkFun1_var _
  have y10 : D.TKFun1 P fun y : (α ⊕ Fin 2) ⊕ Fin 2 → M => y (Sum.inr 0) := tkFun1_var _
  have y11 : D.TKFun1 P fun y : (α ⊕ Fin 2) ⊕ Fin 2 → M => y (Sum.inr 1) := tkFun1_var _
  -- the family, read at the two levels
  have hX1 : D.TKDef P {z : (α ⊕ Fin 2) ⊕ Fin 1 → M |
      (Sum.elim (z ∘ Sum.inl ∘ Sum.inl) fun _ : Fin 1 => z (Sum.inr 0)) ∈ C} := by
    have hl : D.TKFunV P fun z : (α ⊕ Fin 2) ⊕ Fin 1 → M =>
        Sum.elim (z ∘ Sum.inl ∘ Sum.inl) fun _ : Fin 1 => z (Sum.inr 0) :=
      tkFunV_of_coords fun j => by
        rcases j with b | i
        · exact tkFun1_var (Sum.inl (Sum.inl b))
        · exact tkFun1_var (Sum.inr 0)
    exact hl.preimage hC
  have hl1 : D.TKFunV P fun z : (α ⊕ Fin 2) ⊕ Fin 1 → M =>
      Sum.elim (z ∘ Sum.inl ∘ Sum.inl) fun _ : Fin 1 => z (Sum.inr 0) :=
    tkFunV_of_coords fun j => by
      rcases j with b | i
      · exact tkFun1_var (Sum.inl (Sum.inl b))
      · exact tkFun1_var (Sum.inr 0)
  have hl2 : D.TKFunV P fun z : ((α ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 1 → M =>
      Sum.elim (z ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl) fun _ : Fin 1 => z (Sum.inr 0) :=
    tkFunV_of_coords fun j => by
      rcases j with b | i
      · exact tkFun1_var (Sum.inl (Sum.inl (Sum.inl b)))
      · exact tkFun1_var (Sum.inr 0)
  have hX2 : D.TKDef P {z : ((α ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 1 → M |
      (Sum.elim (z ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl) fun _ : Fin 1 => z (Sum.inr 0)) ∈ C} :=
    hl2.preimage hC
  have hG1 := hH.comp_fun hl1
  have hG2 := hH.comp_fun hl2
  -- the first half
  have h1 : D.TKDef P {u : α → M | ∀ w : Fin 2 → M, w 1 ≠ 0 →
      (∀ t, |D.vv (t - w 0)| < |D.vv (w 1)| → (Sum.elim u fun _ => t) ∈ C) →
      ∃ w' : Fin 2 → M, w' 1 ≠ 0 ∧ ∀ s, (|D.vv (s - w' 0)| < |D.vv (w' 1)| ↔
        ∃ t, |D.vv (t - w 0)| < |D.vv (w 1)| ∧ H (Sum.elim u fun _ => t) = s)} := by
    refine tkDef_forall (R := fun u (w : Fin 2 → M) => w 1 ≠ 0 →
      (∀ t, |D.vv (t - w 0)| < |D.vv (w 1)| → (Sum.elim u fun _ => t) ∈ C) →
      ∃ w' : Fin 2 → M, w' 1 ≠ 0 ∧ ∀ s, (|D.vv (s - w' 0)| < |D.vv (w' 1)| ↔
        ∃ t, |D.vv (t - w 0)| < |D.vv (w 1)| ∧ H (Sum.elim u fun _ => t) = s)) ?_
    refine (tkDef_ne_zero v1).imp ((tkDef_disc_subset v0 v1 hX1).imp ?_)
    refine tkDef_exists (R := fun (x : α ⊕ Fin 2 → M) (w' : Fin 2 → M) => w' 1 ≠ 0 ∧
      ∀ s, (|D.vv (s - w' 0)| < |D.vv (w' 1)| ↔ ∃ t, |D.vv (t - x (Sum.inr 0))| <
        |D.vv (x (Sum.inr 1))| ∧ H (Sum.elim (x ∘ Sum.inl) fun _ => t) = s)) ?_
    exact (tkDef_ne_zero y11).inter (tkDef_image_disc y00 y01 y10 y11 hG2)
  -- the second half
  have h2 : D.TKDef P {u : α → M | ∀ w : Fin 2 → M, w 1 ≠ 0 →
      (∀ s, |D.vv (s - w 0)| < |D.vv (w 1)| →
        ∃ t, (Sum.elim u fun _ => t) ∈ C ∧ H (Sum.elim u fun _ => t) = s) →
      ∃ w' : Fin 2 → M, w' 1 ≠ 0 ∧ ∀ t, (((Sum.elim u fun _ => t) ∈ C ∧
        |D.vv (H (Sum.elim u fun _ => t) - w 0)| < |D.vv (w 1)|) ↔
          |D.vv (t - w' 0)| < |D.vv (w' 1)|)} := by
    refine tkDef_forall (R := fun u (w : Fin 2 → M) => w 1 ≠ 0 →
      (∀ s, |D.vv (s - w 0)| < |D.vv (w 1)| →
        ∃ t, (Sum.elim u fun _ => t) ∈ C ∧ H (Sum.elim u fun _ => t) = s) →
      ∃ w' : Fin 2 → M, w' 1 ≠ 0 ∧ ∀ t, (((Sum.elim u fun _ => t) ∈ C ∧
        |D.vv (H (Sum.elim u fun _ => t) - w 0)| < |D.vv (w 1)|) ↔
          |D.vv (t - w' 0)| < |D.vv (w' 1)|)) ?_
    refine (tkDef_ne_zero v1).imp ((tkDef_disc_subset_image v0 v1 hX1 hG1).imp ?_)
    refine tkDef_exists (R := fun (x : α ⊕ Fin 2 → M) (w' : Fin 2 → M) => w' 1 ≠ 0 ∧
      ∀ t, (((Sum.elim (x ∘ Sum.inl) fun _ => t) ∈ C ∧
        |D.vv (H (Sum.elim (x ∘ Sum.inl) fun _ => t) - x (Sum.inr 0))| <
          |D.vv (x (Sum.inr 1))|) ↔ |D.vv (t - w' 0)| < |D.vv (w' 1)|)) ?_
    exact (tkDef_ne_zero y11).inter (tkDef_preimage_disc y00 y01 y10 y11 hX2 hG2)
  refine (h1.inter h2).congr ?_
  ext u
  exact dtdp_iff_vec.symm

end TKVFModel

end PseudoExp.Section2
