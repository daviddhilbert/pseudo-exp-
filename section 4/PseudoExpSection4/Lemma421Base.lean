module

public import PseudoExpSection4.FCGlue

/-!
# Lemma 4.21 with one `VF`-coordinate in the base

`Hyp4X.lemma_4_21_base`: let `Y ⊆ VF × KΔ^m`, `Z ⊆ VF × KΔ^{m'}` be `S`-definable with graded
`KΔ`-coordinates, contracted by steps (`stepF`) onto `RV`-pullbacks. If over every `t ∈ VF` the
fibers have the same class in `𝒪 ⌞ 𝒪`, then so have the contracted sets.

This is the case `n = 1` of the proof of Lemma 4.21, in the form of the paper: the bijection `F` of
the base making the fibers constant on polydiscs (`Hyp4X.exists_fc`, from Theorem 3.8) gives an
`RV`-pullback `B = ⋃ F(t) × Y_t`; Lemma 4.19 compares the contracted set with `B`
(`Hyp4X.τG_eq_of_bijOn`), and the class of `B` is computed fiber by fiber over the polydiscs of
`F(VF)` by Fubini in `K` (`Hyp4K.τG_fubini`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 PseudoExp.Section4
  Polynomial

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M} {S : Set M}

theorem τG_empty (H : D.Hyp4K S) {N : ℕ} (Fl : Finset (Fin N)) :
    τG H.vdd Fl (∅ : Set (Fin N → M)) = 0 := by
  unfold τG
  have : ∀ d, gpart Fl (∅ : Set (Fin N → M)) d = ∅ := fun d => by ext; simp [gpart]
  simp only [this, gclsR_empty H, mul_zero, Finset.sum_const_zero, map_zero]

theorem deg_relabel {N N' : ℕ} (σ : Fin N ≃ Fin N') (Fl : Finset (Fin N)) (z : Fin N → M) :
    deg (Fl.map σ.toEmbedding) (z ∘ σ.symm) = deg Fl z := by
  unfold deg
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  refine Finset.filter_congr fun l _ => ?_
  simp

/-- **Relabelling the coordinates of a set in `KΔ` does not change `τG`.** -/
theorem Hyp4K.τG_relabel_KΔ (H : D.Hyp4K S) {N N' : ℕ} (σ : Fin N ≃ Fin N')
    {Fl : Finset (Fin N)} {Zs : Set (Fin N → M)} (hZ : D.TKDef S Zs)
    (hZK : ∀ z ∈ Zs, ∀ j, z j ∈ D.KΔ) :
    τG H.vdd (Fl.map σ.toEmbedding) ((fun z => z ∘ σ.symm) '' Zs) = τG H.vdd Fl Zs := by
  have hNN : N = N' := by simpa using Fintype.card_congr σ
  subst hNN
  have hS := H.closed
  have hK' : ∀ z ∈ (fun z => z ∘ σ.symm) '' Zs, ∀ j, z j ∈ D.KΔ := by
    rintro _ ⟨z, hz, rfl⟩ j; exact hZK z hz _
  rw [τG_KΔ H le_rfl hK', τG_KΔ H le_rfl hZK]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 2
  have hpart : gpart (Fl.map σ.toEmbedding) ((fun z => z ∘ σ.symm) '' Zs) d =
      (fun z => z ∘ σ.symm) '' gpart Fl Zs d := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hd⟩
      exact ⟨z, ⟨hz, by rwa [deg_relabel] at hd⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hd⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, by rw [deg_relabel]; exact hd⟩
  rw [hpart, Set.image_image]
  exact H.cls_image_eq (tkDef_gpart hZ d)
    ((tkFunV_comp_map (D := D) (P := S) σ.symm).comp (tkFunV_codeF hS _)) (tkFunV_codeF hS _)
    (fun _ _ j => codeF_mem_K _ _ j) (fun _ _ j => codeF_mem_K _ _ j)
    fun z hz z' hz' => by
      constructor
      · intro e
        have := codeF_univ_inj_KΔ (fun j => hZK z hz.1 _) (fun j => hZK z' hz'.1 _) e
        rw [show z = z' from funext fun j => by simpa using congrFun this (σ j)]
      · intro e; rw [codeF_univ_inj_KΔ (hZK z hz.1) (hZK z' hz'.1) e]

open Classical in
theorem deg_snoc {q : ℕ} (Fl : Finset (Fin q)) (c : Fin q → M) (f : M) :
    deg (insert (Fin.last q) (Fl.map Fin.castSuccEmb)) (Fin.snoc c f : Fin (q + 1) → M) =
      deg Fl c + if f = 1 then 1 else 0 := by
  unfold deg
  rw [Finset.filter_insert]
  have hmap : (Fl.map Fin.castSuccEmb).filter (fun l => (Fin.snoc c f : Fin (q + 1) → M) l = 1) =
      (Fl.filter fun l => c l = 1).map Fin.castSuccEmb := by
    rw [Finset.filter_map]; congr 1
    refine Finset.filter_congr fun l _ => ?_; simp
  simp only [Fin.snoc_last]
  by_cases hf : f = 1
  · rw [if_pos hf, if_pos hf, Finset.card_insert_of_notMem (by
      rw [hmap]; simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      intro l _ h; exact Fin.castSucc_ne_last l h), hmap, Finset.card_map]
  · rw [if_neg hf, if_neg hf, hmap, Finset.card_map, add_zero]

/-- **A constant flag appended multiplies `τG` by `X` or `1`.** -/
theorem Hyp4K.τG_snoc_KΔ (H : D.Hyp4K S) {q : ℕ} {Fl : Finset (Fin q)} {A : Set (Fin q → M)}
    (hA : D.TKDef S A) (hAK : ∀ c ∈ A, ∀ j, c j ∈ D.KΔ) {f : M} (hf : f = 0 ∨ f = 1) :
    τG H.vdd (insert (Fin.last q) (Fl.map Fin.castSuccEmb))
      ((fun c => (Fin.snoc c f : Fin (q + 1) → M)) '' A) =
      toDE2 X ^ (if f = 1 then 1 else 0) * τG H.vdd Fl A := by
  classical
  have hS := H.closed
  have hfK : f ∈ D.KΔ := by
    rcases hf with rfl | rfl
    · exact D.lg_zero ▸ D.lg_mem_KΔ 0
    · exact D.K_subset_KΔ D.K.one_mem
  have hK' : ∀ z ∈ (fun c => (Fin.snoc c f : Fin (q + 1) → M)) '' A, ∀ j, z j ∈ D.KΔ := by
    rintro _ ⟨c, hc, rfl⟩ j
    induction j using Fin.lastCases with
    | last => simpa using hfK
    | cast j => simpa using hAK c hc j
  have hsnocTk : D.TKFunV S fun c : Fin q → M => (Fin.snoc c f : Fin (q + 1) → M) := by
    refine tkFunV_of_coords fun j => ?_
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      rcases hf with rfl | rfl
      · exact tkFun1_zero'
      · exact tkFun1_one'
    | cast j => simp only [Fin.snoc_castSucc]; exact tkFun1_var j
  have hcls : ∀ d, H.vdd.cls (D.toK (codeF D Finset.univ ''
      ((fun c => (Fin.snoc c f : Fin (q + 1) → M)) '' gpart Fl A d))) =
      H.vdd.cls (D.toK (codeF D Finset.univ '' gpart Fl A d)) := fun d => by
    rw [Set.image_image]
    exact H.cls_image_eq (tkDef_gpart hA d) (hsnocTk.comp (tkFunV_codeF hS _))
      (tkFunV_codeF hS _) (fun _ _ j => codeF_mem_K _ _ j) (fun _ _ j => codeF_mem_K _ _ j)
      fun c hc c' hc' => by
        constructor
        · intro e
          have := codeF_univ_inj_KΔ (hK' _ ⟨c, hc.1, rfl⟩) (hK' _ ⟨c', hc'.1, rfl⟩) e
          rw [show c = c' from funext fun j => by simpa using congrFun this j.castSucc]
        · intro e; rw [codeF_univ_inj_KΔ (hAK c hc.1) (hAK c' hc'.1) e]
  rw [τG_KΔ H le_rfl hK', τG_KΔ H (Nat.le_succ q) hAK]
  rcases hf with rfl | rfl
  · -- the flag `0`: the degrees do not change
    have hne : (0 : M) ≠ 1 := zero_ne_one
    simp only [hne, if_false, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    have : gpart (insert (Fin.last q) (Fl.map Fin.castSuccEmb))
        ((fun c => (Fin.snoc c (0 : M) : Fin (q + 1) → M)) '' A) d =
        (fun c => (Fin.snoc c (0 : M) : Fin (q + 1) → M)) '' gpart Fl A d := by
      ext z
      constructor
      · rintro ⟨⟨c, hc, rfl⟩, hd⟩
        rw [deg_snoc, if_neg hne, add_zero] at hd
        exact ⟨c, ⟨hc, hd⟩, rfl⟩
      · rintro ⟨c, ⟨hc, hd⟩, rfl⟩
        exact ⟨⟨c, hc, rfl⟩, by rw [deg_snoc, if_neg hne, add_zero]; exact hd⟩
    rw [this, hcls]
  · -- the flag `1`: the degrees go up by one
    simp only [if_true, pow_one]
    rw [← map_mul, Finset.mul_sum]
    congr 1
    have h0 : gpart (insert (Fin.last q) (Fl.map Fin.castSuccEmb))
        ((fun c => (Fin.snoc c (1 : M) : Fin (q + 1) → M)) '' A) 0 = ∅ := by
      ext z
      simp only [gpart, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨c, -, rfl⟩ h
      rw [deg_snoc] at h
      simp at h
    have hS' : ∀ d, gpart (insert (Fin.last q) (Fl.map Fin.castSuccEmb))
        ((fun c => (Fin.snoc c (1 : M) : Fin (q + 1) → M)) '' A) (d + 1) =
        (fun c => (Fin.snoc c (1 : M) : Fin (q + 1) → M)) '' gpart Fl A d := fun d => by
      ext z
      constructor
      · rintro ⟨⟨c, hc, rfl⟩, hd⟩
        rw [deg_snoc] at hd
        simp only [if_true] at hd
        exact ⟨c, ⟨hc, by omega⟩, rfl⟩
      · rintro ⟨c, ⟨hc, hd⟩, rfl⟩
        refine ⟨⟨c, hc, rfl⟩, ?_⟩
        rw [deg_snoc]
        simp only [if_true, hd]
    rw [Finset.sum_range_succ' _ (q + 1), h0]
    have hE : D.toK (∅ : Set (Fin (q + 1 + (q + 1) + (q + 1)) → M)) =
        (∅ : Set (Fin (q + 1 + (q + 1) + (q + 1)) → D.kSubstructure)) := rfl
    simp only [Set.image_empty, hE, H.cls_empty, map_zero, zero_mul, add_zero, hS', hcls]
    rw [Finset.sum_range_succ (fun i => X * (C (H.vdd.cls (D.toK
      (codeF D Finset.univ '' gpart Fl A i))) * X ^ i)) q.succ,
      gpart_eq_empty (Nat.lt_succ_self q)]
    have hE' : D.toK (∅ : Set (Fin (q + q + q) → M)) =
        (∅ : Set (Fin (q + q + q) → D.kSubstructure)) := rfl
    simp only [Set.image_empty, hE', H.cls_empty, map_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring

/-! ### The contracted set of a step, and the base case -/

theorem oneVFAt_stepF {m r : ℕ} {Y : Set (Fin (m + 1) → M)}
    (hYK : ∀ y ∈ Y, ∀ j : Fin m, y j.succ ∈ D.KΔ) {g : (Fin (m + 1) → M) → M}
    {h : (Fin (m + 1) → M) → (Fin r → M)} (hhK : ∀ y ∈ Y, ∀ t, h y t ∈ D.KΔ) :
    D.OneVFAt ((fun y => stepF (g y) (h y) y) '' Y) (Fin.castAdd r 0) := by
  rintro _ ⟨y, hy, rfl⟩ j hj
  refine Fin.addCases (fun i => ?_) (fun t => ?_) j hj
  · intro hi
    induction i using Fin.cases with
    | zero => exact absurd rfl hi
    | succ l =>
      simp only [stepF, Fin.append_left, Fin.cons_succ, Fin.tail]
      exact (D.lg_of_mem_KΔ (hYK y hy l)).symm
  · intro _
    simp only [stepF, Fin.append_right]
    exact (D.lg_of_mem_KΔ (hhK y hy t)).symm

theorem deg_stepF {m r : ℕ} (Fl : Finset (Fin m)) (a : M) (b : Fin r → M) (y : Fin (m + 1) → M) :
    deg ((Fl.map (Fin.succEmb m)).map (Fin.castAddEmb r)) (stepF a b y) = deg Fl (Fin.tail y) := by
  unfold deg
  rw [Finset.filter_map, Finset.filter_map, Finset.card_map, Finset.card_map]
  congr 1
  refine Finset.filter_congr fun l _ => ?_
  simp [stepF, Fin.tail]

theorem newFl_eq {m : ℕ} (Fl : Finset (Fin m)) (r : ℕ) :
    newFl Fl r = insert (Fin.last _)
      (((Fl.map (Fin.succEmb m)).map (Fin.castAddEmb r)).map Fin.castSuccEmb) := by
  simp only [newFl, Finset.map_map]
  rfl

open Classical in
theorem tkFunV_cmap0 (hS : TKClosed D S) {K : ℕ} {X : Set (Fin K → M)} (hX : D.TKDef S X)
    (o : Fin K) : D.TKFunV S (D.cmap0 X o) := by
  refine tkFunV_of_coords fun j => ?_
  induction j using Fin.lastCases with
  | cast j => simp only [cmap0, Fin.snoc_castSucc, lgv]; exact (tkFun1_var j).lg
  | last =>
    simp only [cmap0, Fin.snoc_last, flag0]
    refine tkFun1_of_graph ?_
    have hWi : D.TKDef S {w : Fin (K + 1) → M | o ∈ D.frozen X (D.lgv (Fin.init w))} := by
      have := (tkDef_mem_frozen' hX o).preimage_comp (Fin.castSucc : Fin K → Fin (K + 1))
      exact this.congr (by ext w; rfl)
    have h1 : D.TKDef S {w : Fin (K + 1) → M | w (Fin.last K) = 1} :=
      tkDef_eq (tkFun1_var _) (tkFun1_one' (D := D))
    have h0 : D.TKDef S {w : Fin (K + 1) → M | w (Fin.last K) = 0} :=
      tkDef_eq (tkFun1_var _) (tkFun1_zero' (D := D))
    refine ((hWi.inter h0).union (hWi.compl.inter h1)).congr ?_
    ext w
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff]
    by_cases hw : o ∈ D.frozen X (D.lgv (Fin.init w)) <;> simp [hw]

theorem flag0_congr {K : ℕ} {X : Set (Fin K → M)} {o : Fin K} {z z' : Fin K → M}
    (h : D.lgv z = D.lgv z') : D.flag0 X o z = D.flag0 X o z' := by
  unfold flag0; rw [h]

theorem snoc_append_relabel {K m : ℕ} (a : Fin K → M) (b : Fin m → M) (f : M) :
    (Fin.snoc (Fin.append a b) f : Fin (K + m + 1) → M) ∘ (finCongr (Nat.add_assoc K m 1)).symm =
      Fin.append a (Fin.snoc b f) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun l => ?_) j
  · have : (finCongr (Nat.add_assoc K m 1)).symm (Fin.castAdd (m + 1) i) =
        (Fin.castAdd m i).castSucc := Fin.ext rfl
    simp only [Function.comp_apply, this, Fin.snoc_castSucc, Fin.append_left]
  · induction l using Fin.lastCases with
    | last =>
      have : (finCongr (Nat.add_assoc K m 1)).symm (Fin.natAdd K (Fin.last m)) =
          Fin.last (K + m) := Fin.ext rfl
      simp only [Function.comp_apply, this, Fin.snoc_last, Fin.append_right]
    | cast l =>
      have : (finCongr (Nat.add_assoc K m 1)).symm (Fin.natAdd K l.castSucc) =
          (Fin.natAdd K l).castSucc := Fin.ext rfl
      simp only [Function.comp_apply, this, Fin.snoc_castSucc, Fin.append_right]

theorem flags_relabel {K m : ℕ} (Fl : Finset (Fin m)) :
    (insert (Fin.last (K + m)) ((Fl.map (Fin.natAddEmb K)).map Fin.castSuccEmb)).map
      (finCongr (Nat.add_assoc K m 1)).toEmbedding =
      (insert (Fin.last m) (Fl.map Fin.castSuccEmb)).map (Fin.natAddEmb K) := by
  ext j
  simp only [Finset.mem_map, Finset.mem_insert, Equiv.coe_toEmbedding, Fin.natAddEmb_apply,
    Fin.castSuccEmb_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with rfl | ⟨y, ⟨l, hl, rfl⟩, rfl⟩
    · exact ⟨Fin.last m, Or.inl rfl, Fin.ext (by simp)⟩
    · exact ⟨l.castSucc, Or.inr ⟨l, hl, rfl⟩, Fin.ext (by simp)⟩
  · rintro ⟨x, hx, rfl⟩
    rcases hx with rfl | ⟨l, hl, rfl⟩
    · exact ⟨Fin.last (K + m), Or.inl rfl, Fin.ext (by simp)⟩
    · exact ⟨(Fin.natAdd K l).castSucc, Or.inr ⟨Fin.natAdd K l, ⟨l, hl, rfl⟩, rfl⟩,
        Fin.ext (by simp)⟩

/-- The set in `KΔ` attached to `Y` and a map `F` of the base: the `lg`-data of `F(t)`, the fiber
over `t`, and the flag of the polydisc of `F(t)`. -/
def chatSet (D : TKVFModel hT hexp M) {m K : ℕ} (Y : Set (Fin (m + 1) → M)) (o : Fin K)
    (Fm : M → Fin K → M) : Set (Fin (K + (m + 1)) → M) :=
  {z | ∃ y ∈ Y, z = Fin.append (D.lgv (Fm (y 0)))
    (Fin.snoc (Fin.tail y) (D.flag0 (Set.range Fm) o (Fm (y 0))))}

/-- **One side of the base case.** The contracted set of a step on `Y` has the class of
`chatSet Y o Fm`, for a map `F` of the base making the fibers of `Y` constant on its
polydiscs. -/
theorem Hyp4X.τG_contr_eq_chat (H : D.Hyp4X S) {m r : ℕ} {Y : Set (Fin (m + 1) → M)}
    (hY : D.TKDef S Y) (hYK : ∀ y ∈ Y, ∀ j : Fin m, y j.succ ∈ D.KΔ) {Fl : Finset (Fin m)}
    {g : (Fin (m + 1) → M) → M} {h : (Fin (m + 1) → M) → (Fin r → M)}
    (hst : D.TKFunV S fun y => stepF (g y) (h y) y)
    (hinj : Set.InjOn (fun y => stepF (g y) (h y) y) Y) (hhK : ∀ y ∈ Y, ∀ t, h y t ∈ D.KΔ)
    (hpb : D.IsRVPullback ((fun y => stepF (g y) (h y) y) '' Y))
    {K : ℕ} {o : Fin K} (ho : o.val = 0) {Fm : M → Fin K → M}
    (hFdef : D.TKFunV S fun v : Fin 1 → M => Fm (v 0)) (hFinj : Function.Injective Fm)
    (hFpb : D.IsRVPullback (Set.range Fm)) (hFdefR : D.TKDef S (Set.range Fm))
    (hFone : D.OneVFAt (Set.range Fm) o)
    (hFconst : ∀ t t', D.lgv (Fm t) = D.lgv (Fm t') → fibAt Y t = fibAt Y t') :
    τG H.vdd (newFl Fl r) (D.cmap0 ((fun y => stepF (g y) (h y) y) '' Y) (Fin.castAdd r 0) ''
      ((fun y => stepF (g y) (h y) y) '' Y)) =
      τG H.vdd ((insert (Fin.last m) (Fl.map Fin.castSuccEmb)).map (Fin.natAddEmb K))
        (chatSet D Y o Fm) := by
  classical
  have hS := H.closed
  set φ := fun y : Fin (m + 1) → M => stepF (g y) (h y) y
  set X := φ '' Y
  have hX : D.TKDef S X := tkDef_image hY hst
  have hXo := oneVFAt_stepF (g := g) hYK hhK
  set FlX := (Fl.map (Fin.succEmb m)).map (Fin.castAddEmb r)
  have hFlX : ∀ l ∈ FlX, l ≠ Fin.castAdd r 0 := by
    intro l hl
    simp only [FlX, Finset.mem_map, Fin.castAddEmb_apply, Fin.coe_succEmb] at hl
    obtain ⟨_, ⟨l', -, rfl⟩, rfl⟩ := hl
    intro e
    exact Fin.succ_ne_zero l' (Fin.castAdd_injective _ _ e)
  -- (1) contraction
  have E1 : τG H.vdd (newFl Fl r) (D.cmap0 X (Fin.castAdd r 0) '' X) = τG H.vdd FlX X := by
    rw [newFl_eq]; exact H.τG_cmap0 hX hXo hFlX
  -- (2) the `RV`-pullback `B = ⋃ F(t) × Y_t`
  let ψ : (Fin (m + 1) → M) → Fin (K + m) → M := fun y => Fin.append (Fm (y 0)) (Fin.tail y)
  have hψ : D.TKFunV S ψ := by
    refine tkFunV_of_coords fun j => ?_
    refine Fin.addCases (fun i => ?_) (fun l => ?_) j
    · simp only [ψ, Fin.append_left]
      exact ((tkFunV_comp_map (D := D) (P := S) (fun _ : Fin 1 => (0 : Fin (m + 1)))).comp
        hFdef).coord i
    · simp only [ψ, Fin.append_right, Fin.tail]; exact tkFun1_var _
  set BY := ψ '' Y
  have hBY : D.TKDef S BY := tkDef_image hY hψ
  have hψinj : Set.InjOn ψ Y := by
    intro y _ y' _ e
    have e1 : Fm (y 0) = Fm (y' 0) := by
      funext i; have := congrFun e (Fin.castAdd m i); simpa [ψ] using this
    have e2 : Fin.tail y = Fin.tail y' := by
      funext l; have := congrFun e (Fin.natAdd K l); simpa [ψ] using this
    rw [← Fin.cons_self_tail y, ← Fin.cons_self_tail y', hFinj e1, e2]
  have hcons : ∀ y ∈ Y, Fin.tail y ∈ fibAt Y (y 0) := fun y hy => by
    show Fin.cons (y 0) (Fin.tail y) ∈ Y; rwa [Fin.cons_self_tail]
  have hBYpb : D.IsRVPullback BY := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨F₀, hF₀⟩ := hFpb (Fm (y 0)) ⟨y 0, rfl⟩
    refine ⟨(Fin.castAdd m) '' F₀ ∪ Set.range (Fin.natAdd K), ?_⟩
    ext z
    constructor
    · rintro ⟨⟨y', hy', rfl⟩, hl⟩
      refine ⟨hl, fun j hj => ?_⟩
      rcases hj with ⟨i, hi, rfl⟩ | ⟨l, rfl⟩
      · have hl1 : D.lgv (Fm (y' 0)) = D.lgv (Fm (y 0)) := by
          funext i'; have := congrFun hl (Fin.castAdd m i'); simpa [ψ, lgv] using this
        have hmem : Fm (y' 0) ∈ D.lgFiber (Set.range Fm) (D.lgv (Fm (y 0))) := ⟨⟨_, rfl⟩, hl1⟩
        rw [hF₀] at hmem
        have := hmem.2 i hi
        simp only [ψ, Fin.append_left, lgv] at this ⊢
        exact this
      · have := congrFun hl (Fin.natAdd K l)
        simp only [ψ, lgv, Fin.append_right, Fin.tail] at this ⊢
        rw [← this]; exact (D.lg_of_mem_KΔ (hYK y' hy' l)).symm
    · rintro ⟨hl, hfr⟩
      refine ⟨?_, hl⟩
      have ha : (fun i => z (Fin.castAdd m i)) ∈ D.rvPolydisc (D.lgv (Fm (y 0))) F₀ := by
        refine ⟨funext fun i => ?_, fun i hi => ?_⟩
        · have := congrFun hl (Fin.castAdd m i); simpa [ψ, lgv] using this
        · have := hfr (Fin.castAdd m i) (Or.inl ⟨i, hi, rfl⟩)
          simpa [ψ, lgv] using this
      rw [← hF₀] at ha
      obtain ⟨⟨t'', ht''⟩, hl''⟩ := ha
      have hc : (fun l => z (Fin.natAdd K l)) = Fin.tail y := by
        funext l
        have := hfr (Fin.natAdd K l) (Or.inr ⟨l, rfl⟩)
        simp only [ψ, lgv, Fin.append_right, Fin.tail] at this
        rw [this, D.lg_of_mem_KΔ (hYK y hy l)]
        rfl
      have hfeq := hFconst t'' (y 0) (by rw [ht'']; exact hl'')
      have hy'' : (Fin.cons t'' (Fin.tail y) : Fin (m + 1) → M) ∈ Y := by
        have := hcons y hy
        rw [← hfeq] at this
        exact this
      refine ⟨Fin.cons t'' (Fin.tail y), hy'', ?_⟩
      funext j
      refine Fin.addCases (fun i => ?_) (fun l => ?_) j
      · simp only [ψ, Fin.append_left, Fin.cons_zero]; rw [ht'']
      · simp only [ψ, Fin.append_right, Fin.tail_cons]
        exact (congrFun hc l).symm
  have hBYo : D.OneVFAt BY (Fin.castAdd m o) := by
    rintro _ ⟨y, hy, rfl⟩ j hj
    refine Fin.addCases (fun i => ?_) (fun l => ?_) j hj
    · intro hi
      simp only [ψ, Fin.append_left]
      exact hFone _ ⟨y 0, rfl⟩ i (fun e => hi (by rw [e]))
    · intro _
      simp only [ψ, Fin.append_right, Fin.tail]
      exact (D.lg_of_mem_KΔ (hYK y hy l)).symm
  set FlB := Fl.map (Fin.natAddEmb K)
  have hFlB : ∀ l ∈ FlB, l ≠ Fin.castAdd m o := by
    intro l hl
    simp only [FlB, Finset.mem_map, Fin.natAddEmb_apply] at hl
    obtain ⟨l', -, rfl⟩ := hl
    intro e
    have := congrArg Fin.val e
    simp at this; omega
  obtain ⟨g0, hg0, hg0b, hg0inv⟩ := tkFunV_invOn hY hX H.zero_mem hst
    ⟨fun y hy => ⟨y, hy, rfl⟩, hinj, fun x hx => hx⟩
  have hψb : Set.BijOn ψ Y BY := hψinj.bijOn_image
  have E2 : τG H.vdd FlX X = τG H.vdd FlB BY := by
    refine H.τG_eq_of_bijOn hX hBY hpb hBYpb (o := Fin.castAdd r 0) (by simp) hXo
      (o' := Fin.castAdd m o) (by simp [ho]) hBYo hFlX hFlB (f := fun x => ψ (g0 x))
      (hg0.comp hψ) (hψb.comp hg0b) ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [hg0inv y hy]
    simp only [FlB, ψ, deg_natAdd, FlX, φ, deg_stepF]
  -- (3) contraction of `B`
  have hBYK : ∀ z ∈ BY, ∀ l ∈ FlB, l ≠ Fin.castAdd m o := fun _ _ l hl => hFlB l hl
  have E3 : τG H.vdd FlB BY = τG H.vdd (insert (Fin.last _) (FlB.map Fin.castSuccEmb))
      (D.cmap0 BY (Fin.castAdd m o) '' BY) :=
    (H.τG_cmap0 hBY hBYo hFlB).symm
  -- (4) relabelling to `chatSet`
  have hflag : ∀ y ∈ Y, D.flag0 BY (Fin.castAdd m o) (ψ y) =
      D.flag0 (Set.range Fm) o (Fm (y 0)) := by
    intro y hy
    unfold flag0
    congr 1
    apply propext
    constructor
    · intro hfr a ⟨t'', ht''⟩ hla
      subst ht''
      have hfeq := hFconst t'' (y 0) hla
      have hy'' : (Fin.cons t'' (Fin.tail y) : Fin (m + 1) → M) ∈ Y := by
        have := hcons y hy; rw [← hfeq] at this; exact this
      have := hfr (ψ (Fin.cons t'' (Fin.tail y))) ⟨_, hy'', rfl⟩ (by
        funext j
        refine Fin.addCases (fun i => ?_) (fun l => ?_) j
        · have := congrFun hla i; simpa [ψ, lgv] using this
        · simp [ψ, lgv, Fin.tail])
      simpa [ψ, lgv] using this
    · intro hfr z' ⟨y', hy', hz'⟩ hl
      subst hz'
      have hl1 : D.lgv (Fm (y' 0)) = D.lgv (Fm (y 0)) := by
        funext i'; have := congrFun hl (Fin.castAdd m i'); simpa [ψ, lgv] using this
      have := hfr (Fm (y' 0)) ⟨_, rfl⟩ hl1
      simpa [ψ, lgv] using this
  have hCY : (fun z => z ∘ (finCongr (Nat.add_assoc K m 1)).symm) ''
      (D.cmap0 BY (Fin.castAdd m o) '' BY) = chatSet D Y o Fm := by
    ext z
    constructor
    · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      refine ⟨y, hy, ?_⟩
      have hl : D.lgv (ψ y) = Fin.append (D.lgv (Fm (y 0))) (Fin.tail y) := by
        funext j
        refine Fin.addCases (fun i => ?_) (fun l => ?_) j
        · simp [ψ, lgv]
        · simp only [ψ, lgv, Fin.append_right, Fin.tail]
          exact D.lg_of_mem_KΔ (hYK y hy l)
      simp only [cmap0, hl, hflag y hy]
      exact snoc_append_relabel _ _ _
    · rintro ⟨y, hy, rfl⟩
      refine ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
      have hl : D.lgv (ψ y) = Fin.append (D.lgv (Fm (y 0))) (Fin.tail y) := by
        funext j
        refine Fin.addCases (fun i => ?_) (fun l => ?_) j
        · simp [ψ, lgv]
        · simp only [ψ, lgv, Fin.append_right, Fin.tail]
          exact D.lg_of_mem_KΔ (hYK y hy l)
      simp only [cmap0, hl, hflag y hy]
      exact snoc_append_relabel _ _ _
  have hCYdef : D.TKDef S (D.cmap0 BY (Fin.castAdd m o) '' BY) :=
    tkDef_image hBY (tkFunV_cmap0 hS hBY _)
  have hCYK : ∀ z ∈ D.cmap0 BY (Fin.castAdd m o) '' BY, ∀ j, z j ∈ D.KΔ := by
    rintro _ ⟨z, -, rfl⟩ j; exact cmap0_mem_KΔ z j
  have E4 := H.τG_relabel_KΔ (finCongr (Nat.add_assoc K m 1))
    (Fl := insert (Fin.last _) (FlB.map Fin.castSuccEmb)) hCYdef hCYK
  rw [hCY, flags_relabel] at E4
  rw [E1, E2, E3, ← E4]

theorem tkDef_chatSet (hS : TKClosed D S) {m K : ℕ} {Y : Set (Fin (m + 1) → M)}
    (hY : D.TKDef S Y) {o : Fin K} {Fm : M → Fin K → M}
    (hFdef : D.TKFunV S fun v : Fin 1 → M => Fm (v 0)) (hFdefR : D.TKDef S (Set.range Fm)) :
    D.TKDef S (chatSet D Y o Fm) := by
  have hF0 : D.TKFunV S fun y : Fin (m + 1) → M => Fm (y 0) :=
    (tkFunV_comp_map (D := D) (P := S) (fun _ : Fin 1 => (0 : Fin (m + 1)))).comp hFdef
  have hmap : D.TKFunV S fun y : Fin (m + 1) → M =>
      (Fin.append (D.lgv (Fm (y 0))) (Fin.snoc (Fin.tail y)
        (D.flag0 (Set.range Fm) o (Fm (y 0)))) : Fin (K + (m + 1)) → M) := by
    refine tkFunV_of_coords fun j => ?_
    refine Fin.addCases (fun i => ?_) (fun l => ?_) j
    · simp only [Fin.append_left, lgv]; exact (hF0.coord i).lg
    · simp only [Fin.append_right]
      induction l using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        have := (hF0.comp (tkFunV_cmap0 hS hFdefR o)).coord (Fin.last K)
        simpa [cmap0] using this
      | cast l => simp only [Fin.snoc_castSucc, Fin.tail]; exact tkFun1_var _
  refine (tkDef_image hY hmap).congr ?_
  ext z
  simp only [chatSet, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩

theorem chatSet_KΔ {m K : ℕ} {Y : Set (Fin (m + 1) → M)}
    (hYK : ∀ y ∈ Y, ∀ j : Fin m, y j.succ ∈ D.KΔ) (o : Fin K) (Fm : M → Fin K → M) :
    ∀ z ∈ chatSet D Y o Fm, ∀ j, z j ∈ D.KΔ := by
  rintro _ ⟨y, hy, rfl⟩ j
  refine Fin.addCases (fun i => ?_) (fun l => ?_) j
  · simp only [Fin.append_left, lgv]; exact D.lg_mem_KΔ _
  · simp only [Fin.append_right]
    induction l using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact flag0_mem_KΔ _ _ _
    | cast l => simp only [Fin.snoc_castSucc, Fin.tail]; exact hYK y hy l

/-- The fiber of `chatSet` over the `lg`-data of a point of the base. -/
theorem vfib_chatSet {m K : ℕ} {Y : Set (Fin (m + 1) → M)} {o : Fin K} {Fm : M → Fin K → M}
    (hFconst : ∀ t t', D.lgv (Fm t) = D.lgv (Fm t') → fibAt Y t = fibAt Y t') (t₀ : M) :
    vfib (chatSet D Y o Fm) (D.lgv (Fm t₀)) =
      (fun c => (Fin.snoc c (D.flag0 (Set.range Fm) o (Fm t₀)) : Fin (m + 1) → M)) ''
        fibAt Y t₀ := by
  ext c'
  simp only [vfib, chatSet, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨y, hy, e⟩
    have e1 : D.lgv (Fm t₀) = D.lgv (Fm (y 0)) := by
      funext i; have := congrFun e (Fin.castAdd _ i); simpa using this
    have e2 : c' = Fin.snoc (Fin.tail y) (D.flag0 (Set.range Fm) o (Fm (y 0))) := by
      funext l; have := congrFun e (Fin.natAdd _ l); simpa using this
    refine ⟨Fin.tail y, ?_, ?_⟩
    · rw [hFconst t₀ (y 0) e1]
      show Fin.cons (y 0) (Fin.tail y) ∈ Y
      rwa [Fin.cons_self_tail]
    · rw [e2, flag0_congr e1]
  · rintro ⟨c, hc, rfl⟩
    exact ⟨Fin.cons t₀ c, hc, by simp⟩

theorem vfib_chatSet_empty {m K : ℕ} {Y : Set (Fin (m + 1) → M)} {o : Fin K}
    {Fm : M → Fin K → M} {u : Fin K → M} (hu : ¬ ∃ t, D.lgv (Fm t) = u) :
    vfib (chatSet D Y o Fm) u = ∅ := by
  ext c'
  simp only [vfib, chatSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  intro y _ e
  refine hu ⟨y 0, ?_⟩
  funext i; have := congrFun e (Fin.castAdd _ i); simpa using this.symm

theorem tkDef_fibAt {m : ℕ} {Y : Set (Fin (m + 1) → M)} (hY : D.TKDef S Y) (t : M) :
    D.TKDef (tkClosure D (S ∪ {t})) (fibAt Y t) := by
  have ht : t ∈ tkClosure D (S ∪ {t}) := subset_tkClosure _ (Or.inr rfl)
  have hm : D.TKFunV (tkClosure D (S ∪ {t})) fun c : Fin m → M =>
      (Fin.cons t c : Fin (m + 1) → M) := by
    refine tkFunV_of_coords fun j => ?_
    refine Fin.cases ?_ (fun l => ?_) j
    · simp only [Fin.cons_zero]; exact tkFun1_const ht
    · simp only [Fin.cons_succ]; exact tkFun1_var l
  exact hm.preimage (hY.mono subset_tkClosure_left)

/-- **Lemma 4.21, the case of one `VF`-coordinate in the base.** Two sets in `VF × KΔ^m`,
`VF × KΔ^{m'}` with graded `KΔ`-coordinates, contracted by steps onto `RV`-pullbacks, whose fibers
over every point of `VF` have the same class in `𝒪 ⌞ 𝒪`, have contracted sets with the same
class. -/
theorem Hyp4X.lemma_4_21_base (H : D.Hyp4X S) (hF : VdDFamily H.vdd) {m m' r r' : ℕ}
    {Y : Set (Fin (m + 1) → M)} {Z : Set (Fin (m' + 1) → M)} (hY : D.TKDef S Y)
    (hZ : D.TKDef S Z) (hYK : ∀ y ∈ Y, ∀ j : Fin m, y j.succ ∈ D.KΔ)
    (hZK : ∀ y ∈ Z, ∀ j : Fin m', y j.succ ∈ D.KΔ) {Fl : Finset (Fin m)} {Fl' : Finset (Fin m')}
    {g : (Fin (m + 1) → M) → M} {h : (Fin (m + 1) → M) → (Fin r → M)}
    {g' : (Fin (m' + 1) → M) → M} {h' : (Fin (m' + 1) → M) → (Fin r' → M)}
    (hst : D.TKFunV S fun y => stepF (g y) (h y) y)
    (hinj : Set.InjOn (fun y => stepF (g y) (h y) y) Y) (hhK : ∀ y ∈ Y, ∀ t, h y t ∈ D.KΔ)
    (hpb : D.IsRVPullback ((fun y => stepF (g y) (h y) y) '' Y))
    (hst' : D.TKFunV S fun y => stepF (g' y) (h' y) y)
    (hinj' : Set.InjOn (fun y => stepF (g' y) (h' y) y) Z) (hhK' : ∀ y ∈ Z, ∀ t, h' y t ∈ D.KΔ)
    (hpb' : D.IsRVPullback ((fun y => stepF (g' y) (h' y) y) '' Z))
    (hfib : ∀ t, τG H.vdd Fl (fibAt Y t) = τG H.vdd Fl' (fibAt Z t)) :
    τG H.vdd (newFl Fl r) (D.cmap0 ((fun y => stepF (g y) (h y) y) '' Y) (Fin.castAdd r 0) ''
      ((fun y => stepF (g y) (h y) y) '' Y)) =
    τG H.vdd (newFl Fl' r') (D.cmap0 ((fun y => stepF (g' y) (h' y) y) '' Z) (Fin.castAdd r' 0) ''
      ((fun y => stepF (g' y) (h' y) y) '' Z)) := by
  have hS := H.closed
  obtain ⟨K, o, Fm, ho, hFdef, hFinj, hFpb, hFdefR, hFone, hFconst⟩ :=
    H.exists_fc hY hZ hYK hZK
  have hcY : ∀ t t', D.lgv (Fm t) = D.lgv (Fm t') → fibAt Y t = fibAt Y t' :=
    fun t t' e => Set.ext fun c => (hFconst t t' e).1 c
  have hcZ : ∀ t t', D.lgv (Fm t) = D.lgv (Fm t') → fibAt Z t = fibAt Z t' :=
    fun t t' e => Set.ext fun c => (hFconst t t' e).2 c
  rw [H.τG_contr_eq_chat hY hYK hst hinj hhK hpb ho hFdef hFinj hFpb hFdefR hFone hcY,
    H.τG_contr_eq_chat hZ hZK hst' hinj' hhK' hpb' ho hFdef hFinj hFpb hFdefR hFone hcZ]
  refine H.τG_fubini hF (tkDef_chatSet hS hY hFdef hFdefR) (tkDef_chatSet hS hZ hFdef hFdefR)
    (chatSet_KΔ hYK o Fm) (chatSet_KΔ hZK o Fm) fun u => ?_
  by_cases hu : ∃ t, D.lgv (Fm t) = u
  · obtain ⟨t₀, rfl⟩ := hu
    rw [vfib_chatSet hcY t₀, vfib_chatSet hcZ t₀]
    let H' := (H.change (S := S) (A := {t₀}) (Set.finite_singleton t₀)).toHyp4K
    have e : H'.vdd = H.vdd := rfl
    have hfY : ∀ c ∈ fibAt Y t₀, ∀ j, c j ∈ D.KΔ := fun c hc j => by
      have := hYK _ hc j; simpa using this
    have hfZ : ∀ c ∈ fibAt Z t₀, ∀ j, c j ∈ D.KΔ := fun c hc j => by
      have := hZK _ hc j; simpa using this
    have h1 := H'.τG_snoc_KΔ (Fl := Fl) (tkDef_fibAt hY t₀) hfY (flag0_mem (D := D) (Set.range Fm) o (Fm t₀))
    have h2 := H'.τG_snoc_KΔ (Fl := Fl') (tkDef_fibAt hZ t₀) hfZ (flag0_mem (D := D) (Set.range Fm) o (Fm t₀))
    rw [e] at h1 h2
    rw [h1, h2, hfib t₀]
  · rw [vfib_chatSet_empty hu, vfib_chatSet_empty hu, τG_empty H.toHyp4K, τG_empty H.toHyp4K]

end TKVFModel

end PseudoExp.Section2
