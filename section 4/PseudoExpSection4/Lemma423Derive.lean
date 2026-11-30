module

public import PseudoExpSection4.YinCited
public import PseudoExpSection2.DimensionRank

/-!
# Lemma 4.23 from Yin I, Lemma 5.26

The proof: take a `K`-partition `p` of `A ⊆ VF^2 × KΔ^m`; the map `x ↦ (x, p(x))` is relatively
unary in both coordinates, and Yin I, Lemma 5.26 applies to the fibers of `p`, which are definable
in the `T_convex`-reduct (`KPartition.cDefOn_slice`). The paper first glued the data of Yin I by
compactness; since its correction of 30 November 2026 it states the lemma modulo `isp` and glues
the classes, as here.

The gluing is done on the classes: the standard contractions of `A` and of
`{(x, p(x))}` have the same class (`contrVal_appTail`), and the classes are glued over the values
of `p` (`glue_slices`). In each fiber the flags are constant (the `KΔ`-coordinates of `x` are put
into `p`), so the class there is `X^δ` times the class without flags (`contrVal_flags_shift`), and
Yin I, Lemma 5.26 with `swap_two` compares the two orders.

* `Hyp4X.swap2_of_yin`: for `A ⊆ VF^2 × KΔ^m` definable over the base, standard contractions of
  `A` and of `A` with its two `VF`-coordinates exchanged have the same class.
* `Hyp4X.lemma423Input_of_yin`: **Lemma 4.23** in the form `Lemma423Input` used by Lemma 4.24.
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

/-! ### Parameters -/

theorem exists_finite_params {α : Type*} {X : Set (α → M)} (h : D.TKDef S X) :
    ∃ A0 : Set M, A0.Finite ∧ A0 ⊆ S ∧ (letI := D.toLTKStructure; A0.Definable (LTK L) X) := by
  let _ := D.toLTKStructure
  obtain ⟨A0, hA0S, h0⟩ := Set.definable_iff_finitely_definable.mp h
  exact ⟨A0, A0.finite_toSet, hA0S, h0⟩

/-- The map of a `K`-partition is definable over finitely many parameters. -/
theorem KPartition.exists_tkFunV {n : ℕ} {A : Set (Fin n → M)} (Pk : D.KPartition A) :
    ∃ B0 : Set M, B0.Finite ∧ D.TKFunV B0 Pk.p := by
  let _ := D.toLTKStructure
  obtain ⟨B0', -, hdef⟩ := Set.definable_iff_finitely_definable.mp Pk.definable
  set B0 : Set M := ↑B0'
  refine ⟨B0, B0'.finite_toSet, ?_⟩
  have := hdef.preimage_comp (finSumFinEquiv.symm : Fin (n + Pk.m) → Fin n ⊕ Fin Pk.m)
  refine (show D.TKDef B0 _ from this).congr ?_
  ext v
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_def]
  constructor
  · intro h; funext j; have := congrFun h j; simpa using this
  · intro h; funext j; have := congrFun h j; simpa using this

/-! ### The exchange and appended coordinates -/

theorem swp2_castAdd_zero {k : ℕ} (i : Fin (0 + 1 + 1)) :
    swp2 0 k (Fin.castAdd k i) =
      Fin.castAdd k (Equiv.swap (Fin.castSucc (Fin.last 0)) (Fin.last (0 + 1)) i) := by
  unfold swp2
  exact (Fin.castAdd_injective (0 + 1 + 1) k).swap_apply _ _ _

theorem swapLast_appTail {m l : ℕ} (p : (Fin (0 + 1 + 1 + m) → M) → (Fin l → M))
    (A : Set (Fin (0 + 1 + 1 + m) → M)) :
    swapLast (appTail p '' A) = appTail (fun x => p (x ∘ swp2 0 m)) '' swapLast A := by
  have hcomm : ∀ x : Fin (0 + 1 + 1 + m) → M,
      appTail p x ∘ swp2 0 (m + l) = appTail (fun x => p (x ∘ swp2 0 m)) (x ∘ swp2 0 m) := by
    intro x
    funext z
    refine Fin.addCases (fun i => ?_) (fun j => ?_) z
    · simp only [Function.comp_apply]
      rw [swp2_castAdd_zero, appTail_castAdd, appTail_castAdd, Function.comp_apply,
        swp2_castAdd_zero]
    · simp only [Function.comp_apply, swp2_natAdd]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · rw [appTail_natAdd_castAdd, appTail_natAdd_castAdd, Function.comp_apply, swp2_natAdd]
      · rw [appTail_natAdd_natAdd, appTail_natAdd_natAdd, comp_swp2_comp_swp2']
  ext z
  constructor
  · rintro ⟨x, hx, hxe⟩
    refine ⟨x ∘ swp2 0 m, ?_, ?_⟩
    · show (x ∘ swp2 0 m) ∘ swp2 0 m ∈ A
      rwa [comp_swp2_comp_swp2']
    · rw [← hcomm, hxe, comp_swp2_comp_swp2']
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w ∘ swp2 0 m, hw, ?_⟩
    show appTail p (w ∘ swp2 0 m) = appTail (fun x => p (x ∘ swp2 0 m)) w ∘ swp2 0 (m + l)
    rw [← comp_swp2_comp_swp2' (appTail p (w ∘ swp2 0 m)), hcomm, comp_swp2_comp_swp2']

theorem sliceJ_swapLast {q l : ℕ} (J : Fin l → Fin q) (Y : Set (Fin (0 + 1 + 1 + q) → M))
    (d : Fin l → M) : sliceJ (k := 0 + 1 + 1) J (swapLast Y) d = swapLast (sliceJ J Y d) := by
  ext y
  simp only [sliceJ, swapLast, Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply,
    swp2_natAdd]

theorem sliceJ_appTail {n q l : ℕ} (p : (Fin (n + q) → M) → (Fin l → M)) (A : Set (Fin (n + q) → M))
    (d : Fin l → M) :
    sliceJ (k := n) (fun i : Fin l => Fin.natAdd q i) (appTail p '' A) d =
      appTail (fun _ => d) '' {x | x ∈ A ∧ p x = d} := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hd⟩
    have hpd : p x = d := by
      funext i; have := hd i; rwa [appTail_natAdd_natAdd] at this
    refine ⟨x, ⟨hx, hpd⟩, ?_⟩
    funext z
    refine Fin.addCases (fun i => ?_) (fun j => ?_) z
    · simp [appTail]
    · simp [appTail, hpd]
  · rintro ⟨x, ⟨hx, hpd⟩, rfl⟩
    refine ⟨⟨x, hx, ?_⟩, fun i => ?_⟩
    · funext z
      refine Fin.addCases (fun i => ?_) (fun j => ?_) z
      · simp [appTail]
      · simp [appTail, hpd]
    · rw [appTail_natAdd_natAdd]

/-! ### The derivation -/

theorem split_append {n q : ℕ} (x : Fin (n + q) → M) :
    Fin.append (fun i => x (Fin.castAdd q i)) (fun j => x (Fin.natAdd n j)) = x := by
  funext z; refine Fin.addCases (fun i => ?_) (fun j => ?_) z <;> simp

theorem tail_mem_KΔ' {n q : ℕ} {A : Set (Fin (n + q) → M)} (hK : D.KTail A) {x : Fin (n + q) → M}
    (hx : x ∈ A) (j : Fin q) : x (Fin.natAdd n j) ∈ D.KΔ :=
  hK (fun i => x (Fin.castAdd q i)) (fun j => x (Fin.natAdd n j))
    (show Fin.append _ _ ∈ A by rw [split_append]; exact hx) j

theorem vfib_swapLast_tail {m : ℕ} {X : Set (Fin (0 + 1 + 1 + m) → M)} {a : Fin (0 + 1 + 1) → M}
    {t : Fin m → M} (ht : t ∈ vfib (swapLast X) a) :
    ∃ x ∈ X, (fun j => x (Fin.natAdd (0 + 1 + 1) j)) = t := by
  have h1 : (Fin.append a t : Fin (0 + 1 + 1 + m) → M) ∘ swp2 0 m ∈ X := ht
  refine ⟨_, h1, ?_⟩
  funext j
  simp only [Function.comp_apply, swp2_natAdd, Fin.append_right]

/-- **Lemma 4.23, in the form used for Lemma 4.24** (from Yin I, Lemma 5.26): for a set
`A ⊆ VF^2 × KΔ^m` definable over the base, the standard contractions of `A` and of `A` with its
two `VF`-coordinates exchanged have the same class. -/
theorem Hyp4X.swap2_of_yin (H : D.Hyp4X S) (hF : VdDFamily H.vdd) (hY : YinLemma526 D H.vdd)
    {m : ℕ} {Fl : Finset (Fin m)} {A : Set (Fin (0 + 1 + 1 + m) → M)} (hA : D.TKDef S A)
    (hK : D.KTail A) {c c' : DimEuler2} (hc : ContrVal S H.vdd (0 + 1 + 1) m Fl A c)
    (hc' : ContrVal S H.vdd (0 + 1 + 1) m Fl (swapLast A) c') : c = c' := by
  -- a `K`-partition of `A`, over `S` and finitely many parameters
  obtain ⟨A0, hA0, hA0S, hA0d⟩ := exists_finite_params hA
  obtain ⟨Pk, hPkc⟩ := exists_kPartition_of_definable D H.tconvex H.res H.val hA0 hA0d
  obtain ⟨B0, hB0, hp⟩ := Pk.exists_tkFunV
  let H₁ := H.change hB0
  have hSS₁ : S ⊆ tkClosure D (S ∪ B0) := subset_tkClosure_left
  -- the partition together with the `KΔ`-coordinates of the point
  let p' : (Fin (0 + 1 + 1 + m) → M) → (Fin (Pk.m + m) → M) :=
    fun x => Fin.append (Pk.p x) fun j => x (Fin.natAdd (0 + 1 + 1) j)
  have hp' : D.TKFunV (tkClosure D (S ∪ B0)) p' := by
    refine tkFunV_of_coords fun z => ?_
    refine Fin.addCases (fun i => ?_) (fun j => ?_) z
    · simp only [p', Fin.append_left]
      exact (hp.mono' (fun _ h => subset_tkClosure _ (Or.inr h))).coord i
    · simp only [p', Fin.append_right]; exact tkFun1_var _
  have hp'K : ∀ x ∈ A, ∀ i, p' x i ∈ D.KΔ := by
    intro x hx i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [p', Fin.append_left]; exact Pk.mem x i
    · simp only [p', Fin.append_right]; exact tail_mem_KΔ' hK hx j
  have hp'' : D.TKFunV (tkClosure D (S ∪ B0)) fun x => p' (x ∘ swp2 0 m) :=
    (tkFunV_comp_map (D := D) (P := tkClosure D (S ∪ B0)) (swp2 0 m)).comp hp'
  have hAp : D.TKDef (tkClosure D (S ∪ B0)) (appTail p' '' A) :=
    tkDef_image (hA.mono hSS₁) (tkFunV_appTail hp')
  have hKAp : D.KTail (appTail p' '' A) := kTail_appTail hK hp'K
  obtain ⟨e, he⟩ := H₁.exists_contrVal (0 + 1 + 1) (Fl.map (Fin.castAddEmb (Pk.m + m))) hAp hKAp
  obtain ⟨e', he'⟩ := H₁.exists_contrVal (0 + 1 + 1) (Fl.map (Fin.castAddEmb (Pk.m + m)))
    (tkDef_swapLast hAp) (kTail_swapLast hKAp)
  have e1 : c = e := H₁.contrVal_appTail hF (hA.mono hSS₁) hK hp' hp'K (hc.mono hSS₁) he
  have e2 : c' = e' := by
    refine H₁.contrVal_appTail hF (tkDef_swapLast (hA.mono hSS₁)) (kTail_swapLast hK) hp''
      (fun x hx i => hp'K _ hx i) (hc'.mono hSS₁) ?_
    rw [← swapLast_appTail]; exact he'
  rw [e1, e2]
  -- glue over the values of `p'`
  refine H₁.glue_slices hF (fun i : Fin (Pk.m + m) => Fin.natAdd m i)
    (fun i : Fin (Pk.m + m) => Fin.natAdd m i) hAp (tkDef_swapLast hAp) hKAp
    (kTail_swapLast hKAp) (fun d c₁ c₂ h₁ h₂ => ?_) he he'
  rw [sliceJ_swapLast, sliceJ_appTail] at h₂
  rw [sliceJ_appTail] at h₁
  rw [swapLast_appTail] at h₂
  -- the fiber `A_d`, definable in the reduct
  set Ad : Set (Fin (0 + 1 + 1 + m) → M) := {x | x ∈ A ∧ p' x = d} with hAd
  set S₂ := tkClosure D (tkClosure D (S ∪ B0) ∪ Set.range d)
  let H₂ : D.Hyp4X S₂ := H₁.change (Set.finite_range d)
  have hF₂ : VdDFamily H₂.vdd := hF
  have hdS₂ : ∀ i, d i ∈ S₂ := fun i => subset_tkClosure _ (Or.inr ⟨i, rfl⟩)
  have hS₁S₂ : tkClosure D (S ∪ B0) ⊆ S₂ := fun _ h => subset_tkClosure _ (Or.inl h)
  have hAdc : D.CDefOn S₂ Ad := by
    have h1 := (Pk.cDefOn_slice (fun i => d (Fin.castAdd m i))).mono (Q := S₂) (by
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact hdS₂ _
      · exact hS₁S₂ (hSS₁ (hA0S (hPkc ⟨i, rfl⟩))))
    have h2 : D.CDefOn S₂ {x : Fin (0 + 1 + 1 + m) → M |
        ∀ j, x (Fin.natAdd (0 + 1 + 1) j) = d (Fin.natAdd Pk.m j)} := by
      have hI : D.CDefOn S₂ (⋂ j : Fin m, {x : Fin (0 + 1 + 1 + m) → M |
          x (Fin.natAdd (0 + 1 + 1) j) = d (Fin.natAdd Pk.m j)}) := by
        let _ := convexStructure D.valuationSubring L
        exact Set.definable_iInter_of_finite fun j : Fin m =>
          cDefOn_eq (D := D) (P := S₂) (cFun1_var (Fin.natAdd (0 + 1 + 1) j))
            (cFun1_const (hdS₂ (Fin.natAdd Pk.m j)))
      refine hI.congr ?_
      ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    refine (h1.inter h2).congr ?_
    ext x
    simp only [hAd, Set.mem_inter_iff, Set.mem_ofPred_eq, p']
    constructor
    · rintro ⟨⟨hx, hp1⟩, hp2⟩
      refine ⟨hx, ?_⟩
      funext z
      refine Fin.addCases (fun i => ?_) (fun j => ?_) z
      · rw [Fin.append_left, hp1]
      · rw [Fin.append_right, hp2 j]
    · rintro ⟨hx, hpd⟩
      refine ⟨⟨hx, funext fun i => ?_⟩, fun j => ?_⟩
      · rw [← hpd, Fin.append_left]
      · rw [← hpd, Fin.append_right]
  have hAdt : D.TKDef S₂ Ad := hAdc.tkDef
  have hKAd : D.KTail Ad := fun a t ht => hK a t ht.1
  -- the tails of the points of `A_d` are fixed
  have htail : ∀ x ∈ Ad, ∀ j, x (Fin.natAdd (0 + 1 + 1) j) = d (Fin.natAdd Pk.m j) := by
    rintro x ⟨-, hx⟩ j
    rw [← hx]; simp [p']
  have hdK : ∀ x ∈ Ad, ∀ i, (fun _ => d) x i ∈ D.KΔ := fun x hx i => by
    rw [← hx.2]; exact hp'K x hx.1 i
  have hdK' : ∀ x ∈ swapLast Ad, ∀ i, (fun _ => d) x i ∈ D.KΔ := fun x hx i => hdK _ hx i
  set δ := deg Fl fun j => d (Fin.natAdd Pk.m j)
  -- Yin I, Lemma 5.26 in the fiber
  obtain ⟨l', s, hs, hsK, c₀, hc₀, hc₀'⟩ := hY S₂ H₂.gamma Ad hAdc hKAd
  have hswap : ∀ k₁ k₂, ContrVal S₂ H.vdd (0 + 1 + 1) m ∅ Ad k₁ →
      ContrVal S₂ H.vdd (0 + 1 + 1) m ∅ (swapLast Ad) k₂ → k₁ = k₂ := fun k₁ k₂ hk₁ hk₂ =>
    H₂.swap_two hF₂ hAdt hKAd (tkFunV_appTail hs) (appTail_injective s).injOn
      (fun x _ i => appTail_castAdd s x i)
      (fun x hx j => by
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · rw [appTail_natAdd_castAdd]; exact tail_mem_KΔ' hKAd hx j
        · rw [appTail_natAdd_natAdd]; exact hsK x hx j)
      (fun x _ => by rw [deg_empty, deg_empty]) hc₀ hc₀' hk₁ hk₂
  -- the classes with the flags `Fl`
  obtain ⟨g₁, hg₁⟩ := H₂.exists_contrVal (0 + 1 + 1) Fl hAdt hKAd
  obtain ⟨g₂, hg₂⟩ := H₂.exists_contrVal (0 + 1 + 1) Fl (tkDef_swapLast hAdt)
    (kTail_swapLast hKAd)
  have hpd : D.TKFunV S₂ fun _ : Fin (0 + 1 + 1 + m) → M => d :=
    tkFunV_of_coords fun i => tkFun1_const (hdS₂ i)
  have f1 : g₁ = c₁ := H₂.contrVal_appTail hF₂ hAdt hKAd (p := fun _ => d) hpd hdK hg₁ h₁
  have f2 : g₂ = c₂ := H₂.contrVal_appTail hF₂ (tkDef_swapLast hAdt) (kTail_swapLast hKAd)
    (p := fun _ => d) hpd hdK' hg₂ h₂
  obtain ⟨k₁, hk₁, ek₁⟩ := H₂.contrVal_flags_shift hg₁ hKAd ∅ δ (fun a t ht => by
    rw [deg_empty, add_zero]
    have ht' : t = fun j => d (Fin.natAdd Pk.m j) := by
      funext j
      have := htail _ ht (j)
      simpa [Fin.append_right] using this
    rw [ht'])
  obtain ⟨k₂, hk₂, ek₂⟩ := H₂.contrVal_flags_shift hg₂ (kTail_swapLast hKAd) ∅ δ
    (fun a t ht => by
      rw [deg_empty, add_zero]
      obtain ⟨x, hx, rfl⟩ := vfib_swapLast_tail ht
      have ht' : (fun j => x (Fin.natAdd (0 + 1 + 1) j)) = fun j => d (Fin.natAdd Pk.m j) :=
        funext fun j => htail x hx j
      rw [ht'])
  rw [← f1, ← f2, ek₁, ek₂, hswap k₁ k₂ hk₁ hk₂]

/-- **Lemma 4.23** (from Yin I, Lemma 5.26), in the form `Lemma423Input` used for Lemma 4.24. -/
theorem Hyp4X.lemma423Input_of_yin (H : D.Hyp4X S) (hF : VdDFamily H.vdd)
    (hY : YinLemma526 D H.vdd) : Lemma423Input D S H.vdd := by
  intro F hFfin m Fl A hA hK
  let H' := H.change hFfin
  obtain ⟨c, hc⟩ := H'.exists_contrVal (0 + 1 + 1) Fl hA hK
  obtain ⟨c', hc'⟩ := H'.exists_contrVal (0 + 1 + 1) Fl (tkDef_swapLast hA) (kTail_swapLast hK)
  have e := H'.swap2_of_yin hF hY hA hK hc hc'
  refine ⟨m, Fl, id, tkFunV_comp_map id, Set.injOn_id A, fun x _ i => rfl,
    fun x hx l => tail_mem_KΔ' hK hx l, fun x _ => rfl, c, ?_, ?_⟩
  · rwa [Set.image_id]
  · rw [Set.image_id, e]; exact hc'

end TKVFModel

end PseudoExp.Section2
