module

public import PseudoExpSection4.ContrFubini

/-!
# Fibers made constant on polydiscs: one `rv`-disc

For two `S`-definable families `Y ⊆ VF × KΔ^m`, `Z ⊆ VF × KΔ^{m'}` (fibers `fibAt Y t` over
`t ∈ VF`) and a point `w ∈ KΔ`, Theorem 3.8 over the base `𝕊⟨w⟩`, applied to the indicator
functions of `Y` and `Z` with the `KΔ`-coordinates as parameters, gives a special bijection on the
`rv`-disc `{t | lg t = w}` whose polydiscs carry constant fibers (`Hyp4X.fc_point`). This is the
first step of the proof of Lemma 4.21 (the bijection `F` there).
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

/-- The fiber of `Y ⊆ VF × KΔ^m` over `t ∈ VF`. -/
def fibAt {m : ℕ} (Y : Set (Fin (m + 1) → M)) (t : M) : Set (Fin m → M) :=
  {c | Fin.cons t c ∈ Y}

open Classical in
/-- The indicator function of a definable set is definable. -/
theorem tkFun1_indicator {P : Set M} {N : ℕ} {W : Set (Fin N → M)} (hW : D.TKDef P W) :
    D.TKFun1 P fun v => if v ∈ W then (1 : M) else 0 := by
  refine tkFun1_of_graph ?_
  have hWi : D.TKDef P {w : Fin (N + 1) → M | Fin.init w ∈ W} := by
    have := hW.preimage_comp (Fin.castSucc : Fin N → Fin (N + 1))
    exact this.congr (by ext w; rfl)
  have h1 : D.TKDef P {w : Fin (N + 1) → M | w (Fin.last N) = 1} :=
    tkDef_eq (tkFun1_var _) (tkFun1_one' (D := D))
  have h0 : D.TKDef P {w : Fin (N + 1) → M | w (Fin.last N) = 0} :=
    tkDef_eq (tkFun1_var _) (tkFun1_zero' (D := D))
  refine ((hWi.inter h1).union (hWi.compl.inter h0)).congr ?_
  ext w
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff]
  by_cases hw : Fin.init w ∈ W <;> simp [hw]

theorem isRVPullback_rvPolydisc {N : ℕ} (w : Fin N → M) (F : Set (Fin N)) :
    D.IsRVPullback (D.rvPolydisc w F) := by
  intro x hx
  refine ⟨F, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hl⟩; rw [hx.1] at hl ⊢; exact ⟨hl, fun i hi => hy.2 i hi⟩
  · intro hy
    rw [hx.1] at hy ⊢
    exact ⟨hy, hy.1⟩

theorem digits01 {a b a' b' : M} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (ha' : a' = 0 ∨ a' = 1) (hb' : b' = 0 ∨ b' = 1) (h : a + 2 * b = a' + 2 * b') :
    a = a' ∧ b = b' := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases ha' with rfl | rfl <;>
    rcases hb' with rfl | rfl <;>
    first | exact ⟨rfl, rfl⟩ | (exfalso; norm_num at h)

theorem natCast_mem_K (n : ℕ) : (n : M) ∈ D.K := by
  induction n with
  | zero => simpa using D.K.zero_mem
  | succ n ih => push_cast; exact D.K.add_mem ih D.K.one_mem

/-- **Fibers constant on the polydiscs of one `rv`-disc.** -/
theorem Hyp4X.fc_point (H : D.Hyp4X S) {m m' : ℕ} {Y : Set (Fin (m + 1) → M)}
    {Z : Set (Fin (m' + 1) → M)} (hY : D.TKDef S Y) (hZ : D.TKDef S Z)
    (hYK : ∀ y ∈ Y, ∀ j : Fin m, y j.succ ∈ D.KΔ) (hZK : ∀ y ∈ Z, ∀ j : Fin m', y j.succ ∈ D.KΔ)
    {w : M} (hw : w ∈ D.KΔ) :
    ∃ (r : ℕ) (Fw : M → (Fin (r + 1) → M)),
      D.TKFunV (tkClosure D (S ∪ {w})) (fun v : Fin 1 → M => Fw (v 0)) ∧
      Set.InjOn Fw {t | D.lg t = w} ∧
      D.IsRVPullback (Fw '' {t | D.lg t = w}) ∧ D.OneVFAt (Fw '' {t | D.lg t = w}) 0 ∧
      ∀ t t', D.lg t = w → D.lg t' = w → D.lgv (Fw t) = D.lgv (Fw t') →
        fibAt Y t = fibAt Y t' ∧ fibAt Z t = fibAt Z t' := by
  classical
  set Sw := tkClosure D (S ∪ {w})
  have hSSw : S ⊆ Sw := subset_tkClosure_left
  have hwS : w ∈ Sw := subset_tkClosure _ (Or.inr rfl)
  let H' := H.change (S := S) (A := {w}) (Set.finite_singleton w)
  have hSw : TKClosed D Sw := H'.closed
  -- the disc
  set 𝔭 : Set (Fin 1 → M) := D.rvPolydisc (fun _ => w) ∅
  have hmem𝔭 : ∀ t : M, (fun _ : Fin 1 => t) ∈ 𝔭 ↔ D.lg t = w := by
    intro t
    simp only [𝔭, mem_rvPolydisc, Set.mem_empty_iff_false, false_imp_iff, implies_true, and_true]
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext i; simp [lgv, h]
  have h𝔭 : D.TKDef Sw 𝔭 := by
    have := tkDef_eqV (P := Sw) ((tkFunV_comp_map (D := D) (P := Sw) (α := Fin 1) id).lgv)
      (tkFunV_of_coords (F := fun _ : Fin 1 → M => fun _ : Fin 1 => w)
        fun _ => tkFun1_const hwS)
    refine this.congr ?_
    ext x
    simp [𝔭, mem_rvPolydisc]
  have hR : D.Valid Sw (padTo 0 𝔭) ([] : List (SComp M (1 + 0))) := trivial
  -- the indicator functions
  let τ : (Fin 1 → M) → (Fin (m + m') → M) → M := fun z c =>
    (if (Fin.cons (z 0) (fun l => c (Fin.castAdd m' l)) : Fin (m + 1) → M) ∈ Y then 1 else 0) +
      2 * (if (Fin.cons (z 0) (fun l => c (Fin.natAdd m l)) : Fin (m' + 1) → M) ∈ Z then 1 else 0)
  have hτ : D.TKFun1 Sw fun v : Fin (1 + (m + m')) → M =>
      τ (fun i => v (Fin.castAdd (m + m') i)) (fun j => v (Fin.natAdd 1 j)) := by
    have hmY : D.TKFunV Sw fun v : Fin (1 + (m + m')) → M =>
        (Fin.cons (v (Fin.castAdd (m + m') 0)) (fun l => v (Fin.natAdd 1 (Fin.castAdd m' l))) :
          Fin (m + 1) → M) := by
      refine tkFunV_of_coords fun j => ?_
      refine Fin.cases ?_ (fun l => ?_) j
      · simp only [Fin.cons_zero]; exact tkFun1_var _
      · simp only [Fin.cons_succ]; exact tkFun1_var _
    have hmZ : D.TKFunV Sw fun v : Fin (1 + (m + m')) → M =>
        (Fin.cons (v (Fin.castAdd (m + m') 0)) (fun l => v (Fin.natAdd 1 (Fin.natAdd m l))) :
          Fin (m' + 1) → M) := by
      refine tkFunV_of_coords fun j => ?_
      refine Fin.cases ?_ (fun l => ?_) j
      · simp only [Fin.cons_zero]; exact tkFun1_var _
      · simp only [Fin.cons_succ]; exact tkFun1_var _
    have i1 := tkFun1_indicator (hmY.preimage (hY.mono hSSw))
    have i2 := tkFun1_indicator (hmZ.preimage (hZ.mono hSSw))
    have h2 : D.TKFun1 Sw fun _ : Fin (1 + (m + m')) → M => (2 : M) := by
      have := tkFun1_const (D := D) (α := Fin (1 + (m + m'))) (natCast_mem_of_closed hSw 2)
      exact this.congr fun _ => by norm_num
    refine (i1.add (h2.mul i2)).congr fun v => ?_
    simp only [τ, Set.mem_preimage]
  obtain ⟨ℓ', Tc, -, hTv, hcon⟩ := H'.toHyp38.theorem_3_8 (w := fun _ : Fin 1 => w)
    (fun _ => hw) (F := ∅) h𝔭 hR (τ := τ) hτ
  -- the map on the disc, with its coordinates relabelled
  have hcard : ℓ' + 1 = 1 + 0 + ℓ' := by omega
  let e : Fin (ℓ' + 1) → Fin (1 + 0 + ℓ') := Fin.cast hcard
  let Fw0 : M → (Fin (1 + 0 + ℓ') → M) := fun t =>
    D.chainFun Tc (padPt ℓ' (D.chainFun [] (padPt 0 fun _ : Fin 1 => t)))
  refine ⟨ℓ', fun t => Fw0 t ∘ e, ?_, ?_, ?_, ?_, ?_⟩
  · -- definability
    have h1 := tkFunV_chain_pad hTv
    have h2 : D.TKFunV Sw fun v : Fin 1 → M => (padPt 0 v : Fin (1 + 0) → M) := tkFunV_padPt 0
    convert ((h2.comp h1).comp (tkFunV_comp_map e)) using 1
    funext v
    simp only [Function.comp_apply, Fw0, chainFun_nil]
    congr 4
    funext i
    rw [Fin.fin_one_eq_zero i]
  · -- injectivity
    intro t ht t' ht' h
    have h0 : Fw0 t = Fw0 t' := by
      funext j
      have := congrFun h (Fin.cast hcard.symm j)
      simpa [e] using this
    simp only [Fw0, chainFun_nil] at h0
    have hp : ∀ s : M, D.lg s = w →
        padPt 0 (fun _ : Fin 1 => s) ∈ D.chainFun [] '' padTo 0 𝔭 := fun s hs =>
      ⟨_, ⟨_, (hmem𝔭 s).mpr hs, rfl⟩, rfl⟩
    have := (chain_pad_injOn hTv) (hp t ht) (hp t' ht') h0
    have := congrFun (congrArg (unpad 0) this) 0
    simpa using this
  · -- the image is an `RV`-pullback
    have hpb : D.IsRVPullback (D.chainFun Tc '' padTo ℓ' (D.chainFun [] '' padTo 0 𝔭)) :=
      hTv.geoValid.isRVPullback_image (isRVPullback_padTo (by
        rw [image_chainFun_nil]; exact isRVPullback_padTo (isRVPullback_rvPolydisc _ _) 0) ℓ')
    have himg : (fun t => Fw0 t ∘ e) '' {t | D.lg t = w} =
        (fun y => y ∘ (finCongr hcard)) ''
          (D.chainFun Tc '' padTo ℓ' (D.chainFun [] '' padTo 0 𝔭)) := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨Fw0 t, ⟨_, ⟨_, ⟨_, ⟨_, (hmem𝔭 t).mpr ht, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        refine ⟨z 0, (hmem𝔭 (z 0)).mp (by
          have : (fun _ : Fin 1 => z 0) = z := funext fun i => by rw [Fin.fin_one_eq_zero i]
          rw [this]; exact hz), ?_⟩
        have : (fun _ : Fin 1 => z 0) = z := funext fun i => by rw [Fin.fin_one_eq_zero i]
        simp only [Fw0, this]
        rfl
    rw [himg]
    exact isRVPullback_relabel (finCongr hcard) hpb
  · -- one `VF`-coordinate
    have ho : D.OneVFAt (D.chainFun Tc '' padTo ℓ' (D.chainFun [] '' padTo 0 𝔭))
        (Fin.castAdd ℓ' (Fin.castAdd 0 0)) := by
      refine GeoValid.oneVFAt_image hTv.geoValid (by simp) ?_
      rw [image_chainFun_nil]
      refine oneVFAt_padTo (oneVFAt_padTo (fun x _ j hj => absurd (Fin.fin_one_eq_zero j) hj) 0) ℓ'
    rintro _ ⟨t, ht, rfl⟩ j hj
    have := ho (Fw0 t) ⟨_, ⟨_, ⟨_, ⟨_, (hmem𝔭 t).mpr ht, rfl⟩, rfl⟩, rfl⟩, rfl⟩ (e j)
      (fun h => hj (Fin.ext (by simpa [e] using congrArg Fin.val h)))
    exact this
  · -- constancy of the fibers
    intro t t' ht ht' hl
    have hl0 : D.lgv (Fw0 t) = D.lgv (Fw0 t') := by
      funext j
      have := congrFun hl (Fin.cast hcard.symm j)
      simpa [lgv, e] using this
    have hz : (fun _ : Fin 1 => t) ∈ D.rvPolydisc (fun _ => w) ∅ := (hmem𝔭 t).mpr ht
    have hz' : (fun _ : Fin 1 => t') ∈ D.rvPolydisc (fun _ => w) ∅ := (hmem𝔭 t').mpr ht'
    have key : ∀ c : Fin (m + m') → M, (∀ j, c j ∈ D.KΔ) →
        τ (fun _ => t) c = τ (fun _ => t') c := by
      intro c hc
      have := hcon c hc _ hz _ hz' hl0
      have h01 : ∀ (P : Prop) [Decidable P], (if P then (1 : M) else 0) ∈ D.K := by
        intro P _; split_ifs
        · exact D.K.one_mem
        · exact D.K.zero_mem
      have h2K : (2 : M) ∈ D.K := by simpa using natCast_mem_K (D := D) 2
      have hK : ∀ s : Fin 1 → M, τ s c ∈ D.KΔ := fun s =>
        D.K_subset_KΔ (D.K.add_mem (h01 _) (D.K.mul_mem h2K (h01 _)))
      rwa [D.lg_of_mem_KΔ (hK (fun _ => t)), D.lg_of_mem_KΔ (hK (fun _ => t'))] at this
    have hind : ∀ c : Fin (m + m') → M, (∀ j, c j ∈ D.KΔ) →
        ((Fin.cons t (fun l => c (Fin.castAdd m' l)) : Fin (m + 1) → M) ∈ Y ↔
          (Fin.cons t' (fun l => c (Fin.castAdd m' l)) : Fin (m + 1) → M) ∈ Y) ∧
        ((Fin.cons t (fun l => c (Fin.natAdd m l)) : Fin (m' + 1) → M) ∈ Z ↔
          (Fin.cons t' (fun l => c (Fin.natAdd m l)) : Fin (m' + 1) → M) ∈ Z) := by
      intro c hc
      have := key c hc
      simp only [τ] at this
      have hd := digits01 (M := M) (by split_ifs <;> simp) (by split_ifs <;> simp)
        (by split_ifs <;> simp) (by split_ifs <;> simp) this
      constructor
      · constructor <;> intro h
        · by_contra h'; simp [h, h'] at hd
        · by_contra h'; simp [h, h'] at hd
      · constructor <;> intro h
        · by_contra h'; simp [h, h'] at hd
        · by_contra h'; simp [h, h'] at hd
    have h0K : (0 : M) ∈ D.KΔ := D.lg_zero ▸ D.lg_mem_KΔ 0
    constructor
    · ext c
      simp only [fibAt, Set.mem_ofPred_eq]
      by_cases hcK : ∀ j, c j ∈ D.KΔ
      · have := (hind (Fin.append c (fun _ => 0)) (fun j => by
          refine Fin.addCases (fun j => ?_) (fun j => ?_) j
          · simp [hcK j]
          · simp [h0K])).1
        simpa using this
      · push Not at hcK
        obtain ⟨j, hj⟩ := hcK
        constructor <;> intro h
        · exact absurd (hYK _ h j) (by simpa using hj)
        · exact absurd (hYK _ h j) (by simpa using hj)
    · ext c
      simp only [fibAt, Set.mem_ofPred_eq]
      by_cases hcK : ∀ j, c j ∈ D.KΔ
      · have := (hind (Fin.append (fun _ => 0) c) (fun j => by
          refine Fin.addCases (fun j => ?_) (fun j => ?_) j
          · simp [h0K]
          · simp [hcK j])).2
        simpa using this
      · push Not at hcK
        obtain ⟨j, hj⟩ := hcK
        constructor <;> intro h
        · exact absurd (hZK _ h j) (by simpa using hj)
        · exact absurd (hZK _ h j) (by simpa using hj)

end TKVFModel

end PseudoExp.Section2
